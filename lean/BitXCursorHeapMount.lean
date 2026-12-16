module

public import BitXHeapTree

@[expose] public section

/-! Straight sequences used by the inspection wrapper. Every list element
is a separate heap instruction. Fixed source trees are mounted by compiling
their constructors to one such sequence. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree BitXCode
open BitEpochCostCutoff (Instruction)

variable {l : ℕ}

def straight : List (Act 32) → State 32 l → State 32 l
  | [], s => s
  | a :: as, s => straight as (applyAct logical s a)

@[simp]
theorem straight_append (a b : List (Act 32)) (s : State 32 l) :
    straight (a ++ b) s = straight b (straight a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem act_pc (s : State 32 l) (a : Act 32) (q : Fin l) :
    applyAct logical {s with pc := q} a = {applyAct logical s a with pc := q} := by
  cases a <;> rfl

theorem straight_pc (s : State 32 l) (as : List (Act 32)) (q : Fin l) :
    straight as {s with pc := q} = {straight as s with pc := q} := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => rw [straight,act_pc,ih,straight]

theorem step_act {P : Program 32 l} {s : State 32 l} {a : Act 32} {q : Fin l}
    (code : P.code s.pc = .act a q) :
    BitXHeap.step P s = .work 0 {applyAct logical s a with pc := q} := by
  rw [BitXHeap.step,code]
  exact congrArg (Instruction.work 0) (act_pc s a q)

theorem straight_segment {P : Program 32 l} {s : State 32 l} (as : List (Act 32))
    (pc : ℕ → Fin l) (entry : s.pc = pc 0)
    (code : ∀ i, ∀ hi : i < as.length, P.code (pc i) = .act as[i] (pc (i+1))) :
    Segment P s {straight as s with pc := pc as.length} := by
  induction as generalizing s pc with
  | nil =>
    simp only [straight,List.length_nil,← entry]
    exact .refl _
  | cons a as ih =>
    have head : P.code s.pc = .act a (pc 1) := by
      rw [entry]
      exact code 0 (by simp)
    have tail := ih (s := {applyAct logical s a with pc := pc 1}) (fun i => pc (i+1)) rfl
      (fun i hi => code (i+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi))
    simpa only [straight,straight_pc,List.length_cons] using
      (Segment.cons (step_act head) tail)

def pairOps (dst left right : Fin 32) : List (Act 32) :=
  [.fresh dst,.link dst left false,.link dst right true]

def pairNode (left right : ℕ) : Node ℕ :=
  ⟨false,Function.update (Function.update (fun _ => 0) false left) true right⟩

@[simp] theorem pairNode_left (x y : ℕ) : (pairNode x y).link false = x := by
  simp [pairNode]

@[simp] theorem pairNode_right (x y : ℕ) : (pairNode x y).link true = y := by
  simp [pairNode]

def allocPair (s : State 32 l) (dst : Fin 32) (left right : ℕ) : State 32 l :=
  { s with
    ptr := Function.update s.ptr dst (s.top+1)
    top := s.top+1
    mem := Function.update s.mem (s.top+1) (pairNode left right) }

@[simp]
theorem allocPair_top (s : State 32 l) (dst : Fin 32) (x y : ℕ) :
    (allocPair s dst x y).top = s.top+1 := rfl

@[simp]
theorem allocPair_ptr_self (s : State 32 l) (dst : Fin 32) (x y : ℕ) :
    (allocPair s dst x y).ptr dst = s.top+1 := by simp [allocPair]

theorem allocPair_ptr_other (s : State 32 l) {dst i : Fin 32} (x y : ℕ) (h : i ≠ dst) :
    (allocPair s dst x y).ptr i = s.ptr i := Function.update_of_ne h ..

@[simp]
theorem allocPair_mem_top (s : State 32 l) (dst : Fin 32) (x y : ℕ) :
    (allocPair s dst x y).mem (s.top+1) = pairNode x y := by simp [allocPair]

theorem pair_ops_eq (s : State 32 l) {dst left right : Fin 32}
    (hl : left ≠ dst) (hr : right ≠ dst) :
    straight (pairOps dst left right) s = allocPair s dst (s.ptr left) (s.ptr right) := by
  simp [pairOps,straight,applyAct,logical,Ops.store,Ops.empty,allocPair,pairNode,
    Function.update_of_ne hl,Function.update_of_ne hr]

theorem allocPair_grows (s : State 32 l) (dst : Fin 32) (left right : ℕ) :
    Grows s (allocPair s dst left right) := by
  refine ⟨Nat.le_succ _,fun i hi => ?_⟩
  exact Function.update_of_ne (show i ≠ s.top+1 by omega) ..

theorem allocPair_rep (s : State 32 l) (dst : Fin 32) {x y : T} {left right : ℕ}
    (hx : Rep s.mem s.top x left) (hy : Rep s.mem s.top y right) :
    Rep (allocPair s dst left right).mem (allocPair s dst left right).top (.pair x y)
      ((allocPair s dst left right).ptr dst) := by
  have g := allocPair_grows s dst left right
  simp only [allocPair_top,allocPair_ptr_self]
  apply Rep.pair (Nat.succ_pos s.top) (le_refl _)
  · simpa only [allocPair_top,allocPair_mem_top,pairNode_left] using hx.grow g
  · simpa only [allocPair_top,allocPair_mem_top,pairNode_right] using hy.grow g

def codeHandle : Fin 32 := 2
def mountStack : Fin 32 := 16
def mountSaved : Fin 32 := 17
def mountFrame : Fin 32 := 18
def mountLeft : Fin 32 := 19

def popOps : List (Act 32) :=
  [.follow mountLeft mountStack false,.follow mountStack mountStack true,.move mountSaved codeHandle]

/-- The stack saves the left child while the fixed program's right child is
mounted. Only fresh nodes are written. -/
def mountOps : T → List (Act 32)
  | .nil => [.clear codeHandle]
  | .pair x y =>
    mountOps x ++ pairOps mountFrame codeHandle mountStack ++ [.move mountStack mountFrame] ++
    mountOps y ++ popOps ++ pairOps codeHandle mountLeft mountSaved

structure BootKept (s t : State 32 l) : Prop where
  number : t.ptr 0 = s.ptr 0
  stage : t.ptr 1 = s.ptr 1
  input : t.input = s.input
  out : t.out = s.out

theorem BootKept.trans {s t u : State 32 l} (h : BootKept s t) (g : BootKept t u) :
    BootKept s u :=
  ⟨g.number.trans h.number,g.stage.trans h.stage,g.input.trans h.input,g.out.trans h.out⟩

theorem allocPair_kept (s : State 32 l) {dst : Fin 32} (x y : ℕ)
    (h0 : (0 : Fin 32) ≠ dst) (h1 : (1 : Fin 32) ≠ dst) :
    BootKept s (allocPair s dst x y) :=
  ⟨allocPair_ptr_other s x y h0,allocPair_ptr_other s x y h1,rfl,rfl⟩

structure Mounted (p : T) (s t : State 32 l) : Prop where
  grows : Grows s t
  code : Rep t.mem t.top p (t.ptr codeHandle)
  stack : t.ptr mountStack = s.ptr mountStack
  kept : BootKept s t

theorem mount_ops (p : T) (s : State 32 l) : Mounted p s (straight (mountOps p) s) := by
  induction p generalizing s with
  | nil =>
    let t := straight (mountOps .nil) s
    have ptr (i : Fin 32) (h : i ≠ codeHandle) : t.ptr i = s.ptr i := Function.update_of_ne h ..
    have code : t.ptr codeHandle = 0 := by simp [t,mountOps,straight,applyAct,logical]
    exact ⟨⟨le_rfl,fun _ _ => rfl⟩,code ▸ Rep.nil,ptr _ (by decide),
      ⟨ptr _ (by decide),ptr _ (by decide),rfl,rfl⟩⟩
  | pair x y ix iy =>
    simp only [mountOps,straight_append]
    rw [pair_ops_eq _ (dst := mountFrame) (left := codeHandle) (right := mountStack)
      (hl := by decide) (hr := by decide)]
    let left := straight (mountOps x) s
    let frame := allocPair left mountFrame (left.ptr codeHandle) (left.ptr mountStack)
    let enter := applyAct logical frame (.move mountStack mountFrame)
    let right := straight (mountOps y) enter
    let pop := straight popOps right
    have leftRun : Mounted x s left := ix s
    have rightRun : Mounted y enter right := iy enter
    change Mounted (.pair x y) s (straight (pairOps codeHandle mountLeft mountSaved) pop)
    rw [pair_ops_eq _ (dst := codeHandle) (left := mountLeft) (right := mountSaved)
      (hl := by decide) (hr := by decide)]
    have frameGrows := allocPair_grows left mountFrame (left.ptr codeHandle) (left.ptr mountStack)
    have enterGrows : Grows left enter := ⟨frameGrows.le,frameGrows.mem⟩
    have enterStack : enter.ptr mountStack = left.top+1 := by
      simp [enter,frame,applyAct]
    have frameKept : BootKept left frame :=
      allocPair_kept left (dst := mountFrame) (left.ptr codeHandle) (left.ptr mountStack)
        (by decide) (by decide)
    have entryKept : BootKept frame enter := by
      refine ⟨?_,?_,rfl,rfl⟩
      · simp [enter,applyAct,Function.update_of_ne (show (0 : Fin 32) ≠ mountStack by decide)]
      · simp [enter,applyAct,Function.update_of_ne (show (1 : Fin 32) ≠ mountStack by decide)]
    have enterKept := frameKept.trans entryKept
    have frameAt : right.mem (right.ptr mountStack) = pairNode (left.ptr codeHandle) (left.ptr mountStack) := by
      rw [rightRun.stack,enterStack,rightRun.grows.mem _ (by rfl)]
      exact allocPair_mem_top left mountFrame (left.ptr codeHandle) (left.ptr mountStack)
    have popLeft : pop.ptr mountLeft = left.ptr codeHandle := by
      have h : pop.ptr mountLeft = (right.mem (right.ptr mountStack)).link false := by
        simp [pop,popOps,straight,applyAct,logical,
          Function.update_of_ne (show mountLeft ≠ mountSaved by decide),
          Function.update_of_ne (show mountLeft ≠ mountStack by decide),
          Function.update_of_ne (show mountStack ≠ mountLeft by decide)]
      rw [h,frameAt,pairNode_left]
    have popRight : pop.ptr mountSaved = right.ptr codeHandle := by
      simp [pop,popOps,straight,applyAct,logical,
        Function.update_of_ne (show codeHandle ≠ mountStack by decide),
        Function.update_of_ne (show codeHandle ≠ mountLeft by decide)]
    have popStack : pop.ptr mountStack = left.ptr mountStack := by
      have h : pop.ptr mountStack = (right.mem (right.ptr mountStack)).link true := by
        simp [pop,popOps,straight,applyAct,logical,
          Function.update_of_ne (show mountStack ≠ mountSaved by decide),
          Function.update_of_ne (show mountStack ≠ mountLeft by decide)]
      rw [h,frameAt,pairNode_right]
    have popGrows : Grows right pop := ⟨le_rfl,fun _ _ => rfl⟩
    have other (i : Fin 32) (hL : i ≠ mountLeft) (hS : i ≠ mountStack) (hR : i ≠ mountSaved) :
        pop.ptr i = right.ptr i := by
      simp [pop,popOps,straight,applyAct,logical,Function.update_of_ne hL,
        Function.update_of_ne hS,Function.update_of_ne hR]
    have popKept : BootKept right pop :=
      ⟨other 0 (by decide) (by decide) (by decide),other 1 (by decide) (by decide) (by decide),rfl,rfl⟩
    have allocGrows := allocPair_grows pop codeHandle (pop.ptr mountLeft) (pop.ptr mountSaved)
    have leftToPop := enterGrows.trans (rightRun.grows.trans popGrows)
    refine ⟨leftRun.grows.trans (leftToPop.trans allocGrows),allocPair_rep pop codeHandle ?_ ?_,?_,?_⟩
    · rw [popLeft]
      exact leftRun.code.grow leftToPop
    · rw [popRight]
      exact rightRun.code.grow popGrows
    · rw [allocPair_ptr_other _ _ _ (show mountStack ≠ codeHandle by decide),popStack,leftRun.stack]
    · exact leftRun.kept.trans (enterKept.trans (rightRun.kept.trans (popKept.trans
        (allocPair_kept pop (dst := codeHandle) (pop.ptr mountLeft) (pop.ptr mountSaved)
          (by decide) (by decide)))))

end BitXCursor.Heap
