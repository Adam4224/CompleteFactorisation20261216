module

public import BitXCursorHeapCode
public import BitXCursorHeapWords

@[expose] public section

/-! Correctness of the literal one-bit append. The only write to the older
list is the next link of its previous last cell. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree
open BitEpochCostCutoff (Instruction)

variable {l : ℕ}

def advance (s : State 32 l) (a : Act 32) (q : Fin l) : State 32 l :=
  {applyAct logical s a with pc := q}

theorem segment_act {P : Program 32 l} {s : State 32 l} {a : Act 32} {p q : Fin l}
    (pc : s.pc = p) (code : P.code p = .act a q) :
    Segment P s (advance s a q) :=
  Segment.one (step_act (pc.symm ▸ code))

theorem step_test {P : Program 32 l} {s : State 32 l} {p q r : Fin l} {i : Fin 32}
    (pc : s.pc = p) (code : P.code p = .test i q r) :
    BitXHeap.step P s = .work 0 {s with pc := if s.bits i then r else q} := by
  rw [BitXHeap.step,pc,code]
  rfl

theorem step_equal {P : Program 32 l} {s : State 32 l} {p q r : Fin l} {i j : Fin 32}
    (pc : s.pc = p) (code : P.code p = .equal i j q r) :
    BitXHeap.step P s = .work 0 {s with pc := if s.ptr i = s.ptr j then r else q} := by
  simp only [BitXHeap.step,pc,code,dispatch,logical,decide_eq_true_eq]

theorem fresh_empty (s : State 32 l) (dst : Fin 32) :
    applyAct logical s (.fresh dst) = allocPair s dst 0 0 := by
  have eq : pairNode 0 0 = logical.empty := by
    simp [pairNode,logical,Ops.empty]
  simp only [applyAct,allocPair,logical,eq]

theorem fresh_left (s : State 32 l) {dst digitReg : Fin 32} (h : digitReg ≠ dst) :
    applyAct logical (applyAct logical s (.fresh dst)) (.link dst digitReg false) =
      allocPair s dst (s.ptr digitReg) 0 := by
  have eq (n : ℕ) : pairNode n 0 = ⟨false,Function.update (fun _ => 0) false n⟩ := by
    unfold pairNode
    congr 1
    funext b
    cases b <;> simp
  simp [applyAct,Ops.store,Ops.empty,logical,allocPair,eq,Function.update_of_ne h]

private theorem append_alloc {P : Program 32 l} {s : State 32 l} {head last : Fin 32}
    (pc : Fin 7 → Fin l) (done : Fin l) (entry : s.pc = pc 0)
    (code : ∀ i, P.code (pc i) = appendCode head last pc done i) :
    Segment P s {allocPair s nextCell (bitPtr (s.ptr trueTag) (s.bits bitReg)) 0 with pc := pc 3} := by
  let next := advance s (.fresh nextCell) (pc 1)
  have init : Segment P s next := segment_act entry (code 0)
  have test := step_test (s := next) rfl (code 1)
  cases b : s.bits bitReg with
  | false =>
    have test' : BitXHeap.step P next = .work 0 {next with pc := pc 3} := by
      simpa [next,advance,applyAct,b] using test
    simpa [next,advance,fresh_empty,bitPtr,b] using init.trans (Segment.one test')
  | true =>
    let left := {next with pc := pc 2}
    have test' : BitXHeap.step P next = .work 0 left := by
      simpa [left,next,advance,applyAct,b] using test
    have actual := segment_act (s := left) rfl (code 2)
    simpa only [left,next,advance,act_pc,fresh_left _ (show trueTag ≠ nextCell by decide),
      bitPtr,b,ite_true] using init.trans ((Segment.one test').trans actual)

structure Appended (base : ℕ) (bs : Word) (head last : Fin 32) (s t : State 32 l) : Prop where
  spine : Spine t.mem base t.top (s.ptr trueTag) (bs++[s.bits bitReg]) (t.ptr head) (t.ptr last)
  top : t.top = s.top+1
  protectedMem : ∀ j ≤ base, t.mem j = s.mem j
  registers : ∀ r, r ≠ head → r ≠ last → r ≠ nextCell → t.ptr r = s.ptr r
  bits : t.bits = s.bits
  input : t.input = s.input
  out : t.out = s.out

theorem append_segment {P : Program 32 l} {s : State 32 l} {head last : Fin 32}
    (pc : Fin 7 → Fin l) (done : Fin l) (entry : s.pc = pc 0)
    (code : ∀ i, P.code (pc i) = appendCode head last pc done i)
    (distinct : head ≠ last) (headCell : head ≠ nextCell) (lastCell : last ≠ nextCell)
    (null : s.ptr noneReg = 0) {base : ℕ} (bound : base ≤ s.top) {bs : Word}
    (before : Spine s.mem base s.top (s.ptr trueTag) bs (s.ptr head) (s.ptr last)) :
    ∃ t, Segment P s t ∧ t.pc = done ∧ Appended base bs head last s t := by
  let one := s.ptr trueTag
  let b := s.bits bitReg
  let a := {allocPair s nextCell (bitPtr one b) 0 with pc := pc 3}
  have alloc : Segment P s a := append_alloc pc done entry code
  have same (i : Fin 32) (hi : i ≠ nextCell) : a.ptr i = s.ptr i :=
    allocPair_ptr_other s (bitPtr one b) 0 hi
  have new : a.ptr nextCell = s.top+1 := allocPair_ptr_self s nextCell (bitPtr one b) 0
  have node : a.mem (s.top+1) = pairNode (bitPtr one b) 0 := allocPair_mem_top s nextCell (bitPtr one b) 0
  have old (j : ℕ) (le : j ≤ s.top) : a.mem j = s.mem j :=
    (allocPair_grows s nextCell (bitPtr one b) 0).mem j le
  have emptyEq := step_equal (s := a) rfl (code 3)
  by_cases empty : s.ptr last = 0
  · have listEmpty : bs = [] := by
      cases bs with
      | nil => rfl
      | cons _ _ => have pos := before.last_pos; omega
    let c := {a with pc := pc 5}
    let e := advance c (.move head nextCell) (pc 6)
    let t := advance e (.move last nextCell) done
    have branch : Segment P a c := Segment.one (by
      simpa only [same _ lastCell,same _ (show noneReg ≠ nextCell by decide),null,empty,ite_true] using emptyEq)
    have first : Segment P c e := segment_act rfl (code 5)
    have second : Segment P e t := segment_act rfl (code 6)
    refine ⟨t,alloc.trans (branch.trans (first.trans second)),rfl,⟨?_,rfl,?_ ,?_,rfl,rfl,rfl⟩⟩
    · have h1 : t.ptr head = s.top+1 := by
        simp [t,e,c,advance,applyAct, Function.update_of_ne distinct,new]
      have h2 : t.ptr last = s.top+1 := by
        simp [t,e,c,advance,applyAct,Function.update_of_ne (Ne.symm headCell),new]
      rw [listEmpty,h1,h2]
      exact .last (Nat.lt_succ_of_le bound) le_rfl
        (by change (a.mem _).link false = _; rw [node,pairNode_left])
        (by change (a.mem _).link true = _; rw [node,pairNode_right])
    · exact fun j hj => old j (hj.trans bound)
    · intro i ih il ic
      simpa [t,e,c,advance,applyAct,Function.update_of_ne ih,Function.update_of_ne il] using same i ic
  · have lastBound : base < s.ptr last := by
      cases bs with
      | nil => exact False.elim (empty before.empty.2)
      | cons _ _ => exact before.last_pos
    have lastLe : s.ptr last ≤ s.top := before.last_le
    let c := {a with pc := pc 4}
    let e := advance c (.link last nextCell true) (pc 6)
    let t := advance e (.move last nextCell) done
    have branch : Segment P a c := Segment.one (by
      simpa only [same _ lastCell,same _ (show noneReg ≠ nextCell by decide),null,empty,ite_false] using emptyEq)
    have first : Segment P c e := segment_act rfl (code 4)
    have second : Segment P e t := segment_act rfl (code 6)
    have mem : t.mem = Function.update a.mem (s.ptr last)
        {a.mem (s.ptr last) with link := Function.update (a.mem (s.ptr last)).link true (s.top+1)} := by
      simp [t,e,c,advance,applyAct,Ops.store,logical,same _ lastCell,empty,new]
    have h1 : t.ptr head = s.ptr head := by
      simpa [t,e,c,advance,applyAct,Function.update_of_ne distinct] using same head headCell
    have h2 : t.ptr last = s.top+1 := by simp [t,e,c,advance,applyAct,new]
    have old' (i : ℕ) (hi : i ≤ s.top) (ne : i ≠ s.ptr last) : t.mem i = s.mem i := by
      rw [mem,Function.update_of_ne ne,old i hi]
    refine ⟨t,alloc.trans (branch.trans (first.trans second)),rfl,⟨?_,rfl,?_,?_,rfl,rfl,rfl⟩⟩
    · rw [h1,h2]
      change Spine t.mem base (s.top+1) one (bs++[b]) (s.ptr head) (s.top+1)
      apply before.append_bit empty (Nat.lt_succ_self _) old'
      · simp [mem,old _ lastLe]
      · simp [mem]
      · rw [mem,Function.update_of_ne (show s.top+1 ≠ s.ptr last by omega),node,pairNode_left]
      · rw [mem,Function.update_of_ne (show s.top+1 ≠ s.ptr last by omega),node,pairNode_right]
    · exact fun i hi => old' i (hi.trans bound) (by omega)
    · intro i _ il ic
      simpa [t,e,c,advance,applyAct,Function.update_of_ne il] using same i ic

end BitXCursor.Heap
