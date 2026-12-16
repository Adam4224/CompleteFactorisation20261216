module

public import BitXCursorHeapWords
public import BitXCursorHeapCode

@[expose] public section

/-! Parse the deterministic inspector's answer. The low-digit-first list
is copied once in reverse order. The second scan emits a single bit at a
time to the width-limited result port. Neither loop accesses the stream. -/
namespace BitXCursor.Heap
open BitXHeap BitXHeap.Tree BitXCode
set_option autoImplicit false

variable {p : T} {s : State 32 (labels p)}

private def after (s : State 32 (labels p)) (a : Act 32) (j : Fin WrapperLabels) :
    State 32 (labels p) := {applyAct logical s a with pc := outerPc p j}

private theorem act {i j : Fin WrapperLabels} {a : Act 32}
    (entry : s.pc = outerPc p i) (op : outerCode p i = .act a (outerPc p j)) :
    Segment (program p) s (after s a j) :=
  Segment.one (step_act (by rw [entry,program_outer,op]))

private theorem eq0 {i j k : Fin WrapperLabels} {r : Fin 32}
    (entry : s.pc = outerPc p i) (op : outerCode p i = .equal r noneReg (outerPc p j) (outerPc p k))
    (nil : s.ptr noneReg = 0) (z : s.ptr r = 0) :
    Segment (program p) s {s with pc := outerPc p k} := by
  apply Segment.one
  simp [step,entry,op,dispatch,logical,z,nil]

private theorem ne0 {i j k : Fin WrapperLabels} {r : Fin 32}
    (entry : s.pc = outerPc p i) (op : outerCode p i = .equal r noneReg (outerPc p j) (outerPc p k))
    (nil : s.ptr noneReg = 0) (z : 0 < s.ptr r) :
    Segment (program p) s {s with pc := outerPc p j} := by
  apply Segment.one
  simp [step,entry,op,dispatch,logical,Nat.ne_of_gt z,nil]

private theorem alloc_reversed (entry : s.pc = outerPc p 44) :
    Segment (program p) s
      {allocPair s nextCell (s.ptr digit) (s.ptr scratchLast) with pc := outerPc p 47} := by
  have a := act (j := 45) (a := .fresh nextCell) entry rfl
  have b := a.trans (act (i := 45) (j := 46) (a := .link nextCell digit false) rfl rfl)
  have c := b.trans (act (i := 46) (j := 47) (a := .link nextCell scratchLast true) rfl rfl)
  rw [← pair_ops_eq s (by decide : digit ≠ nextCell) (by decide : scratchLast ≠ nextCell)]
  simpa only [after,act_pc,straight,pairOps] using c

private theorem reverse_loop (entry : s.pc = outerPc p 41) (nil : s.ptr noneReg = 0)
    {xs ys : Word} (src : Rep s.mem s.top (.bits xs) (s.ptr source))
    (acc : Rep s.mem s.top (.bits ys) (s.ptr scratchLast)) :
    ∃ t, Segment (program p) s t ∧ t.pc = outerPc p 49 ∧ t.ptr noneReg = 0 ∧
      Rep t.mem t.top (.bits (xs.reverse ++ ys)) (t.ptr scratchLast) ∧
      t.input = s.input ∧ t.out = s.out := by
  induction xs generalizing s ys with
  | nil =>
    have run := eq0 (j := 42) (k := 49) (r := source) entry rfl nil (Rep.zero src)
    exact ⟨_,run,rfl,nil,acc,rfl,rfl⟩
  | cons x xs ih =>
    rw [bits_cons] at src
    let a := {s with pc := outerPc p 42}
    let b := after a (.follow digit source false) 43
    let c := after b (.follow source source true) 44
    let d := {allocPair c nextCell (c.ptr digit) (c.ptr scratchLast) with pc := outerPc p 47}
    let e := after d (.move scratchLast nextCell) 41
    have run₁ : Segment (program p) s a := ne0 (k := 49) (r := source) entry rfl nil src.pos
    have run₂ : Segment (program p) a b := act (i := 42) rfl rfl
    have run₃ : Segment (program p) b c := act (i := 43) rfl rfl
    have run₄ : Segment (program p) c d := alloc_reversed rfl
    have run₅ : Segment (program p) d e := act (i := 47) rfl rfl
    have saved : c.ptr scratchLast = s.ptr scratchLast := by
      simp [c,b,a,after,applyAct,scratchLast,source,digit]
    have bit : c.ptr digit = (s.mem (s.ptr source)).link false := by
      simp [c,b,a,after,applyAct,logical,source,digit]
    have tail : c.ptr source = (s.mem (s.ptr source)).link true := by
      simp [c,b,a,after,applyAct,logical,source,digit]
    have rest : Rep c.mem c.top (.bits xs) (c.ptr source) := by rw [tail]; exact src.right
    have cell : Rep c.mem c.top (.bit x) (c.ptr digit) := by rw [bit]; exact src.left
    have prev : Rep c.mem c.top (.bits ys) (c.ptr scratchLast) := by rw [saved]; exact acc
    have un : e.ptr source = c.ptr source := by
      simp [e,d,after,applyAct,allocPair,source,scratchLast,nextCell]
    have head : e.ptr scratchLast = d.ptr nextCell := by simp [e,after,applyAct]
    have n : e.ptr noneReg = 0 := by
      simpa [e,d,c,b,a,after,applyAct,allocPair,source,scratchLast,nextCell,noneReg,digit] using nil
    have rs : Rep e.mem e.top (.bits xs) (e.ptr source) := by
      rw [un]
      have g := allocPair_grows c nextCell (c.ptr digit) (c.ptr scratchLast)
      exact rest.mono g.le g.mem
    have ra : Rep e.mem e.top (.bits (x :: ys)) (e.ptr scratchLast) := by
      rw [head,bits_cons]
      exact allocPair_rep c nextCell cell prev
    obtain ⟨t,run,pc,hz,rep,input,out⟩ := ih (s := e) rfl n rs ra
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨t,run₁.trans (run₂.trans (run₃.trans (run₄.trans (run₅.trans run)))),pc,hz,
      rep,input,out⟩

private theorem emit_digit (entry : s.pc = outerPc p 52) (nil : s.ptr noneReg = 0)
    {x : Bool} (bit : Rep s.mem s.top (.bit x) (s.ptr digit)) :
    Segment (program p) s (after (after s (.set bitReg x) 55) (.emit bitReg) 49) := by
  cases x
  · have test := eq0 (j := 53) (k := 54) (r := digit) entry rfl nil (Rep.zero bit)
    have set := test.trans (act (i := 54) (j := 55) (a := .set bitReg false) rfl rfl)
    exact set.trans (act (i := 55) (j := 49) (a := .emit bitReg) rfl rfl)
  · have test := ne0 (j := 53) (k := 54) (r := digit) entry rfl nil (Rep.pos bit)
    have set := test.trans (act (i := 53) (j := 55) (a := .set bitReg true) rfl rfl)
    exact set.trans (act (i := 55) (j := 49) (a := .emit bitReg) rfl rfl)

private theorem emit_loop (entry : s.pc = outerPc p 49) (nil : s.ptr noneReg = 0)
    {xs : Word} (src : Rep s.mem s.top (.bits xs) (s.ptr scratchLast)) :
    ∃ t, Segment (program p) s t ∧ t.pc = outerPc p 65 ∧
      t.input = s.input ∧ t.out = xs.foldl Output.push s.out := by
  induction xs generalizing s with
  | nil =>
    have z := eq0 (j := 50) (k := 65) (r := scratchLast) entry rfl nil (Rep.zero src)
    exact ⟨_,z,rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [bits_cons] at src
    let a := {s with pc := outerPc p 50}
    let b := after a (.follow digit scratchLast false) 51
    let c := after b (.follow scratchLast scratchLast true) 52
    let d := after (after c (.set bitReg x) 55) (.emit bitReg) 49
    have run₁ : Segment (program p) s a := ne0 (k := 65) (r := scratchLast) entry rfl nil src.pos
    have run₂ : Segment (program p) a b := act (i := 50) rfl rfl
    have run₃ : Segment (program p) b c := act (i := 51) rfl rfl
    have n : c.ptr noneReg = 0 := by
      simpa [c,b,a,after,applyAct,noneReg,digit,scratchLast] using nil
    have bit : c.ptr digit = (s.mem (s.ptr scratchLast)).link false := by
      simp [c,b,a,after,applyAct,logical,digit,scratchLast]
    have tail : d.ptr scratchLast = (s.mem (s.ptr scratchLast)).link true := by
      simp [d,c,b,a,after,applyAct,logical,digit,scratchLast]
    have run₄ : Segment (program p) c d := emit_digit rfl n (by rw [bit]; exact src.left)
    have rest : Rep d.mem d.top (.bits xs) (d.ptr scratchLast) := by rw [tail]; exact src.right
    obtain ⟨t,run,pc,input,out⟩ := ih (s := d) rfl n rest
    have o : d.out = Output.push s.out x := by simp [d,c,b,a,after,applyAct,logical]
    rw [o] at out
    exact ⟨t,run₁.trans (run₂.trans (run₃.trans (run₄.trans run))),pc,input,out⟩

theorem parse {N : ℕ} {answer : Option ℕ} (entry : s.pc = outerPc p 37)
    (nil : s.ptr noneReg = 0) (input : s.input = encode N.size N)
    (out : s.out = Output.blank N.size)
    (hit : Rep s.mem s.top (outputCode (some answer)) (s.ptr 4))
    (safe : ∀ d, answer = some d → Safe N d) :
    ∃ t, Segment (program p) s t ∧ step (program p) t = .halt answer := by
  let a := after s (.follow digit 4 false) 38
  have run₁ : Segment (program p) s a := act entry rfl
  have n : a.ptr noneReg = 0 := by simpa [a,after,applyAct,digit,noneReg] using nil
  have tag : a.ptr digit = (s.mem (s.ptr 4)).link false := by simp [a,after,applyAct,logical]
  cases answer with
  | none =>
    rw [outputCode] at hit
    have z : a.ptr digit = 0 := tag.trans hit.left.zero
    have branch := eq0 (s := a) (i := 38) (j := 39) (k := 64) (r := digit) rfl rfl n z
    refine ⟨_,run₁.trans branch,?_⟩
    rw [step]; simp only [program_outer]; rfl
  | some d =>
    rw [outputCode] at hit
    let b := {a with pc := outerPc p 39}
    let c := after b (.follow source digit false) 40
    let e := after c (.clear scratchLast) 41
    have run₂ : Segment (program p) a b := ne0 (i := 38) (k := 64) (r := digit)
      rfl rfl n (by rw [tag]; exact hit.left.pos)
    have run₃ : Segment (program p) b c := act (i := 39) rfl rfl
    have run₄ : Segment (program p) c e := act (i := 40) rfl rfl
    have n' : e.ptr noneReg = 0 := by
      simpa [e,c,b,after,applyAct,noneReg,source,scratchLast] using n
    have src : Rep e.mem e.top (.bits (encode d.size d)) (e.ptr source) := by
      have eq : e.ptr source = (s.mem ((s.mem (s.ptr 4)).link false)).link false := by
        simp [e,c,b,after,applyAct,logical,tag,source,scratchLast]
        rfl
      rw [eq]
      exact hit.left.left
    have acc : Rep e.mem e.top (.bits []) (e.ptr scratchLast) := by
      rw [show e.ptr scratchLast = 0 by simp [e,after,applyAct,logical]]
      exact .nil
    obtain ⟨f,run₅,pc,null,rep,fi,fo⟩ := reverse_loop (s := e) rfl n' src acc
    rw [List.append_nil] at rep
    obtain ⟨t,run₆,done,ti,to'⟩ := emit_loop pc null rep
    refine ⟨t,run₁.trans (run₂.trans (run₃.trans (run₄.trans (run₅.trans run₆)))),?_⟩
    rw [step,done,program_outer]
    change BitEpochCostCutoff.Instruction.halt (t.out.finish t.input) = _
    rw [ti,fi,to',fo]
    change BitEpochCostCutoff.Instruction.halt
      (((encode d.size d).reverse.foldl Output.push s.out).finish s.input) = _
    rw [input,out]
    exact congrArg BitEpochCostCutoff.Instruction.halt (emitWord_factor (safe d rfl))

end BitXCursor.Heap

set_option linter.hashCommand false in
#print axioms BitXCursor.Heap.parse
