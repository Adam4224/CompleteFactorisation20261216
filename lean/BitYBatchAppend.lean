module

public import BitYBatchBase

@[expose] public section

/-! Count the deterministic append using the same heap slots and link
updates as the prefix cursor. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCursor.Heap

variable {l : ℕ}

def SameDigits (s t : State 32 l) : Prop :=
  ∀ i ≤ s.top, (t.mem i).bit = (s.mem i).bit ∧ (t.mem i).link false = (s.mem i).link false

theorem preserve_raw {s t : State 32 l} {w : Word} {i : ℕ} (h : RawWord s.mem s.top w i)
    (le : s.top ≤ t.top) (same : SameDigits s t) : RawWord t.mem t.top w i := by
  induction h with
  | nil => exact .nil
  | cons pos room bit tail ih =>
    exact .cons pos (room.trans le) ((same _ room).1.trans bit) ((same _ room).2 ▸ ih)

private theorem append_alloc {P : Program 32 l} {s : State 32 l} {head last : Fin 32}
    (pc : Fin 7 → Fin l) (done : Fin l) (entry : s.pc = pc 0)
    (code : ∀ i, P.code (pc i) = appendCode head last pc done i) :
    BoundedSteps P 3 s {allocPair s nextCell (bitPtr (s.ptr trueTag) (s.bits bitReg)) 0 with pc := pc 3} := by
  let next := advance s (.fresh nextCell) (pc 1)
  have init : BoundedSteps P 1 s next := BoundedSteps.act entry (code 0)
  have test := step_test (s := next) rfl (code 1)
  cases b : s.bits bitReg with
  | false =>
    have test' : BitXHeap.step P next = .work 0 {next with pc := pc 3} := by
      simpa [next,advance,applyAct,b] using test
    simpa [next,advance,fresh_empty,bitPtr,b] using (init.trans (BoundedSteps.one test')).weaken (by decide : 1+1 ≤ 3)
  | true =>
    let left := {next with pc := pc 2}
    have test' : BitXHeap.step P next = .work 0 left := by
      simpa [left,next,advance,applyAct,b] using test
    have actual := BoundedSteps.act (s := left) rfl (code 2)
    simpa only [left,next,advance,act_pc,fresh_left _ (show trueTag ≠ nextCell by decide),
      bitPtr,b,ite_true] using init.trans ((BoundedSteps.one test').trans actual)

theorem append_steps {P : Program 32 l} {s : State 32 l} {head last : Fin 32}
    (pc : Fin 7 → Fin l) (done : Fin l) (entry : s.pc = pc 0)
    (code : ∀ i, P.code (pc i) = appendCode head last pc done i)
    (distinct : head ≠ last) (headCell : head ≠ nextCell) (lastCell : last ≠ nextCell)
    (null : s.ptr noneReg = 0) {base : ℕ} (bound : base ≤ s.top) {bs : Word}
    (before : Spine s.mem base s.top (s.ptr trueTag) bs (s.ptr head) (s.ptr last)) :
    ∃ t, BoundedSteps P 6 s t ∧ t.pc = done ∧ Appended base bs head last s t ∧ SameDigits s t := by
  let one := s.ptr trueTag
  let b := s.bits bitReg
  let a := {allocPair s nextCell (bitPtr one b) 0 with pc := pc 3}
  have alloc : BoundedSteps P 3 s a := append_alloc pc done entry code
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
    have branch : BoundedSteps P 1 a c := BoundedSteps.one (by
      simpa only [same _ lastCell,same _ (show noneReg ≠ nextCell by decide),null,empty,ite_true] using emptyEq)
    have first : BoundedSteps P 1 c e := BoundedSteps.act rfl (code 5)
    have second : BoundedSteps P 1 e t := BoundedSteps.act rfl (code 6)
    refine ⟨t,alloc.trans (branch.trans (first.trans second)),rfl,⟨?_,rfl,?_ ,?_,rfl,rfl,rfl⟩,?_⟩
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
    · intro i hi
      change (a.mem i).bit = _ ∧ (a.mem i).link false = _
      rw [old i hi]
      exact ⟨rfl,rfl⟩
  · have lastBound : base < s.ptr last := by
      cases bs with
      | nil => exact False.elim (empty before.empty.2)
      | cons _ _ => exact before.last_pos
    have lastLe : s.ptr last ≤ s.top := before.last_le
    let c := {a with pc := pc 4}
    let e := advance c (.link last nextCell true) (pc 6)
    let t := advance e (.move last nextCell) done
    have branch : BoundedSteps P 1 a c := BoundedSteps.one (by
      simpa only [same _ lastCell,same _ (show noneReg ≠ nextCell by decide),null,empty,ite_false] using emptyEq)
    have first : BoundedSteps P 1 c e := BoundedSteps.act rfl (code 4)
    have second : BoundedSteps P 1 e t := BoundedSteps.act rfl (code 6)
    have mem : t.mem = Function.update a.mem (s.ptr last)
        {a.mem (s.ptr last) with link := Function.update (a.mem (s.ptr last)).link true (s.top+1)} := by
      simp [t,e,c,advance,applyAct,Ops.store,logical,same _ lastCell,empty,new]
    have h1 : t.ptr head = s.ptr head := by
      simpa [t,e,c,advance,applyAct,Function.update_of_ne distinct] using same head headCell
    have h2 : t.ptr last = s.top+1 := by simp [t,e,c,advance,applyAct,new]
    have old' (i : ℕ) (hi : i ≤ s.top) (ne : i ≠ s.ptr last) : t.mem i = s.mem i := by
      rw [mem,Function.update_of_ne ne,old i hi]
    refine ⟨t,alloc.trans (branch.trans (first.trans second)),rfl,⟨?_,rfl,?_,?_,rfl,rfl,rfl⟩,?_⟩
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
    · intro i hi
      by_cases eq : i = s.ptr last
      · subst i
        simp [mem,old _ lastLe]
      · rw [old' i hi eq]
        exact ⟨rfl,rfl⟩


end BitYBatch
