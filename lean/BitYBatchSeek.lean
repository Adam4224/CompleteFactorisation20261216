module

public import BitYBatchCode

@[expose] public section

/-! Scan a low-endian budget to its first 1. The high sentinel terminates
the scan even while the budget's data digits are all zero. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCursor.Heap

inductive ZeroRun (mem : BitXHeap.Heap) (top : ℕ) : ℕ → ℕ → ℕ → Prop where
  | done (i : ℕ) : ZeroRun mem top 0 i i
  | next {i target n : ℕ} (bound : i ≤ top) (zero : (mem i).bit = false)
      (after : ZeroRun mem top n ((mem i).link false) target) : ZeroRun mem top (n+1) i target

theorem ZeroRun.mono {mem other : BitXHeap.Heap} {top high n i j : ℕ}
    (h : ZeroRun mem top n i j) (le : top ≤ high) (same : ∀ i ≤ top, other i = mem i) :
    ZeroRun other high n i j := by
  induction h with
  | done => exact .done _
  | next bound zero _ ih =>
    refine .next (bound.trans le) ((congrArg Node.bit (same _ bound)).trans zero) ?_
    rwa [same _ bound]

theorem ZeroRun.eq_at_zero {mem : BitXHeap.Heap} {top i j : ℕ}
    (h : ZeroRun mem top 0 i j) : i = j := by
  cases h
  rfl

structure SeekKept {p : BitXCode.T} (s t : State 32 (labels p)) : Prop where
  mem : t.mem = s.mem
  top : t.top = s.top
  ptr : ∀ i, i ≠ counterDigit → i ≠ nextDigit → t.ptr i = s.ptr i
  input : t.input = s.input
  out : t.out = s.out

theorem SeekKept.trans {p : BitXCode.T} {s t u : State 32 (labels p)}
    (h : SeekKept s t) (k : SeekKept t u) : SeekKept s u :=
  ⟨k.mem.trans h.mem,k.top.trans h.top,fun i hi hj => (k.ptr i hi hj).trans (h.ptr i hi hj),
    k.input.trans h.input,k.out.trans h.out⟩

inductive Sought {p : BitXCode.T} (s t : State 32 (labels p)) (digits : Word) : Prop where
  | zero (valueZero : value digits = 0) (pc : t.pc = oldPc p 28) : Sought s t digits
  | found (j : ℕ) (xs : Word) (digitShape : digits = List.replicate j false ++ true :: xs)
      (pc : t.pc = extraPc p 22)
      (seek : ZeroRun s.mem s.top j (s.ptr counterDigit) (t.ptr counterDigit))
      (oneBound : t.ptr counterDigit ≤ t.top)
      (one : (t.mem (t.ptr counterDigit)).bit = true)
      (after : RawWord t.mem t.top (xs ++ [true]) (t.ptr nextDigit)) : Sought s t digits

theorem seek_steps {p : BitXCode.T} {s : State 32 (labels p)} {digits : Word}
    (entry : s.pc = extraPc p 17) (nil : s.ptr noneReg = 0)
    (raw : RawWord s.mem s.top (digits ++ [true]) (s.ptr counterDigit)) :
    ∃ t, BoundedSteps (program p) (5*digits.length+2) s t ∧ SeekKept s t ∧ Sought s t digits := by
  induction digits generalizing s
  all_goals
    let a := advance s (.follow nextDigit counterDigit false) (extraPc p 18)
    have sa : BoundedSteps (program p) 1 s a :=
      BoundedSteps.act entry ((program_extra p 17).trans rfl)
    have aNext : a.ptr nextDigit = (s.mem (s.ptr counterDigit)).link false := by
      simp [a,advance,applyAct,logical]
    have aKept (i : Fin 32) (hi : i ≠ nextDigit) : a.ptr i = s.ptr i := by
      simp [a,advance,applyAct,Function.update_of_ne hi]
    have aNil : a.ptr noneReg = 0 := (aKept _ (by decide)).trans nil
  case nil =>
    obtain ⟨_,_,tail⟩ := raw.uncons
    let t := {a with pc := oldPc p 28}
    have at' : BoundedSteps (program p) 1 a t :=
      BoundedSteps.equal_yes rfl ((program_extra p 18).trans rfl) (aNext.trans (tail.zero.trans aNil.symm))
    exact ⟨t,sa.trans at',⟨rfl,rfl,fun i _ hi => aKept i hi,rfl,rfl⟩,.zero rfl rfl⟩
  case cons b digits ih =>
    obtain ⟨_,bit,tail⟩ := raw.uncons
    have pos : 0 < (s.mem (s.ptr counterDigit)).link false := by
      cases digits with
      | nil => exact tail.uncons.1
      | cons => exact tail.uncons.1
    let c := {a with pc := extraPc p 19}
    let r := advance c (.peek bitReg counterDigit) (extraPc p 20)
    have ac : BoundedSteps (program p) 1 a c :=
      BoundedSteps.equal_no rfl ((program_extra p 18).trans rfl) (by rw [aNext,aNil]; omega)
    have cr : BoundedSteps (program p) 1 c r := BoundedSteps.act rfl ((program_extra p 19).trans rfl)
    have rBit : r.bits bitReg = b := by
      change (s.mem (a.ptr counterDigit)).bit = b
      rw [aKept _ (by decide),bit]
    have rt := BoundedSteps.test (s := r) (j := extraPc p 21) (k := extraPc p 22) (r := bitReg)
      rfl ((program_extra p 20).trans rfl)
    cases b with
    | false =>
      let step := {r with pc := extraPc p 21}
      let mid := advance step (.move counterDigit nextDigit) (extraPc p 17)
      have rStep : BoundedSteps (program p) 1 r step := by
        simpa only [rBit,Bool.false_eq_true,ite_false] using rt
      have stepMid : BoundedSteps (program p) 1 step mid :=
        BoundedSteps.act rfl ((program_extra p 21).trans rfl)
      have midKept : SeekKept s mid := by
        refine ⟨rfl,rfl,?_,rfl,rfl⟩
        intro i hi hj
        simpa [mid,step,r,c,advance,applyAct,Function.update_of_ne hi] using aKept i hj
      have pointer : mid.ptr counterDigit = (s.mem (s.ptr counterDigit)).link false := by
        simpa [mid,step,r,c,advance,applyAct] using aNext
      have midNil : mid.ptr noneReg = 0 := (midKept.ptr _ (by decide) (by decide)).trans nil
      have midRaw : RawWord mid.mem mid.top (digits ++ [true]) (mid.ptr counterDigit) := by rwa [pointer]
      obtain ⟨t,finish,kept,found⟩ := ih rfl midNil midRaw
      have beginRun := sa.trans (ac.trans (cr.trans (rStep.trans stepMid)))
      refine ⟨t,(beginRun.trans finish).weaken (by simp only [List.length_cons]; omega),midKept.trans kept,?_⟩
      cases found with
      | zero z pc => exact .zero (by simp [value,z]) pc
      | found j xs shape pc path oneBound one after =>
        have bound : s.ptr counterDigit ≤ s.top := by cases raw with | cons _ room _ _ => exact room
        have path' : ZeroRun s.mem s.top j ((s.mem (s.ptr counterDigit)).link false) (t.ptr counterDigit) := by
          rw [← pointer]
          exact path
        exact .found (j+1) xs (by rw [shape]; rfl) pc (.next bound bit path') oneBound one after
    | true =>
      let t := {r with pc := extraPc p 22}
      have last : BoundedSteps (program p) 1 r t := by simpa only [rBit,ite_true] using rt
      refine ⟨t,(sa.trans (ac.trans (cr.trans last))).weaken (by simp only [List.length_cons]; omega),
        ⟨rfl,rfl,fun i _ hi => aKept i hi,rfl,rfl⟩,.found 0 digits rfl rfl ?_ ?_ ?_ ?_⟩
      · rw [show t.ptr counterDigit = s.ptr counterDigit from aKept counterDigit (by decide)]
        exact .done _
      · rw [show t.ptr counterDigit = s.ptr counterDigit from aKept counterDigit (by decide)]
        cases raw with | cons _ room _ _ => exact room
      · rw [show t.ptr counterDigit = s.ptr counterDigit from aKept counterDigit (by decide)]
        exact bit
      · rw [show t.ptr nextDigit = (s.mem (s.ptr counterDigit)).link false from aNext]
        exact tail

end BitYBatch
