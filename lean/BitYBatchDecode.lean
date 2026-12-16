module

public import BitYBatchCode
public import BitYBatchAppend

@[expose] public section

/-! Decode the tagged stage word and expose the independent budget digits. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCursor.Heap

structure Decoded {p : BitXCode.T} (base : ℕ) (bs rest : Word)
    (s t : State 32 (labels p)) : Prop where
  spine : Spine t.mem base t.top (s.ptr trueTag) bs (t.ptr stageTree) (t.ptr scratchLast)
  counter : RawWord t.mem base rest (t.ptr counterRoot)
  top : s.top ≤ t.top
  protectedMem : ∀ i ≤ base, t.mem i = s.mem i
  registers : ∀ i, i ≠ stageTree → i ≠ source → i ≠ scratchLast → i ≠ nextCell →
    i ≠ counterRoot → t.ptr i = s.ptr i
  input : t.input = s.input
  out : t.out = s.out

private theorem loop {p : BitXCode.T} {s : State 32 (labels p)}
    (entry : s.pc = extraPc p 2) (null : s.ptr noneReg = 0) {base : ℕ} (bt : base ≤ s.top)
    {xs bs rest : Word} (raw : RawWord s.mem base (tagged xs ++ false :: rest) (s.ptr source))
    (spine : Spine s.mem base s.top (s.ptr trueTag) bs (s.ptr stageTree) (s.ptr scratchLast)) :
    ∃ t, BoundedSteps (program p) (11*xs.length+3) s t ∧ t.pc = extraPc p 16 ∧
      Decoded base (bs++xs) rest s t := by
  induction xs generalizing s bs with
  | nil =>
    obtain ⟨_,bit,tail⟩ := raw.uncons
    let a := advance s (.peek bitReg source) (extraPc p 3)
    let b := {a with pc := extraPc p 4}
    let t := advance b (.follow counterRoot source false) (extraPc p 16)
    have first : BoundedSteps (program p) 1 s a :=
      BoundedSteps.act entry (by rw [program_extra]; rfl)
    have flag : a.bits bitReg = false := by simpa [a,advance,applyAct,logical] using bit
    have second : BoundedSteps (program p) 1 a b := by
      simpa only [flag,Bool.false_eq_true,ite_false] using
        (BoundedSteps.test (P := program p) (s := a) (j := extraPc p 4) (k := extraPc p 5)
          (r := bitReg) rfl ((program_extra p 3).trans rfl))
    have third : BoundedSteps (program p) 1 b t :=
      BoundedSteps.act rfl (by rw [program_extra]; rfl)
    have keeps (i : Fin 32) (h : i ≠ counterRoot) : t.ptr i = s.ptr i := by
      simp [t,b,a,advance,applyAct,Function.update_of_ne h]
    have count : t.ptr counterRoot = (s.mem (s.ptr source)).link false := by
      simp [t,b,a,advance,applyAct,logical]
    refine ⟨t,first.trans (second.trans third),rfl,⟨?_,?_,le_rfl,fun _ _ => rfl,
      fun i _ _ _ _ hi => keeps i hi,rfl,rfl⟩⟩
    · rw [List.append_nil,keeps stageTree (by decide),keeps scratchLast (by decide)]
      exact spine
    · rw [count]
      exact tail
  | cons b xs ih =>
    obtain ⟨_,flag,tagTail⟩ := raw.uncons
    obtain ⟨_,bit,tail⟩ := tagTail.uncons
    let a := advance s (.peek bitReg source) (extraPc p 3)
    let marked := {a with pc := extraPc p 5}
    let atBit := advance marked (.follow source source false) (extraPc p 6)
    let read := advance atBit (.peek bitReg source) (extraPc p 7)
    let next := advance read (.follow source source false) (extraPc p 8)
    have first : BoundedSteps (program p) 1 s a :=
      BoundedSteps.act entry (by rw [program_extra]; rfl)
    have isTag : a.bits bitReg = true := by simpa [a,advance,applyAct,logical] using flag
    have second : BoundedSteps (program p) 1 a marked := by
      simpa only [isTag,ite_true] using
        (BoundedSteps.test (P := program p) (s := a) (j := extraPc p 4) (k := extraPc p 5)
          (r := bitReg) rfl ((program_extra p 3).trans rfl))
    have third : BoundedSteps (program p) 1 marked atBit := BoundedSteps.act rfl (by rw [program_extra]; rfl)
    have fourth : BoundedSteps (program p) 1 atBit read := BoundedSteps.act rfl ((program_extra p 6).trans rfl)
    have fifth : BoundedSteps (program p) 1 read next := BoundedSteps.act rfl ((program_extra p 7).trans rfl)
    have nextPtr (i : Fin 32) (h : i ≠ source) : next.ptr i = s.ptr i := by
      simp [next,read,atBit,marked,a,advance,applyAct,Function.update_of_ne h]
    have pos : next.ptr source = (s.mem ((s.mem (s.ptr source)).link false)).link false := by
      simp [next,read,atBit,marked,a,advance,applyAct,logical]
    have nextValue : next.bits bitReg = b := by
      simpa [next,read,atBit,marked,a,advance,applyAct,logical] using bit
    have nextSpine : Spine next.mem base next.top (next.ptr trueTag) bs
        (next.ptr stageTree) (next.ptr scratchLast) := by
      rw [nextPtr _ (by decide),nextPtr _ (by decide),nextPtr _ (by decide)]
      exact spine
    obtain ⟨mid,written,midPc,appended,_⟩ := append_steps (s := next)
      (tagAppendPc p) (extraPc p 2) rfl (tag_append_code p) (by decide) (by decide) (by decide)
      ((nextPtr _ (by decide)).trans null) bt nextSpine
    have midReg (i : Fin 32) (h : i ≠ stageTree) (k : i ≠ scratchLast) (a : i ≠ nextCell) :
        mid.ptr i = next.ptr i := appended.registers i h k a
    have midTag : mid.ptr trueTag = next.ptr trueTag := midReg _ (by decide) (by decide) (by decide)
    have midNull : mid.ptr noneReg = 0 :=
      (midReg _ (by decide) (by decide) (by decide)).trans ((nextPtr _ (by decide)).trans null)
    have midTop : s.top ≤ mid.top := by rw [appended.top]; exact Nat.le_succ _
    have midRaw : RawWord mid.mem base (tagged xs ++ false :: rest) (mid.ptr source) := by
      rw [midReg _ (by decide) (by decide) (by decide),pos]
      exact tail.mono le_rfl appended.protectedMem
    have midSpine : Spine mid.mem base mid.top (mid.ptr trueTag) (bs++[b])
        (mid.ptr stageTree) (mid.ptr scratchLast) := by
      simpa only [midTag,nextValue] using appended.spine
    obtain ⟨t,finish,eq,decoded⟩ := ih midPc midNull (bt.trans midTop) midRaw midSpine
    have beginRun := first.trans (second.trans (third.trans (fourth.trans (fifth.trans written))))
    refine ⟨t,(beginRun.trans finish).weaken (by simp only [List.length_cons]; omega),eq,⟨?_,?_,
      midTop.trans decoded.top,?_,?_,decoded.input.trans appended.input,decoded.out.trans appended.out⟩⟩
    · simpa only [List.append_assoc,List.singleton_append,midTag,nextPtr trueTag (by decide)] using decoded.spine
    · exact decoded.counter
    · exact fun i hi => (decoded.protectedMem i hi).trans (appended.protectedMem i hi)
    · intro i h₁ h₂ h₃ h₄ h₅
      exact (decoded.registers i h₁ h₂ h₃ h₄ h₅).trans ((midReg i h₁ h₃ h₄).trans (nextPtr i h₂))

theorem decode_steps {p : BitXCode.T} {s : State 32 (labels p)}
    (entry : s.pc = oldPc p 15) (null : s.ptr noneReg = 0) {base : ℕ} (bt : base ≤ s.top)
    {xs rest : Word} (raw : RawWord s.mem base (tagged xs ++ false :: rest) (s.ptr 1)) :
    ∃ t, BoundedSteps (program p) (11*xs.length+6) s t ∧ t.pc = extraPc p 16 ∧ Decoded base xs rest s t := by
  let a := advance s (.move source 1) (extraPc p 0)
  let b := advance a (.clear stageTree) (extraPc p 1)
  let c := advance b (.clear scratchLast) (extraPc p 2)
  have path : BoundedSteps (program p) 3 s c :=
    (BoundedSteps.act entry (decode_code p)).trans
      ((BoundedSteps.act rfl ((program_extra p 0).trans rfl)).trans
        (BoundedSteps.act rfl ((program_extra p 1).trans rfl)))
  have keep (i : Fin 32) (h : i ≠ source) (j : i ≠ stageTree) (k : i ≠ scratchLast) :
      c.ptr i = s.ptr i := by
    simp [c,b,a,advance,applyAct,Function.update_of_ne h,Function.update_of_ne j,Function.update_of_ne k]
  have cnull : c.ptr noneReg = 0 := (keep _ (by decide) (by decide) (by decide)).trans null
  have src : c.ptr source = s.ptr 1 := by simp [c,b,a,advance,applyAct,source,stageTree,scratchLast]
  have empty : Spine c.mem base c.top (c.ptr trueTag) [] (c.ptr stageTree) (c.ptr scratchLast) := by
    have h : c.ptr stageTree = 0 := by simp [c,b,advance,applyAct,logical,stageTree,scratchLast]
    have k : c.ptr scratchLast = 0 := by simp [c,advance,applyAct,logical]
    rw [h,k]
    exact .nil
  obtain ⟨t,run,eq,decoded⟩ := loop rfl cnull bt (src ▸ raw) empty
  refine ⟨t,(path.trans run).weaken (by omega),eq,⟨?_,decoded.counter,decoded.top,decoded.protectedMem,?_,
    decoded.input,decoded.out⟩⟩
  · simpa only [List.nil_append,keep trueTag (by decide) (by decide) (by decide)] using decoded.spine
  · intro i h₁ h₂ h₃ h₄ h₅
    exact (decoded.registers i h₁ h₂ h₃ h₄ h₅).trans (keep i h₂ h₁ h₃)

end BitYBatch
