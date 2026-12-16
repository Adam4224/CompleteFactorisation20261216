module

public import BitXCursorHeapAppend

@[expose] public section

/-! Read the immutable boot digit chain once. Conversion allocates each
new list cell and updates the next link at the end of that list. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree

variable {l : ℕ}

structure Converted (base : ℕ) (xs : Word) (head : Fin 32) (s t : State 32 l) : Prop where
  spine : Spine t.mem base t.top (s.ptr trueTag) xs (t.ptr head) (t.ptr scratchLast)
  top : s.top ≤ t.top
  protectedMem : ∀ j ≤ base, t.mem j = s.mem j
  registers : ∀ r, r ≠ head → r ≠ source → r ≠ scratchLast → r ≠ nextCell → t.ptr r = s.ptr r
  input : t.input = s.input
  out : t.out = s.out

private theorem head_ne {head r : Fin 32} (allowed : head = numberTree ∨ head = stageTree)
    (hn : r ≠ numberTree) (hk : r ≠ stageTree) : r ≠ head := by
  rcases allowed with rfl|rfl
  · exact hn
  · exact hk

private theorem convert_loop {P : Program 32 l} {s : State 32 l} {input head : Fin 32}
    (allowed : head = numberTree ∨ head = stageTree)
    (pc : Fin 13 → Fin l) (done : Fin l)
    (code : ∀ i, P.code (pc i) = convertCode input head pc done i)
    (entry : s.pc = pc 3) (null : s.ptr noneReg = 0) {base : ℕ} (bound : base ≤ s.top)
    {xs bs : Word} (raw : RawWord s.mem base xs (s.ptr source))
    (spine : Spine s.mem base s.top (s.ptr trueTag) bs (s.ptr head) (s.ptr scratchLast)) :
    ∃ t, Segment P s t ∧ t.pc = done ∧ Converted base (bs++xs) head s t := by
  have notSrc : source ≠ head := head_ne allowed (by decide) (by decide)
  have notLast : head ≠ scratchLast := (head_ne allowed (by decide) (by decide)).symm
  have notCell : head ≠ nextCell := (head_ne allowed (by decide) (by decide)).symm
  induction xs generalizing s bs with
  | nil =>
    have zero := raw.zero
    let t := {s with pc := done}
    have segment : Segment P s t := Segment.one (by
      simpa only [null,zero,ite_true] using step_equal (s := s) entry (code 3))
    refine ⟨t,segment,rfl,?_⟩
    simpa only [List.append_nil] using
      (show Converted base bs head s t from
        ⟨spine,le_rfl,fun _ _ => rfl,fun _ _ _ _ _ => rfl,rfl,rfl⟩)
  | cons b xs ih =>
    obtain ⟨pos,value,tail⟩ := raw.uncons
    let start := {s with pc := pc 4}
    let read := advance start (.peek bitReg source) (pc 5)
    let next := advance read (.follow source source false) (pc 6)
    have enter : Segment P s start := Segment.one (by
      simpa only [null,show s.ptr source ≠ 0 by omega,ite_false] using
        step_equal (s := s) entry (code 3))
    have stepRead : Segment P start read := segment_act rfl (code 4)
    have stepNext : Segment P read next := segment_act rfl (code 5)
    have pcAppend (i : Fin 7) :
        P.code (pc (Fin.natAdd 6 i)) =
          appendCode head scratchLast (fun j => pc (Fin.natAdd 6 j)) (pc 3) i := by
      simp only [code,convertCode,Fin.addCases_right]
    have nextPtr (r : Fin 32) (hr : r ≠ source) : next.ptr r = s.ptr r := by
      simp [next,read,start,advance,applyAct,Function.update_of_ne hr]
    have nextValue : next.bits bitReg = b := by
      simpa [next,read,start,advance,applyAct,logical] using value
    have nextSpine :
        Spine next.mem base next.top (next.ptr trueTag) bs (next.ptr head) (next.ptr scratchLast) := by
      rw [nextPtr _ (by decide),nextPtr _ notSrc.symm,nextPtr _ (by decide)]
      exact spine
    have nextNull : next.ptr noneReg = 0 := (nextPtr _ (by decide)).trans null
    obtain ⟨mid,segment,midPc,appended⟩ := append_segment (s := next)
      (fun i => pc (Fin.natAdd 6 i)) (pc 3) rfl pcAppend notLast notCell (by decide)
      nextNull bound nextSpine
    have midReg (r : Fin 32) (h : r ≠ head) (k : r ≠ scratchLast) (a : r ≠ nextCell) :
        mid.ptr r = next.ptr r := appended.registers r h k a
    have midTag : mid.ptr trueTag = next.ptr trueTag :=
      midReg _ (head_ne allowed (by decide) (by decide)) (by decide) (by decide)
    have midNull : mid.ptr noneReg = 0 :=
      (midReg _ (head_ne allowed (by decide) (by decide)) (by decide) (by decide)).trans nextNull
    have midTop : mid.top = s.top+1 := appended.top
    have midRaw : RawWord mid.mem base xs (mid.ptr source) := by
      rw [midReg source notSrc (by decide) (by decide)]
      exact tail.mono le_rfl appended.protectedMem
    have midSpine : Spine mid.mem base mid.top (mid.ptr trueTag) (bs++[b])
        (mid.ptr head) (mid.ptr scratchLast) := by
      simpa only [midTag,nextValue] using appended.spine
    have grows : s.top ≤ mid.top := by rw [midTop]; exact Nat.le_succ _
    obtain ⟨t,finish,eq,conv⟩ := ih midPc midNull (bound.trans grows) midRaw midSpine
    refine ⟨t,enter.trans (stepRead.trans (stepNext.trans (segment.trans finish))),eq,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · simpa only [List.append_assoc,List.singleton_append,midTag,nextPtr trueTag (by decide)] using conv.spine
    · exact grows.trans conv.top
    · exact fun j hj => (conv.protectedMem j hj).trans (appended.protectedMem j hj)
    · intro i h g k a
      exact (conv.registers i h g k a).trans ((midReg i h k a).trans (nextPtr i g))
    · exact conv.input.trans appended.input
    · exact conv.out.trans appended.out

theorem convert_segment {P : Program 32 l} {s : State 32 l} {input head : Fin 32}
    (allowed : head = numberTree ∨ head = stageTree)
    (pc : Fin 13 → Fin l) (done : Fin l)
    (code : ∀ i, P.code (pc i) = convertCode input head pc done i)
    (entry : s.pc = pc 0) (null : s.ptr noneReg = 0) {base : ℕ} (bound : base ≤ s.top)
    {xs : Word} (raw : RawWord s.mem base xs (s.ptr input)) :
    ∃ t, Segment P s t ∧ t.pc = done ∧ Converted base xs head s t := by
  have sourceHead : source ≠ head := head_ne allowed (by decide) (by decide)
  have headLast : head ≠ scratchLast := (head_ne allowed (by decide) (by decide)).symm
  let first := advance s (.move source input) (pc 1)
  let second := advance first (.clear head) (pc 2)
  let third := advance second (.clear scratchLast) (pc 3)
  have before : Segment P s third :=
    (segment_act entry (code 0)).trans ((segment_act rfl (code 1)).trans (segment_act rfl (code 2)))
  have sourceEq : third.ptr source = s.ptr input := by
    simp [third,second,first,advance,applyAct,Function.update_of_ne sourceHead,
      Function.update_of_ne (show source ≠ scratchLast by decide)]
  have keeps (r : Fin 32) (h : r ≠ head) (g : r ≠ source) (k : r ≠ scratchLast) :
      third.ptr r = s.ptr r := by
    simp [third,second,first,advance,applyAct,Function.update_of_ne h,Function.update_of_ne g,
      Function.update_of_ne k]
  have thirdNull : third.ptr noneReg = 0 :=
    (keeps _ (head_ne allowed (by decide) (by decide)) (by decide) (by decide)).trans null
  have thirdRaw : RawWord third.mem base xs (third.ptr source) := by rwa [sourceEq]
  have empty : Spine third.mem base third.top (third.ptr trueTag) [] (third.ptr head) (third.ptr scratchLast) := by
    have zero₁ : third.ptr head = 0 := by simp [third,second,advance,applyAct,logical,Function.update_of_ne headLast]
    have zero₂ : third.ptr scratchLast = 0 := by simp [third,advance,applyAct,logical]
    rw [zero₁,zero₂]
    exact .nil
  obtain ⟨t,seg,pcEq,conv⟩ := convert_loop allowed pc done code rfl thirdNull bound thirdRaw empty
  refine ⟨t,before.trans seg,pcEq,⟨?_,conv.top,conv.protectedMem,?_,conv.input,conv.out⟩⟩
  · simpa only [List.nil_append,keeps trueTag (head_ne allowed (by decide) (by decide)) (by decide) (by decide)]
      using conv.spine
  · intro r h g k a
    exact (conv.registers r h g k a).trans (keeps r h g k)

end BitXCursor.Heap
