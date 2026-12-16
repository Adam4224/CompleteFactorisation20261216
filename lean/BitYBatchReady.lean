module

public import BitYBatchCode
public import BitYBatchAppend
public import BitXCursorHeapReady

@[expose] public section

/-! Preserve the ordinary evaluator inputs while the wrapper gathers bits.
The X data invariant is independent of the program counter. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCode
open BitXCursor.Heap

def view (p : T) (s : State 32 (labels p)) : State 32 (BitXCursor.Heap.labels p) :=
  ⟨BitXCursor.Heap.outerPc p 0,s.bits,s.ptr,s.top,s.mem,s.input,s.out⟩

abbrev Ready (p : T) (N k base : ℕ) (bs : Word) (s : State 32 (labels p)) :=
  BitXCursor.Heap.Ready p N k base bs (view p s)

theorem ready_grow {p : T} {N k base : ℕ} {bs : Word} {s t : State 32 (labels p)}
    (h : Ready p N k base bs s) (g : Grows s t)
    (reg : ∀ i, KeptRegister i → t.ptr i = s.ptr i) (input : t.input = s.input) (out : t.out = s.out) :
    Ready p N k base bs t :=
  h.grow ⟨g.le,g.mem⟩ reg input out

theorem ready_append {p : T} {N k base : ℕ} {bs : Word} {s t : State 32 (labels p)}
    (h : Ready p N k base bs s) (a : Appended base bs seenHead seenLast s t) :
    Ready p N k base (bs++[s.bits bitReg]) t :=
  h.append ⟨a.spine,a.top,a.protectedMem,a.registers,a.bits,a.input,a.out⟩

theorem append_fair_steps {p : T} {N k base : ℕ} {bs : Word} {s : State 32 (labels p)}
    (entry : s.pc = fairAppendPc p 0) (h : Ready p N k base bs s)
    {digits : Word} (counter : RawWord s.mem s.top digits (s.ptr counterRoot)) :
    ∃ t, BoundedSteps (program p) 6 s t ∧ t.pc = extraPc p 16 ∧
      Ready p N k base (bs++[s.bits bitReg]) t ∧ RawWord t.mem t.top digits (t.ptr counterRoot) := by
  obtain ⟨t,run,eq,a,fields⟩ := append_steps (fairAppendPc p) (extraPc p 16) entry (fair_append_code p)
    (by decide) (by decide) (by decide) h.null h.top h.prefixBits
  refine ⟨t,run,eq,ready_append h a,?_⟩
  rw [a.registers _ (by decide) (by decide) (by decide)]
  exact preserve_raw counter (by rw [a.top]; exact Nat.le_succ _) fields

private theorem prepare_at (p : T) (i : ℕ) (hi : i < prepareOps.length) :
    preparePc p i = BitXCursor.Heap.outerPc p ⟨28+i,by change 28+i < 69; change i < 8 at hi; omega⟩ :=
  dite_eq_left hi (t := fun h => BitXCursor.Heap.outerPc p ⟨28+i,by
    change 28+i < 69
    change i < 8 at h
    omega⟩) (e := fun _ => BitXCursor.Heap.corePc p 0)

theorem prepare_instruction (p : T) (i : ℕ) (hi : i < prepareOps.length) :
    (program p).code (liftPc p (preparePc p i)) =
      .act prepareOps[i] (liftPc p (preparePc p (i+1))) := by
  let j : Fin BitXCursor.Heap.WrapperLabels := ⟨28+i,by change 28+i < 69; change i < 8 at hi; omega⟩
  have pc : preparePc p i = BitXCursor.Heap.outerPc p j := prepare_at p i hi
  have r : i < 8 := hi
  have localCode := unaltered_outer p j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)
  have wrapped : BitXCursor.Heap.outerCode p j =
      .act prepareOps[i] (preparePc p (i+1)) := by
    rw [← BitXCursor.Heap.program_outer,← pc]
    exact BitXCursor.Heap.prepare_instruction p i hi
  rw [pc]
  exact localCode.trans (congrArg (Op.relabel (liftPc p)) wrapped)

theorem prepare_steps {p : T} {N k base : ℕ} {bs : Word} {s : State 32 (labels p)}
    (entry : s.pc = oldPc p 28) (h : Ready p N k base bs s) :
    ∃ t, BoundedSteps (program p) 8 s t ∧ t.pc = liftPc p (BitXCursor.Heap.corePc p 0) ∧ t.ptr 5 = 0 ∧
      Rep t.mem t.top p (t.ptr 2) ∧ Rep t.mem t.top (inputCode N k bs) (t.ptr 3) ∧
      Ready p N k base bs t := by
  let inner := allocPair s innerArg (s.ptr stageTree) (s.ptr seenHead)
  let arg := allocPair inner 3 (inner.ptr numberTree) (inner.ptr innerArg)
  let t := {straight [.move 2 savedCode,.clear 5] arg with pc := liftPc p (BitXCursor.Heap.corePc p 0)}
  have exactState : {straight prepareOps s with pc := liftPc p (BitXCursor.Heap.corePc p 0)} = t := by
    simp only [prepareOps,straight_append]
    rw [pair_ops_eq _ (dst := innerArg) (left := stageTree) (right := seenHead)
      (hl := by decide) (hr := by decide)]
    rw [pair_ops_eq _ (dst := 3) (left := numberTree) (right := innerArg)
      (hl := by decide) (hr := by decide)]
  have path := straight_steps (P := program p) prepareOps (liftPc p ∘ preparePc p) entry (prepare_instruction p)
  have run : BoundedSteps (program p) 8 s t := by
    change Steps (program p) 8 s {straight prepareOps s with pc := liftPc p (BitXCursor.Heap.corePc p 0)} at path
    exact BoundedSteps.ofSteps (exactState ▸ path)
  have innerG : Grows s inner := allocPair_grows s innerArg _ _
  have argG : Grows inner arg := allocPair_grows inner 3 _ _
  have lastG : Grows arg t := ⟨le_rfl,fun _ _ => rfl⟩
  have grow := innerG.trans (argG.trans lastG)
  have innRep : Rep inner.mem inner.top (.pair (T.bits (encode k.size k)) (T.bits bs)) (inner.ptr innerArg) :=
    allocPair_rep s innerArg (h.stage.mono h.top (fun _ _ => rfl))
      (h.prefixBits.rep (h.tag.mono h.top (fun _ _ => rfl)))
  have fullN : Rep inner.mem inner.top (T.bits (encode N.size N)) (inner.ptr numberTree) := by
    rw [allocPair_ptr_other _ _ _ (show numberTree ≠ innerArg by decide)]
    exact h.number.mono (h.top.trans innerG.le) (fun i hi => innerG.mem i (hi.trans h.top))
  have argRep : Rep arg.mem arg.top (inputCode N k bs) (arg.ptr 3) :=
    allocPair_rep inner 3 fullN innRep
  have ptr (i : Fin 32) (hi : KeptRegister i) : t.ptr i = s.ptr i := by
    obtain ⟨u,v,w,z⟩ : i ≠ innerArg ∧ i ≠ 3 ∧ i ≠ 2 ∧ i ≠ 5 := by
      rcases hi with hh|rfl
      · refine ⟨?_,?_,?_,?_⟩
        · intro same; have eq : i.val = 27 := congrArg Fin.val same; omega
        · intro same; have eq : i.val = 3 := congrArg Fin.val same; omega
        · intro same; have eq : i.val = 2 := congrArg Fin.val same; omega
        · intro same; have eq : i.val = 5 := congrArg Fin.val same; omega
      · decide
    simp [t,arg,inner,straight,applyAct,logical,allocPair,Function.update_of_ne u,
      Function.update_of_ne v,Function.update_of_ne w,Function.update_of_ne z]
  have codePtr : t.ptr 2 = s.ptr savedCode := by
    simp [t,arg,inner,straight,applyAct,logical,allocPair,savedCode,innerArg]
  have argPtr : t.ptr 3 = arg.ptr 3 := by simp [t,straight,applyAct,logical]
  refine ⟨t,run,rfl,by simp [t,straight,applyAct,logical],?_,?_,ready_grow h grow ptr rfl rfl⟩
  · rw [codePtr]
    exact h.code.mono (h.top.trans grow.le) (fun i hi => grow.mem i (hi.trans h.top))
  · rw [argPtr]
    exact argRep.grow lastG

end BitYBatch
