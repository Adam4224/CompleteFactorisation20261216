module

public import BitXCursorHeapAppend
public import BitXHeapEval

@[expose] public section

/-! Persistent state of the wrapper. The prefix cells are after the
immutable code and input cells, so extending the prefix preserves them. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree BitXCode

def inputCode (N k : ℕ) (bs : Word) : T :=
  .pair (T.bits (encode N.size N)) (.pair (T.bits (encode k.size k)) (T.bits bs))

structure Ready (p : T) (N k base : ℕ) (bs : Word) (s : State 32 (labels p)) : Prop where
  top : base ≤ s.top
  code : Rep s.mem base p (s.ptr savedCode)
  number : Rep s.mem base (T.bits (encode N.size N)) (s.ptr numberTree)
  stage : Rep s.mem base (T.bits (encode k.size k)) (s.ptr stageTree)
  tag : Rep s.mem base (T.bit true) (s.ptr trueTag)
  prefixBits : Spine s.mem base s.top (s.ptr trueTag) bs (s.ptr seenHead) (s.ptr seenLast)
  null : s.ptr noneReg = 0
  nullMem : s.mem 0 = logical.empty
  input : s.input = encode N.size N
  out : s.out = Output.blank N.size

abbrev KeptRegister (r : Fin 32) : Prop := 16 ≤ r.val ∧ r.val ≤ 21 ∨ r = noneReg

theorem Ready.grow {p : T} {N k base : ℕ} {bs : Word} {s t : State 32 (labels p)}
    (h : Ready p N k base bs s) (g : Grows s t)
    (reg : ∀ i, KeptRegister i → t.ptr i = s.ptr i) (input : t.input = s.input) (out : t.out = s.out) :
    Ready p N k base bs t := by
  have same (i : ℕ) (hi : i ≤ base) : t.mem i = s.mem i := g.mem i (hi.trans h.top)
  refine ⟨h.top.trans g.le,?_,?_,?_,?_,?_,?_,(same 0 (Nat.zero_le _)).trans h.nullMem,
    input.trans h.input,out.trans h.out⟩
  · rw [reg _ (by decide)]; exact h.code.mono le_rfl same
  · rw [reg _ (by decide)]; exact h.number.mono le_rfl same
  · rw [reg _ (by decide)]; exact h.stage.mono le_rfl same
  · rw [reg _ (by decide)]; exact h.tag.mono le_rfl same
  · rw [reg trueTag (by decide),reg seenHead (by decide),reg seenLast (by decide)]
    exact h.prefixBits.mono g.le (fun i _ hi => g.mem i hi)
  · exact (reg _ (by decide)).trans h.null

theorem Ready.append {p : T} {N k base : ℕ} {bs : Word} {s t : State 32 (labels p)}
    (h : Ready p N k base bs s) (a : Appended base bs seenHead seenLast s t) :
    Ready p N k base (bs++[s.bits bitReg]) t := by
  have tagEquality := a.registers trueTag (by decide) (by decide) (by decide)
  refine ⟨h.top.trans (by rw [a.top]; exact Nat.le_succ _),?_,?_,?_,?_,?_,?_,
    (a.protectedMem 0 (Nat.zero_le _)).trans h.nullMem,a.input.trans h.input,a.out.trans h.out⟩
  · rw [a.registers savedCode (by decide) (by decide) (by decide)]
    exact h.code.mono le_rfl a.protectedMem
  · rw [a.registers numberTree (by decide) (by decide) (by decide)]
    exact h.number.mono le_rfl a.protectedMem
  · rw [a.registers stageTree (by decide) (by decide) (by decide)]
    exact h.stage.mono le_rfl a.protectedMem
  · rw [tagEquality]
    exact h.tag.mono le_rfl a.protectedMem
  · rw [tagEquality]
    exact a.spine
  · exact (a.registers noneReg (by decide) (by decide) (by decide)).trans h.null

def prepareOps : List (Act 32) :=
  pairOps innerArg stageTree seenHead ++ pairOps 3 numberTree innerArg ++
    [.move 2 savedCode,.clear 5]

def preparePc (p : T) (i : ℕ) : Fin (labels p) :=
  if h : i < prepareOps.length then outerPc p ⟨28+i,by
    change i < 8 at h
    change 28+i < 69
    omega⟩ else corePc p 0

theorem prepare_instruction (p : T) (i : ℕ) (hi : i < prepareOps.length) :
    (program p).code (preparePc p i) = .act prepareOps[i] (preparePc p (i+1)) := by
  change i < 8 at hi
  have pc : preparePc p i = outerPc p ⟨28+i,by change 28+i < 69; omega⟩ :=
    dite_eq_left hi (t := fun h => outerPc p ⟨28+i,by change 28+i < 69; omega⟩)
      (e := fun _ => corePc p 0)
  rw [pc,program_outer]
  interval_cases i <;> rfl

theorem prepare_segment {p : T} {N k base : ℕ} {bs : Word} {s : State 32 (labels p)}
    (entry : s.pc = inspectPc p) (h : Ready p N k base bs s) :
    ∃ t, Segment (program p) s t ∧ t.pc = corePc p 0 ∧ t.ptr 5 = 0 ∧
      Rep t.mem t.top p (t.ptr 2) ∧ Rep t.mem t.top (inputCode N k bs) (t.ptr 3) ∧
      Ready p N k base bs t := by
  let inner := allocPair s innerArg (s.ptr stageTree) (s.ptr seenHead)
  let arg := allocPair inner 3 (inner.ptr numberTree) (inner.ptr innerArg)
  let t := {straight [.move 2 savedCode,.clear 5] arg with pc := corePc p 0}
  have exactState : {straight prepareOps s with pc := corePc p 0} = t := by
    simp only [prepareOps,straight_append]
    rw [pair_ops_eq _ (dst := innerArg) (left := stageTree) (right := seenHead)
      (hl := by decide) (hr := by decide)]
    rw [pair_ops_eq _ (dst := 3) (left := numberTree) (right := innerArg)
      (hl := by decide) (hr := by decide)]
  have path := straight_segment prepareOps (preparePc p) entry (prepare_instruction p)
  have run : Segment (program p) s t := by
    rw [show preparePc p prepareOps.length = corePc p 0 from rfl,exactState] at path
    exact path
  have innerG : Grows s inner := allocPair_grows s innerArg _ _
  have argG : Grows inner arg := allocPair_grows inner 3 _ _
  have lastG : Grows arg t := ⟨le_rfl,fun _ _ => rfl⟩
  have grow := innerG.trans (argG.trans lastG)
  have innRep : Rep inner.mem inner.top (.pair (T.bits (encode k.size k)) (T.bits bs)) (inner.ptr innerArg) :=
    allocPair_rep s innerArg (h.stage.mono h.top (fun _ _ => rfl))
      (h.prefixBits.rep (h.tag.mono h.top (fun _ _ => rfl)))
  have fullN : Rep inner.mem inner.top (T.bits (encode N.size N)) (inner.ptr numberTree) := by
    rw [allocPair_ptr_other _ _ _ (show numberTree ≠ innerArg by decide)]
    exact (h.number.mono h.top (fun _ _ => rfl)).grow innerG
  have argRep : Rep arg.mem arg.top (inputCode N k bs) (arg.ptr 3) :=
    allocPair_rep inner 3 fullN innRep
  have ptr (i : Fin 32) (hi : KeptRegister i) : t.ptr i = s.ptr i := by
    obtain ⟨u,v,w,z⟩ : i ≠ innerArg ∧ i ≠ 3 ∧ i ≠ 2 ∧ i ≠ 5 := by
      rcases hi with hh|rfl
      · refine ⟨?_,?_,?_,?_⟩
        · intro same
          have eq : i.val = 27 := congrArg Fin.val same
          omega
        · intro same
          have eq : i.val = 3 := congrArg Fin.val same
          omega
        · intro same
          have eq : i.val = 2 := congrArg Fin.val same
          omega
        · intro same
          have eq : i.val = 5 := congrArg Fin.val same
          omega
      · decide
    simp [t,arg,inner,straight,applyAct,logical,allocPair,Function.update_of_ne u,
      Function.update_of_ne v,Function.update_of_ne w,Function.update_of_ne z]
  have codePtr : t.ptr 2 = s.ptr savedCode := by
    simp [t,arg,inner,straight,applyAct,logical,allocPair,savedCode,innerArg]
  have argPtr : t.ptr 3 = arg.ptr 3 := by simp [t,straight,applyAct,logical]
  refine ⟨t,run,rfl,by simp [t,straight,applyAct,logical],?_,?_,h.grow grow ptr rfl rfl⟩
  · rw [codePtr]
    exact (h.code.mono h.top (fun _ _ => rfl)).grow grow
  · rw [argPtr]
    exact argRep.grow lastG

theorem pending_segment {p : T} {N k base : ℕ} {bs : Word} {s : State 32 (labels p)}
    (entry : s.pc = appendPc p 0) (h : Ready p N k base bs s) :
    ∃ t, Segment (program p) s t ∧ t.pc = inspectPc p ∧
      Ready p N k base (bs++[s.bits bitReg]) t := by
  obtain ⟨t,run,eq,appended⟩ := append_segment (appendPc p) (inspectPc p) entry (program_append p)
    (by decide) (by decide) (by decide) h.null h.top h.prefixBits
  exact ⟨t,run,eq,h.append appended⟩

end BitXCursor.Heap
