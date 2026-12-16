module

public import BitXCursorHeapConvert
public import BitXCursorHeapReady

@[expose] public section

/-! The initialization segment runs from the actual binary-input state.
It mounts the fixed inspector code and converts each input word once. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree BitXCode

structure RawBoot (p : T) (N k : ℕ) (s : State 32 (labels p)) : Prop where
  number : RawWord s.mem s.top (encode N.size N) (s.ptr 0)
  stage : RawWord s.mem s.top (encode k.size k) (s.ptr 1)
  nullMem : s.mem 0 = logical.empty
  input : s.input = encode N.size N
  out : s.out = Output.blank N.size

theorem raw_boot (p : T) (N k : ℕ) : RawBoot p N k (BitXHeap.start (program p) N k) := by
  let m : BitXHeap.Heap := logical.save (fun _ => logical.empty) logical.null logical.empty
  let x := encode N.size N
  let y := encode k.size k
  obtain ⟨n,t,a,e₁⟩ : ∃ n t a, install logical m 0 x = (n,t,a) := ⟨_,_,_,rfl⟩
  obtain ⟨j,u,b,e₂⟩ : ∃ j u b, install logical a t y = (j,u,b) := ⟨_,_,_,rfl⟩
  have hx := install_raw m 0 x
  have hy := install_raw a t y
  rw [e₁] at hx
  rw [e₂] at hy
  have initial : BitXHeap.start (program p) N k =
      ⟨mountPc p 0,fun _ => false,
        fun i => if i = 0 then n else if i = 1 then j else 0,u,b,x,Output.blank N.size⟩ := by
    unfold BitXHeap.start BitXHeap.boot
    have first : install logical (logical.save (fun _ => logical.empty) logical.null logical.empty)
        logical.null (encode N.size N) = (n,t,a) := e₁
    dsimp only
    rw [first]
    dsimp only
    rw [e₂]
    simp only [encode_length,program,logical]
    rfl
  rw [initial]
  have zero : b 0 = logical.empty := by
    rw [hy.2.2 0 (Nat.zero_le _),hx.2.2 0 le_rfl]
    simp [m,logical]
  refine ⟨?_,?_,zero,rfl,rfl⟩
  · simpa using hx.1.mono hy.2.1 hy.2.2
  · simpa using hy.1

theorem RawBoot.grow {p : T} {N k : ℕ} {s t : State 32 (labels p)}
    (h : RawBoot p N k s) (g : Grows s t) (kept : BootKept s t) : RawBoot p N k t := by
  refine ⟨?_,?_,(g.mem 0 (Nat.zero_le _)).trans h.nullMem,kept.input.trans h.input,kept.out.trans h.out⟩
  · rw [kept.number]; exact h.number.mono g.le g.mem
  · rw [kept.stage]; exact h.stage.mono g.le g.mem

structure Begun (p : T) (s : State 32 (labels p)) : Prop where
  code : Rep s.mem s.top p (s.ptr savedCode)
  tag : Rep s.mem s.top (T.bit true) (s.ptr trueTag)
  root : s.ptr seenHead = 0
  last : s.ptr seenLast = 0
  null : s.ptr noneReg = 0

theorem begin_segment {p : T} {s : State 32 (labels p)}
    (label : s.pc = outerPc p 0) (rep : Rep s.mem s.top p (s.ptr codeHandle)) :
    ∃ t, Segment (program p) s t ∧ t.pc = numberPc p 0 ∧ Grows s t ∧ BootKept s t ∧ Begun p t := by
  let a := advance s (.move savedCode codeHandle) (outerPc p 1)
  let b := advance a (.fresh trueTag) (outerPc p 66)
  let c := advance b (.clear seenHead) (outerPc p 67)
  let d := advance c (.clear seenLast) (outerPc p 68)
  let t := advance d (.clear noneReg) (outerPc p 2)
  have sa : Segment (program p) s a := segment_act label (by rw [program_outer]; rfl)
  have ab : Segment (program p) a b := segment_act (p := outerPc p 1) rfl (by rw [program_outer]; rfl)
  have bc : Segment (program p) b c := segment_act (p := outerPc p 66) rfl (by rw [program_outer]; rfl)
  have cd : Segment (program p) c d := segment_act (p := outerPc p 67) rfl (by rw [program_outer]; rfl)
  have dt : Segment (program p) d t := segment_act (p := outerPc p 68) rfl (by rw [program_outer]; rfl)
  have affects : t.mem = Function.update s.mem (s.top+1) logical.empty := rfl
  have grows : Grows s t := ⟨Nat.le_succ _,fun i hi =>
    by rw [affects,Function.update_of_ne (show i ≠ s.top+1 by omega)]⟩
  have kept (i : Fin 32) (h₁ : i ≠ savedCode) (h₂ : i ≠ trueTag) (h₃ : i ≠ seenHead)
      (h₄ : i ≠ seenLast) (h₅ : i ≠ noneReg) : t.ptr i = s.ptr i := by
    simp [t,d,c,b,a,advance,applyAct,logical,Function.update_of_ne h₁,Function.update_of_ne h₂,
      Function.update_of_ne h₃,Function.update_of_ne h₄,Function.update_of_ne h₅]
  have ptrCode : t.ptr savedCode = s.ptr codeHandle := by
    simp [t,d,c,b,a,advance,applyAct,logical,savedCode,trueTag,seenHead,seenLast,noneReg]
  have ptrTrue : t.ptr trueTag = s.top+1 := by
    simp [t,d,c,b,a,advance,applyAct,logical,trueTag,seenHead,seenLast,noneReg]
  refine ⟨t,sa.trans (ab.trans (bc.trans (cd.trans dt))),rfl,grows,
    ⟨kept 0 (by decide) (by decide) (by decide) (by decide) (by decide),
     kept 1 (by decide) (by decide) (by decide) (by decide) (by decide),rfl,rfl⟩,
    ⟨?_,?_,?_,?_,?_⟩⟩
  · rw [ptrCode]; exact rep.grow grows
  · rw [ptrTrue]
    refine .pair (Nat.succ_pos _) (le_refl _) ?_ ?_
    · simp only [affects,Function.update_self,Ops.empty,logical]
      exact .nil
    · simp only [affects,Function.update_self,Ops.empty,logical]
      exact .nil
  · simp [t,d,c,advance,applyAct,logical,seenHead,seenLast,noneReg]
  · simp [t,d,advance,applyAct,logical,seenLast,noneReg]
  · simp [t,advance,applyAct,logical]

theorem boot_segment (p : T) (N k : ℕ) :
    ∃ t base, Segment (program p) (BitXHeap.start (program p) N k) t ∧
      t.pc = inspectPc p ∧ Ready p N k base [] t := by
  let boot := BitXHeap.start (program p) N k
  let mounted := {straight (mountOps p) boot with pc := outerPc p 0}
  have mountPath : Segment (program p) boot mounted := segment_mount p boot rfl
  have mountProof := mount_ops p boot
  have bootRaw := raw_boot p N k
  have mountRaw : RawBoot p N k mounted :=
    bootRaw.grow ⟨mountProof.grows.le,mountProof.grows.mem⟩
      ⟨mountProof.kept.number,mountProof.kept.stage,mountProof.kept.input,mountProof.kept.out⟩
  obtain ⟨initial,starts,initPc,initG,initKeep,init⟩ := begin_segment (s := mounted) rfl mountProof.code
  have initRaw := mountRaw.grow initG initKeep
  obtain ⟨num,numRun,numPc,numInv⟩ := convert_segment
    (Or.inl rfl : numberTree = numberTree ∨ numberTree = stageTree)
    (numberPc p) (outerPc p 15) (program_number p) initPc init.null le_rfl initRaw.number
  have numPtr (i : Fin 32) (h₁ : i ≠ numberTree) (h₂ : i ≠ source)
      (h₃ : i ≠ scratchLast) (h₄ : i ≠ nextCell) : num.ptr i = initial.ptr i :=
    numInv.registers i h₁ h₂ h₃ h₄
  have numRaw : RawWord num.mem num.top (encode k.size k) (num.ptr 1) := by
    rw [numPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact initRaw.stage.mono numInv.top numInv.protectedMem
  have numNull : num.ptr noneReg = 0 :=
    (numPtr _ (by decide) (by decide) (by decide) (by decide)).trans init.null
  have numTag : Rep num.mem num.top (T.bit true) (num.ptr trueTag) := by
    rw [numPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact init.tag.mono numInv.top numInv.protectedMem
  have numTree : Rep num.mem num.top (T.bits (encode N.size N)) (num.ptr numberTree) := by
    have tag : Rep num.mem num.top (T.bit true) (initial.ptr trueTag) :=
      init.tag.mono numInv.top numInv.protectedMem
    exact numInv.spine.rep tag
  have numCode : Rep num.mem num.top p (num.ptr savedCode) := by
    rw [numPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact init.code.mono numInv.top numInv.protectedMem
  have numMemZero : num.mem 0 = logical.empty :=
    (numInv.protectedMem 0 (Nat.zero_le _)).trans initRaw.nullMem
  obtain ⟨t,kRun,kPc,kInv⟩ := convert_segment
    (Or.inr rfl : stageTree = numberTree ∨ stageTree = stageTree)
    (stagePc p) (inspectPc p) (program_stage p) numPc numNull le_rfl numRaw
  have kPtr (i : Fin 32) (h₁ : i ≠ stageTree) (h₂ : i ≠ source)
      (h₃ : i ≠ scratchLast) (h₄ : i ≠ nextCell) : t.ptr i = num.ptr i :=
    kInv.registers i h₁ h₂ h₃ h₄
  have stays (i : Fin 32) (h₁ : i ≠ stageTree) (h₂ : i ≠ numberTree) (h₃ : i ≠ source)
      (h₄ : i ≠ scratchLast) (h₅ : i ≠ nextCell) :
      t.ptr i = initial.ptr i := (kPtr i h₁ h₃ h₄ h₅).trans (numPtr i h₂ h₃ h₄ h₅)
  refine ⟨t,t.top,mountPath.trans (starts.trans (numRun.trans kRun)),kPc,⟨le_rfl,?_,?_,?_,?_,?_,?_,
    (kInv.protectedMem 0 (Nat.zero_le _)).trans numMemZero,
    kInv.input.trans (numInv.input.trans initRaw.input),kInv.out.trans (numInv.out.trans initRaw.out)⟩⟩
  · rw [kPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact numCode.mono kInv.top kInv.protectedMem
  · rw [kPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact numTree.mono kInv.top kInv.protectedMem
  · exact kInv.spine.rep (numTag.mono kInv.top kInv.protectedMem)
  · rw [kPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact numTag.mono kInv.top kInv.protectedMem
  · rw [stays seenHead (by decide) (by decide) (by decide) (by decide) (by decide),init.root,
      stays seenLast (by decide) (by decide) (by decide) (by decide) (by decide),init.last]
    exact .nil
  · exact (kPtr _ (by decide) (by decide) (by decide) (by decide)).trans numNull

end BitXCursor.Heap
