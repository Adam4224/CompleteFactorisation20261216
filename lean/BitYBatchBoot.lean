module

public import BitYBatchConvert
public import BitYBatchDecode
public import BitYBatchReady

@[expose] public section

/-! The initialization segment runs from the actual binary-input state.
It mounts the fixed inspector code and converts each input word once. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCode
open BitXCursor.Heap

structure RawBoot (p : T) (N k B : ℕ) (s : State 32 (labels p)) : Prop where
  number : RawWord s.mem s.top (encode N.size N) (s.ptr 0)
  stage : RawWord s.mem s.top (packedWord k B) (s.ptr 1)
  nullMem : s.mem 0 = logical.empty
  input : s.input = encode N.size N
  out : s.out = Output.blank N.size

theorem raw_boot (p : T) (N k B : ℕ) : RawBoot p N k B (BitXHeap.start (program p) N (pack k B)) := by
  let m : BitXHeap.Heap := logical.save (fun _ => logical.empty) logical.null logical.empty
  let x := encode N.size N
  let y := encode (pack k B).size (pack k B)
  obtain ⟨n,t,a,e₁⟩ : ∃ n t a, install logical m 0 x = (n,t,a) := ⟨_,_,_,rfl⟩
  obtain ⟨j,u,b,e₂⟩ : ∃ j u b, install logical a t y = (j,u,b) := ⟨_,_,_,rfl⟩
  have hx := install_raw m 0 x
  have hy := install_raw a t y
  rw [e₁] at hx
  rw [e₂] at hy
  have initial : BitXHeap.start (program p) N (pack k B) =
      ⟨liftPc p (mountPc p 0),fun _ => false,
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
  · simpa [y,pack_word] using hy.1

theorem RawBoot.grow {p : T} {N k B : ℕ} {s t : State 32 (labels p)}
    (h : RawBoot p N k B s) (g : Grows s t) (kept : BootKept s t) : RawBoot p N k B t := by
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
    (label : s.pc = oldPc p 0) (rep : Rep s.mem s.top p (s.ptr codeHandle)) :
    ∃ t, BoundedSteps (program p) 5 s t ∧ t.pc = liftPc p (numberPc p 0) ∧ Grows s t ∧ BootKept s t ∧ Begun p t := by
  let a := advance s (.move savedCode codeHandle) (oldPc p 1)
  let b := advance a (.fresh trueTag) (oldPc p 66)
  let c := advance b (.clear seenHead) (oldPc p 67)
  let d := advance c (.clear seenLast) (oldPc p 68)
  let t := advance d (.clear noneReg) (oldPc p 2)
  have sa : BoundedSteps (program p) 1 s a :=
    BoundedSteps.act label ((unaltered_outer p 0 (by decide) (by decide) (by decide)).trans rfl)
  have ab : BoundedSteps (program p) 1 a b :=
    BoundedSteps.act rfl ((unaltered_outer p 1 (by decide) (by decide) (by decide)).trans rfl)
  have bc : BoundedSteps (program p) 1 b c :=
    BoundedSteps.act rfl ((unaltered_outer p 66 (by decide) (by decide) (by decide)).trans rfl)
  have cd : BoundedSteps (program p) 1 c d :=
    BoundedSteps.act rfl ((unaltered_outer p 67 (by decide) (by decide) (by decide)).trans rfl)
  have dt : BoundedSteps (program p) 1 d t :=
    BoundedSteps.act rfl ((unaltered_outer p 68 (by decide) (by decide) (by decide)).trans rfl)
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

theorem boot_steps (p : T) (N k B : ℕ) :
    ∃ t base, BoundedSteps (program p) ((mountOps p).length+9*N.size+11*k.size+15)
      (BitXHeap.start (program p) N (pack k B)) t ∧ t.pc = extraPc p 16 ∧ Ready p N k base [] t ∧
      RawWord t.mem t.top (encode B.size B ++ [true]) (t.ptr counterRoot) := by
  let boot := BitXHeap.start (program p) N (pack k B)
  let mounted := {straight (mountOps p) boot with pc := oldPc p 0}
  have mountPath : BoundedSteps (program p) (mountOps p).length boot mounted := by
    have path := straight_steps (P := program p) (s := boot) (mountOps p) (liftPc p ∘ mountPc p) rfl (program_mount p)
    change Steps (program p) (mountOps p).length boot
      {straight (mountOps p) boot with pc := liftPc p (mountPc p (mountOps p).length)} at path
    rw [mount_stop] at path
    exact BoundedSteps.ofSteps path
  have mountProof := mount_ops p boot
  have bootRaw := raw_boot p N k B
  have mountRaw : RawBoot p N k B mounted :=
    bootRaw.grow ⟨mountProof.grows.le,mountProof.grows.mem⟩
      ⟨mountProof.kept.number,mountProof.kept.stage,mountProof.kept.input,mountProof.kept.out⟩
  obtain ⟨initial,starts,initPc,initG,initKeep,init⟩ := begin_segment (s := mounted) rfl mountProof.code
  have initRaw := mountRaw.grow initG initKeep
  obtain ⟨num,numRun,numPc,numInv⟩ := convert_steps
    (Or.inl rfl : numberTree = numberTree ∨ numberTree = stageTree)
    (liftPc p ∘ numberPc p) (oldPc p 15) (program_number p) initPc init.null le_rfl initRaw.number
  have numPtr (i : Fin 32) (h₁ : i ≠ numberTree) (h₂ : i ≠ source)
      (h₃ : i ≠ scratchLast) (h₄ : i ≠ nextCell) : num.ptr i = initial.ptr i :=
    numInv.registers i h₁ h₂ h₃ h₄
  have numRaw : RawWord num.mem num.top
      (tagged (encode k.size k) ++ false :: (encode B.size B ++ [true])) (num.ptr 1) := by
    rw [numPtr _ (by decide) (by decide) (by decide) (by decide)]
    apply RawWord.mono _ numInv.top numInv.protectedMem
    simpa only [packedWord,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using initRaw.stage
  have numNull : num.ptr noneReg = 0 :=
    (numPtr _ (by decide) (by decide) (by decide) (by decide)).trans init.null
  have numTag : Rep num.mem num.top (T.bit true) (num.ptr trueTag) := by
    rw [numPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact init.tag.mono numInv.top numInv.protectedMem
  have numTree : Rep num.mem num.top (T.bits (encode N.size N)) (num.ptr numberTree) :=
    numInv.spine.rep (init.tag.mono numInv.top numInv.protectedMem)
  have numCode : Rep num.mem num.top p (num.ptr savedCode) := by
    rw [numPtr _ (by decide) (by decide) (by decide) (by decide)]
    exact init.code.mono numInv.top numInv.protectedMem
  have numMemZero : num.mem 0 = logical.empty :=
    (numInv.protectedMem 0 (Nat.zero_le _)).trans initRaw.nullMem
  obtain ⟨t,kRun,kPc,kInv⟩ := decode_steps numPc numNull le_rfl numRaw
  have kPtr (i : Fin 32) (h₁ : i ≠ stageTree) (h₂ : i ≠ source)
      (h₃ : i ≠ scratchLast) (h₄ : i ≠ nextCell) (h₅ : i ≠ counterRoot) : t.ptr i = num.ptr i :=
    kInv.registers i h₁ h₂ h₃ h₄ h₅
  have stays (i : Fin 32) (h₁ : i ≠ stageTree) (h₂ : i ≠ numberTree) (h₃ : i ≠ source)
      (h₄ : i ≠ scratchLast) (h₅ : i ≠ nextCell) (h₆ : i ≠ counterRoot) :
      t.ptr i = initial.ptr i := (kPtr i h₁ h₃ h₄ h₅ h₆).trans (numPtr i h₂ h₃ h₄ h₅)
  have path := mountPath.trans (starts.trans (numRun.trans kRun))
  refine ⟨t,t.top,path.weaken (by simp only [encode_length]; omega),kPc,⟨le_rfl,?_,?_,?_,?_,?_,?_,
    (kInv.protectedMem 0 (Nat.zero_le _)).trans numMemZero,
    kInv.input.trans (numInv.input.trans initRaw.input),kInv.out.trans (numInv.out.trans initRaw.out)⟩,
    kInv.counter.mono kInv.top (fun _ _ => rfl)⟩
  · change Rep t.mem t.top p (t.ptr savedCode)
    rw [kPtr _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact numCode.mono kInv.top kInv.protectedMem
  · change Rep t.mem t.top (T.bits (encode N.size N)) (t.ptr numberTree)
    rw [kPtr _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact numTree.mono kInv.top kInv.protectedMem
  · exact kInv.spine.rep (numTag.mono kInv.top kInv.protectedMem)
  · change Rep t.mem t.top (T.bit true) (t.ptr trueTag)
    rw [kPtr _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact numTag.mono kInv.top kInv.protectedMem
  · change Spine t.mem t.top t.top (t.ptr trueTag) [] (t.ptr seenHead) (t.ptr seenLast)
    rw [stays seenHead (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),init.root,
      stays seenLast (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),init.last]
    exact .nil
  · exact (kPtr _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans numNull

end BitYBatch
