module

public import BitYBatchSeek

@[expose] public section

/-! Copy the borrow chain into fresh cells. The evaluator's code and
the accumulated fair word therefore survive every counter decrement. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCursor.Heap

structure CopyKept {p : BitXCode.T} (s t : State 32 (labels p)) : Prop where
  grows : Grows s t
  ptr : ∀ i, i ≠ counterRoot → i ≠ newSuffix → i ≠ copyDigit → i ≠ newDigit → t.ptr i = s.ptr i
  input : t.input = s.input
  out : t.out = s.out

theorem CopyKept.trans {p : BitXCode.T} {s t u : State 32 (labels p)}
    (h : CopyKept s t) (k : CopyKept t u) : CopyKept s u :=
  ⟨h.grows.trans k.grows,fun i a b c d => (k.ptr i a b c d).trans (h.ptr i a b c d),
    k.input.trans h.input,k.out.trans h.out⟩

private theorem copy_loop {p : BitXCode.T} {s : State 32 (labels p)} {n : ℕ} {xs : Word}
    (entry : s.pc = extraPc p 25) (walk : ZeroRun s.mem s.top n (s.ptr copyDigit) (s.ptr counterDigit))
    (oneBound : s.ptr counterDigit ≤ s.top)
    (one : (s.mem (s.ptr counterDigit)).bit = true)
    (suffix : RawWord s.mem s.top xs (s.ptr newSuffix)) :
    ∃ t, BoundedSteps (program p) (7*n+2) s t ∧ t.pc = oldPc p 56 ∧ CopyKept s t ∧
      RawWord t.mem t.top (List.replicate n true ++ xs) (t.ptr counterRoot) := by
  induction n generalizing s xs with
  | zero =>
    let a := {s with pc := extraPc p 34}
    let t := advance a (.move counterRoot newSuffix) (oldPc p 56)
    have sa : BoundedSteps (program p) 1 s a :=
      BoundedSteps.equal_yes entry ((program_extra p 25).trans rfl) walk.eq_at_zero
    have at' : BoundedSteps (program p) 1 a t := BoundedSteps.act rfl ((program_extra p 34).trans rfl)
    have ptr (i : Fin 32) (hi : i ≠ counterRoot) : t.ptr i = s.ptr i := by
      simp [t,a,advance,applyAct,Function.update_of_ne hi]
    have dest : t.ptr counterRoot = s.ptr newSuffix := by simp [t,a,advance,applyAct]
    refine ⟨t,sa.trans at',rfl,⟨⟨le_rfl,fun _ _ => rfl⟩,fun i hi _ _ _ => ptr i hi,rfl,rfl⟩,?_⟩
    rw [dest]
    exact suffix
  | succ n ih =>
    obtain ⟨room,zero,tail⟩ : s.ptr copyDigit ≤ s.top ∧ (s.mem (s.ptr copyDigit)).bit = false ∧
        ZeroRun s.mem s.top n ((s.mem (s.ptr copyDigit)).link false) (s.ptr counterDigit) := by
      cases walk with | next h z t => exact ⟨h,z,t⟩
    have different : s.ptr copyDigit ≠ s.ptr counterDigit := by
      intro eq
      simp [eq,one] at zero
    let a := {s with pc := extraPc p 26}
    let b := advance a (.fresh newDigit) (extraPc p 27)
    let c := advance b (.set bitReg true) (extraPc p 28)
    let d := advance c (.poke newDigit bitReg) (extraPc p 29)
    let e := advance d (.link newDigit newSuffix false) (extraPc p 30)
    let f := advance e (.move newSuffix newDigit) (extraPc p 31)
    let mid := advance f (.follow copyDigit copyDigit false) (extraPc p 25)
    have sa : BoundedSteps (program p) 1 s a := BoundedSteps.equal_no entry ((program_extra p 25).trans rfl) different
    have ab : BoundedSteps (program p) 1 a b := BoundedSteps.act rfl ((program_extra p 26).trans rfl)
    have bc : BoundedSteps (program p) 1 b c := BoundedSteps.act rfl ((program_extra p 27).trans rfl)
    have cd : BoundedSteps (program p) 1 c d := BoundedSteps.act rfl ((program_extra p 28).trans rfl)
    have de : BoundedSteps (program p) 1 d e := BoundedSteps.act rfl ((program_extra p 29).trans rfl)
    have ef : BoundedSteps (program p) 1 e f := BoundedSteps.act rfl ((program_extra p 30).trans rfl)
    have fm : BoundedSteps (program p) 1 f mid := BoundedSteps.act rfl ((program_extra p 31).trans rfl)
    let added : Node ℕ := ⟨true,Function.update logical.empty.link false (s.ptr newSuffix)⟩
    have mem : mid.mem = Function.update s.mem (s.top+1) added := by
      simp [mid,f,e,d,c,b,a,advance,applyAct,Ops.store,logical,newSuffix,newDigit,added]
    have grow : Grows s mid := ⟨Nat.le_succ _,fun i hi =>
      by rw [mem,Function.update_of_ne (show i ≠ s.top+1 by omega)]⟩
    have keep (i : Fin 32) (hi : i ≠ newSuffix) (hj : i ≠ copyDigit) (hk : i ≠ newDigit) :
        mid.ptr i = s.ptr i := by
      simp [mid,f,e,d,c,b,a,advance,applyAct,Function.update_of_ne hi,
        Function.update_of_ne hj,Function.update_of_ne hk]
    have next : mid.ptr copyDigit = (s.mem (s.ptr copyDigit)).link false := by
      have ptr : f.ptr copyDigit = s.ptr copyDigit := by
        simp [f,e,d,c,b,a,advance,applyAct,newDigit,newSuffix,copyDigit]
      change (f.mem (f.ptr copyDigit)).link false = _
      rw [ptr]
      exact congrArg (fun x => x.link false) (grow.mem _ room)
    have new : mid.ptr newSuffix = s.top+1 := by
      simp [mid,f,e,d,c,b,a,advance,applyAct,logical,newDigit,newSuffix,copyDigit]
    have midSuffix : RawWord mid.mem mid.top (true :: xs) (mid.ptr newSuffix) := by
      rw [new]
      refine .cons (Nat.succ_pos _) le_rfl ?_ ?_
      · simp [mem,added]
      · have hp : (mid.mem (s.top+1)).link false = s.ptr newSuffix := by simp [mem,added]
        rw [hp]
        exact suffix.mono grow.le grow.mem
    have destination : mid.ptr counterDigit = s.ptr counterDigit := keep _ (by decide) (by decide) (by decide)
    have midWalk : ZeroRun mid.mem mid.top n (mid.ptr copyDigit) (mid.ptr counterDigit) := by
      rw [next,destination]
      exact tail.mono grow.le grow.mem
    have midOne : (mid.mem (mid.ptr counterDigit)).bit = true := by
      rw [destination,grow.mem _ oneBound,one]
    have midBound : mid.ptr counterDigit ≤ mid.top := destination.symm ▸ (oneBound.trans grow.le)
    obtain ⟨t,finish,pc,kept,result⟩ := ih rfl midWalk midBound midOne midSuffix
    have run := sa.trans (ab.trans (bc.trans (cd.trans (de.trans (ef.trans fm)))))
    refine ⟨t,(run.trans finish).weaken (by omega),pc,
      CopyKept.trans ⟨grow,fun i _ => keep i,rfl,rfl⟩ kept,?_⟩
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using result

theorem copy_steps {p : BitXCode.T} {s : State 32 (labels p)} {n : ℕ} {xs : Word}
    (entry : s.pc = extraPc p 22) (walk : ZeroRun s.mem s.top n (s.ptr counterRoot) (s.ptr counterDigit))
    (oneBound : s.ptr counterDigit ≤ s.top)
    (one : (s.mem (s.ptr counterDigit)).bit = true)
    (suffix : RawWord s.mem s.top xs (s.ptr nextDigit)) :
    ∃ t, BoundedSteps (program p) (7*n+5) s t ∧ t.pc = oldPc p 56 ∧ CopyKept s t ∧
      RawWord t.mem t.top (List.replicate n true ++ false :: xs) (t.ptr counterRoot) := by
  let a := advance s (.fresh newSuffix) (extraPc p 23)
  let b := advance a (.link newSuffix nextDigit false) (extraPc p 24)
  let mid := advance b (.move copyDigit counterRoot) (extraPc p 25)
  have sa : BoundedSteps (program p) 1 s a := BoundedSteps.act entry ((program_extra p 22).trans rfl)
  have ab : BoundedSteps (program p) 1 a b := BoundedSteps.act rfl ((program_extra p 23).trans rfl)
  have bm : BoundedSteps (program p) 1 b mid := BoundedSteps.act rfl ((program_extra p 24).trans rfl)
  let added : Node ℕ := ⟨false,Function.update logical.empty.link false (s.ptr nextDigit)⟩
  have mem : mid.mem = Function.update s.mem (s.top+1) added := by
    simp [mid,b,a,advance,applyAct,Ops.store,Ops.empty,logical,newSuffix,nextDigit,added]
  have grow : Grows s mid := ⟨Nat.le_succ _,fun i hi =>
    by rw [mem,Function.update_of_ne (show i ≠ s.top+1 by omega)]⟩
  have keep (i : Fin 32) (hi : i ≠ newSuffix) (hj : i ≠ copyDigit) : mid.ptr i = s.ptr i := by
    simp [mid,b,a,advance,applyAct,Function.update_of_ne hi,Function.update_of_ne hj]
  have position : mid.ptr copyDigit = s.ptr counterRoot := by
    simp [mid,b,a,advance,applyAct,newSuffix,copyDigit,counterRoot]
  have new : mid.ptr newSuffix = s.top+1 := by
    simp [mid,b,a,advance,applyAct,logical,newSuffix,copyDigit]
  have midSuffix : RawWord mid.mem mid.top (false :: xs) (mid.ptr newSuffix) := by
    rw [new]
    refine .cons (Nat.succ_pos _) le_rfl ?_ ?_
    · simp [mem,added]
    · have hp : (mid.mem (s.top+1)).link false = s.ptr nextDigit := by simp [mem,added]
      rw [hp]
      exact suffix.mono grow.le grow.mem
  have destination := keep counterDigit (by decide) (by decide)
  have midWalk : ZeroRun mid.mem mid.top n (mid.ptr copyDigit) (mid.ptr counterDigit) := by
    rw [position,destination]
    exact walk.mono grow.le grow.mem
  have midOne : (mid.mem (mid.ptr counterDigit)).bit = true := by
    rw [destination,grow.mem _ oneBound,one]
  have midBound : mid.ptr counterDigit ≤ mid.top := destination.symm ▸ (oneBound.trans grow.le)
  obtain ⟨t,finish,pc,kept,result⟩ := copy_loop rfl midWalk midBound midOne midSuffix
  exact ⟨t,((sa.trans (ab.trans bm)).trans finish).weaken (by omega),pc,
    CopyKept.trans ⟨grow,fun i _ hi hj _ => keep i hi hj,rfl,rfl⟩ kept,result⟩

end BitYBatch
