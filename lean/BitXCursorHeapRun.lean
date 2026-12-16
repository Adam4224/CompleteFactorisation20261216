module

public import BitXCursorHeapBoot
public import BitXCursorProgram
public import BitXHeapOutput

@[expose] public section

/-! Relate the fixed heap program to the numerical prefix test. Each
deterministic segment remains a sequence of paid instructions. Only the
explicit draw label advances the fair source. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree BitXCode
open BitEpochCostCutoff (Instruction)

inductive Entered (p : T) (N k : ℕ) : Word → State 32 (labels p) → Prop where
  | boot : Entered p N k [] (BitXHeap.start (program p) N k)
  | drew {s : State 32 (labels p)} {base : ℕ} {bs : Word}
      (pc : s.pc = appendPc p 0) (h : Ready p N k base bs s) :
      Entered p N k (bs++[s.bits bitReg]) s

theorem Entered.toInspection {p : T} {N k : ℕ} {bs : Word} {s : State 32 (labels p)}
    (entered : Entered p N k bs s) :
    ∃ t base, Segment (program p) s t ∧ t.pc = inspectPc p ∧ Ready p N k base bs t := by
  cases entered with
  | boot => exact boot_segment p N k
  | drew pc h =>
    obtain ⟨t,run,entry,ready⟩ := pending_segment pc h
    exact ⟨t,_,run,entry,ready⟩

theorem segment_counted {l : ℕ} {P : Program 32 l} {s t : State 32 l}
    (segment : Segment P s t) : ∃ n, WorkPrefix (BitXHeap.step P) s n t := by
  induction segment with
  | refl s => exact ⟨0,.empty s⟩
  | cons eq _ ih =>
    obtain ⟨n,run⟩ := ih
    exact ⟨n+1,.work eq run⟩

def CodedInspector (p : T) (inspect : ℕ → ℕ → Word → Option (Option ℕ)) : Prop :=
  ∀ N k bs, Eval p (inputCode N k bs) (outputCode (inspect N k bs))

theorem program_inspects {p : T} {inspect : ℕ → ℕ → Word → Option (Option ℕ)}
    (code : CodedInspector p inspect) (safe : ∀ N k bs d, inspect N k bs = some (some d) → Safe N d)
    (N k : ℕ) :
    Inspects (BitXHeap.step (program p)) (Entered p N k) (inspect N k) := by
  intro bs s entry
  obtain ⟨initial,base,mount,atEntry,initialReady⟩ := entry.toInspection
  obtain ⟨args,setup,atCore,stack,programRep,argRep,argsReady⟩ := prepare_segment atEntry initialReady
  obtain ⟨done,compute,atDone,_,value,heap,keep,_,out,input⟩ :=
    BitXHeap.Tree.eval (program_core p) (code N k bs) atCore stack programRep argRep argsReady.nullMem
  have doneReady : Ready p N k base bs done := argsReady.grow heap (fun i h => keep i (Or.inr (by
    rcases h with h|rfl
    · exact h.1
    · decide))) input out
  have run := mount.trans (setup.trans compute)
  have inspectResult : (program p).code (inspectDonePc p) =
      .equal 4 noneReg (outerPc p 37) (drawPc p) := (program_outer p 36).trans rfl
  have discriminate := step_equal (s := done) atDone inspectResult
  cases tested : inspect N k bs with
  | none =>
    rw [tested] at value
    have noReply : done.ptr 4 = 0 := value.zero
    let draw := {done with pc := drawPc p}
    have go : Segment (program p) done draw := Segment.one (by
      simpa only [noReply,doneReady.null,ite_true] using discriminate)
    let l := {draw with pc := appendPc p 0, bits := Function.update draw.bits bitReg false}
    let r := {draw with pc := appendPc p 0, bits := Function.update draw.bits bitReg true}
    have fair : BitXHeap.step (program p) draw = .fair 0 l r := by
      rw [BitXHeap.step,show draw.pc = outerPc p 56 from rfl,program_outer]
      rfl
    have lReady : Ready p N k base bs l := doneReady.grow ⟨le_rfl,fun _ _ => rfl⟩
      (fun _ _ => rfl) rfl rfl
    have rReady : Ready p N k base bs r := doneReady.grow ⟨le_rfl,fun _ _ => rfl⟩
      (fun _ _ => rfl) rfl rfl
    obtain ⟨n,work⟩ := segment_counted (run.trans go)
    refine ⟨n,draw,work,l,r,fair,?_,?_⟩
    · have next := Entered.drew (p := p) (N := N) (k := k) rfl lReady
      simpa only [l,Function.update_self] using next
    · have next := Entered.drew (p := p) (N := N) (k := k) rfl rReady
      simpa only [r,Function.update_self] using next
  | some answer =>
    rw [tested] at value
    have different : done.ptr 4 ≠ 0 := by
      cases answer <;> exact Nat.ne_of_gt value.pos
    let result := {done with pc := outerPc p 37}
    have branch : Segment (program p) done result := Segment.one (by
      simpa only [doneReady.null,different,ite_false] using discriminate)
    have proper (d : ℕ) (eq : answer = some d) : Safe N d := safe N k bs d (tested.trans (congrArg some eq))
    obtain ⟨exit,deliver,halts⟩ := parse (s := result) rfl doneReady.null doneReady.input doneReady.out value proper
    obtain ⟨n,paid⟩ := segment_counted (run.trans (branch.trans deliver))
    exact ⟨n,exit,paid,halts⟩

theorem inspectNat_safe (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (bs : Word) (d : ℕ) (h : inspectNat k N rh grh bs = some (some d)) : Safe N d := by
  unfold inspectNat at h
  cases found : BitXUncut.inspect k N rh grh bs with
  | none => simp [found] at h
  | some hit =>
    obtain ⟨a,tail⟩ := hit
    cases a with
    | none => simp [found] at h
    | some factor =>
      have e : factor.val = d := by simpa only [found,Option.map_some,Option.some.injEq] using h
      exact e ▸ factor.property

theorem numerical_program (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {p : T}
    (coded : CodedInspector p (fun N k => inspectNat k N rh grh)) :
    ∃ (r l : ℕ) (P : Program r l) (entered : ℕ → ℕ → Word → State r l → Prop),
      (∀ N k, entered N k [] (BitXHeap.start P N k)) ∧
      ∀ N k, Inspects (BitXHeap.step P) (entered N k) (inspectNat k N rh grh) := by
  exact ⟨32,labels p,program p,Entered p,fun _ _ => .boot,
    fun N k => program_inspects coded (fun N k => inspectNat_safe k N rh grh) N k⟩

end BitXCursor.Heap

set_option linter.hashCommand false in
#print axioms BitXCursor.Heap.numerical_program
