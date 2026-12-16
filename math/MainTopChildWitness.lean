module

public import RecursiveStoppedWitness
public import MainRoutedGate

@[expose] public section

/-! Astra 6.2. An actual unsuccessful source call which found a verified
clean candidate reached an unsuccessful good child from the checked
factorization of the candidate's own algebraic norm. -/
noncomputable section
namespace MainTopChildWitness
open Finset FifthIncoming FifthWindowCase MainRoutedSchedule FifthIncomingAllPrimes MainTopRecursiveSearch
open FifthPrintedStoppedSource FifthOwnRawSearch FifthIncomingPublic FifthSourceIncidence MainActualRecursiveMass
open FifthPrintedGateWiring (Report accepts algebraicArgument)
open scoped Classical

def completeChildren (cutoff : ℕ) (factors : SmallPart.Factors) (succeeded : ℕ→Bool) : Bool :=
  factors.all (fun z=>decide (z.1≤cutoff) || succeeded z.1)

theorem failedEntry (cutoff : ℕ) (factors : SmallPart.Factors) (succeeded : ℕ→Bool)
    (failed : completeChildren cutoff factors succeeded=false) :
    ∃z∈factors,cutoff<z.1 ∧ succeeded z.1=false := by
  by_contra! h
  have ok : completeChildren cutoff factors succeeded=true := by
    apply List.all_eq_true.mpr
    intro z hz
    by_cases lo : z.1≤cutoff
    · simp [lo]
    · have win := h z hz (lt_of_not_ge lo)
      cases hs : succeeded z.1 <;> simp_all
  rw [ok] at failed
  contradiction

theorem entryDivides {z : ℕ×ℕ} {L : SmallPart.Factors} (hz : z∈L) (e : 0<z.2) : z.1∣SmallPart.value L := by
  induction L with
  | nil => simp at hz
  | cons a L ih =>
    rcases List.mem_cons.mp hz with same | rest
    · subst a
      exact dvd_mul_of_dvd_left (dvd_pow_self z.1 e.ne') _
    · exact dvd_mul_of_dvd_right (ih rest) _

theorem goodChild {H GR GA : Type*} {N n p Q r : ℕ} (j : Fin 5) (top : childCeiling N j=childY N)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (tape : List (Option ℤ)) (bad : Mask)
    (rational : H→Point→GR→Report) (algebraic : H→Point→GR→GA→Report)
    (child : H→Point→GR→GA→ℕ→Bool) (step : H→Block (MainRoutedRaw.domain N j p Q r) (GR×GA)→H)
    (blocks : List (Block (MainRoutedRaw.domain N j p Q r) (GR×GA))) (a c : ℕ) (h : H) :
    let D := MainRoutedRaw.domain N j p Q r
    let K := cleaned bad N n p Q r f tape
    let finish := fun k v t s=>completeChildren (2^baseBits N) (algebraic k v t s).factors (child k v t s)
    let call := MainRoutedGate.sourceCall j N n p Q r (f Q r) tape rational algebraic finish
    aborts (observe N D ∅ call) step blocks a c h=true →
    aborts (observe N D K call) step blocks a c h=false →
    ∃k u v,RecursiveStoppedWitness.Reached (observe N D K call) step blocks a c h k u ∧
      v∈K ∧ ranks D u.1=some v ∧ (call k u).verified=true ∧
      ∃q : Incoming N, q.val∣FieldIncidences.norm (sampledForm Q r (f Q r) tape) v ∧
        ¬bad q.val Q r (pointSlope q.val v) tape ∧ child k v u.2.1 u.2.2 q.val=false := by
  intro D K finish call real obs
  obtain ⟨k,u,reach,ver,hit,miss⟩ := RecursiveStoppedWitness.actualHit N call step blocks a c h real obs
  obtain ⟨v,hv,rank⟩ := hit
  have done := MainRoutedGate.verifiedCompletion (f Q r) tape rational algebraic finish k u v rank ver
  have rep := (MainRoutedGate.verifiedReports (f Q r) tape rational algebraic finish k u v rank ver).2.2
  have missing : completeChildren (2^baseBits N) (algebraic k v u.2.1 u.2.2).factors
      (child k v u.2.1 u.2.2)=false := done.symm.trans miss
  obtain ⟨pe,hm,above,fail⟩ := failedEntry _ _ _ missing
  obtain ⟨pr,upper,ep⟩ := rep.2.1 pe hm
  let q : Incoming N := ⟨pe.1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,upper.trans_eq top⟩,pr⟩⟩
  have divides : q.val∣FieldIncidences.norm (sampledForm Q r (f Q r) tape) v :=
    by
      change pe.1∣algebraicArgument n Q r (f Q r) tape v
      rw [←rep.2.2]
      exact entryDivides hm ep
  obtain ⟨smooth,kept⟩ := mem_sdiff.mp hv
  have good : ¬bad q.val Q r (pointSlope q.val v) tape := by
    intro e
    apply kept
    simp only [lostPoints,mem_filter]
    exact ⟨smooth,q,divides,e⟩
  exact ⟨k,u,v,reach,hv,rank,ver,q,divides,good,fail⟩

end MainTopChildWitness
#print axioms MainTopChildWitness.goodChild
