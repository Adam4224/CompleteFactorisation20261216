module

public import LateOpenedAuxiliaryRows

@[expose] public section

/-! Astra 6.2. Conditional on the fixed opened physical tuple, the actual
retained requests use fresh pivot ranks with the stated exhaustion debit. -/
noncomputable section
namespace LateOpenedAuxiliaryQuota
open Filter Finset Real IntegerInputScales NativeInitializedField NativeMixedLedger
open LateAuxiliarySchedule FifthIncoming FifthIncomingPublic
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (AuxDraw)
open LateUniformOpenedProbes (auxiliaryDraws trip)
open LateOpenedAuxiliaryRows (bad index draw_at)
open LateAuxiliaryRoutedPivot (Book run)
open LateAuxiliaryOrderedPivot (supported)
open LateAuxiliaryPoolSupply (succeeds targets)
open OriginalPhysicalSetupPool (auxRun physical)
open KalaiAdaptiveTranscript
open PrivateWordProduct (Records)
open MainPrivateGenusLimit (Rough)
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000

theorem supported_at {j N m s : ℕ} {jp : 0<N.size} {env : 0<envSize (fieldHeight j N)}
    (v : Fin s→AuxDraw j N m jp env) (i : Fin s) : supported (trip (v i).val) j N m := by
  obtain ⟨z,inside⟩:=v i
  obtain ⟨pair,coeff⟩:=mem_sigma.mp inside
  obtain ⟨r0,r1⟩:=mem_product.mp pair
  have wide := LateOpenedFieldColumns.auxSupport jp z.2 coeff
  have len := (LateInternalNormArguments.vectorSupport (Nat.pow_pos (by decide)) jp (m+2) z.2 coeff).1
  exact ⟨r0,r1,wide,len⟩

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Rough N → ∀(m s raw : ℕ),m+2=fieldDegree j N →
    ∀(T : Seed N m (fieldHeight j N)) (jp : 0<N.size) (env : 0<envSize (fieldHeight j N))
      (v : Fin s→AuxDraw j N m jp env) (Fs : List (FieldIncidences.Form (m+2))),
    auxRun (physical (N:=N) T.base.form) (auxiliaryDraws v)=.row Fs →
    (∀p∈targets j N,∃i : Fin s,succeeds (j:=j) T.base.form jp p (trip (v i).val)) →
    ∀{Obs Res : Type*} (L : Log Obs Records Res raw),LateAuxiliaryPivotQueue.covered N L →
    PrivateVirtualUniform.prob (fun t : Book (j:=j) (N:=N) (auxiliaryDraws v).get L=>
      (LateAuxiliaryRoutedPool.execute (j:=j) (N:=N) T.base.form (auxiliaryDraws v) (bad v T) L t).failedFlag=true)≤exp (-H N) := by
  filter_upwards [LateAuxiliaryRoutedPivot.run_price rh grh lpp late,FifthOwnSource.prices] with N cap ranges
  intro nz rough m s raw deg T jp env v Fs setup cover Obs Res L recovered
  let xs := auxiliaryDraws v
  have rough' (q : ℕ) (prime : q.Prime) (large : q≤LateAuxiliaryPoolBudget.upper N) : ¬q∣N :=
    rough q prime (large.trans ranges.2.1)
  have each (i : Fin xs.length) (_ : i∈List.finRange xs.length) : supported (xs.get i) j N m := by
    rw [draw_at v i]
    exact supported_at v (index v i)
  have witness (p : ℕ) (prime : p.Prime) (lo : baseCut j N<p) (hi : p≤LateAuxiliaryPoolBudget.upper N) :
      ∃i∈List.finRange xs.length,succeeds (j:=j) T.base.form jp p (xs.get i) := by
    obtain ⟨i,h⟩:=cover p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,prime⟩)
    let key : Fin xs.length := Fin.cast (List.length_ofFn).symm i
    refine ⟨key,List.mem_finRange key,?_⟩
    rw [draw_at v key]
    have same : index v key=i := Fin.ext rfl
    rw [same]
    exact h
  have h := cap m deg rough' T.binary T.monic T.irreducible T.degree T.base jp xs.get (bad v T)
    (List.finRange xs.length) each witness L recovered
  simp only [LateAuxiliaryRoutedPool.execute,setup]
  apply PrivateVirtualUniform.prob_transfer_le
  exact h

theorem reported (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Rough N → ∀(m s raw r : ℕ),m+2=fieldDegree j N →
    ∀(T : Seed N m (fieldHeight j N)) (jp : 0<N.size) (env : 0<envSize (fieldHeight j N))
      (v : Fin s→AuxDraw j N m jp env) (Fs : List (FieldIncidences.Form (m+2))),
    auxRun (physical (N:=N) T.base.form) (auxiliaryDraws v)=.row Fs →
    (∀p∈targets j N,∃i : Fin s,succeeds (j:=j) T.base.form jp p (trip (v i).val)) →
    ∀{Obs Res : Type*} (L : Log Obs Records Res raw),
    (∀row∈L.retained,∀w∈row.2,∀a∈w.2,
      RetainedRationalProvenance.Verified (FifthOwnRationalPopulation.rationalCutoff N) r a) →
    PrivateVirtualUniform.prob (fun t : Book (j:=j) (N:=N) (auxiliaryDraws v).get L=>
      (LateAuxiliaryRoutedPool.execute (j:=j) (N:=N) T.base.form (auxiliaryDraws v) (bad v T) L t).failedFlag=true)≤exp (-H N) := by
  filter_upwards [fixed rh grh lpp late] with N bound
  intro nz rough m s raw r deg T jp env v Fs setup cover Obs Res L reports
  exact bound rough m s raw deg T jp env v Fs setup cover L (LateAuxiliaryPivotQueue.fromReports N r L reports)

end LateOpenedAuxiliaryQuota
set_option linter.hashCommand false in
#print axioms LateOpenedAuxiliaryQuota.fixed
set_option linter.hashCommand false in
#print axioms LateOpenedAuxiliaryQuota.reported
