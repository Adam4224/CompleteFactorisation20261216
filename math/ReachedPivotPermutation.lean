module

public import LiteralFloorReturnUniform
public import ReachedProductMeanDraft
import all LiteralFloorReturnUniform

@[expose] public section

/-! Astra 6.2. Choose the public pivot permutation before sampling any
work at the reached log. The same permutation works simultaneously for
every work book, so it can be used under a uniform pivot average. -/
namespace ReachedPivotPermutation
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open NativeMixedLedger NativeObservedArchive
open MainPrivateEpochProbability MainPrivatePostQuota
open PhysicalPublicContinuation PhysicalNativeGate MainPrivateStoppedDriver
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PrivateWordProduct (Records)
open SparseSolverField PrivateVirtualUniform
open scoped Classical
set_option maxHeartbeats 6600000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 8192

open private same_at_reached from LiteralFloorReturnUniform

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
variable [Fintype (RawFibre (canonical I) (canonical ∘ ends))]
variable [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]

noncomputable def floorPivot (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))
    (t : LiteralLatePivotPhase.Work A rows) :=
  LateAuxiliaryFloorPool.execute (j:=k) (N:=u*v) (LateUniformOpenedProbes.auxiliaryDraws A.aux)
    A.auxSeed.base.form (LateOpenedAuxiliaryRows.bad A.aux A.auxSeed) (LiteralLatePivotPhase.snapshot rows) t

theorem alignment (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))
    (width : 16≤LateAuxiliarySchedule.fieldHeight k (u*v)) :
    ∃ E : Equiv.Perm (LateOpenedEpoch.Work A L), ∀t, floorPivot A L.retained t=LateOpenedEpoch.pivot A L (E t) := by
  let xs := LateUniformOpenedProbes.auxiliaryDraws A.aux
  have support (x : OriginalAuxiliaryPool.FieldDraw) (hx : x∈xs) :
      LateAuxiliaryOrderedPivot.supported x k (u*v) m := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    rw [←hi]
    rw [show xs.get i=LateUniformOpenedProbes.trip (A.aux (LateOpenedAuxiliaryRows.index A.aux i)).val from
      LateOpenedAuxiliaryRows.draw_at A.aux i]
    exact LateOpenedAuxiliaryQuota.supported_at A.aux (LateOpenedAuxiliaryRows.index A.aux i)
  obtain ⟨E,eq⟩ := LateAuxiliaryFloorPool.actual (j:=k) (N:=u*v) xs A.auxSeed.base.form
    (LateOpenedAuxiliaryRows.bad A.aux A.auxSeed) (LiteralLatePivotPhase.snapshot L.retained) width support
  exact ⟨E,eq⟩

theorem uniform_work
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (seen : L=observed A.source b A.limits I ends)
    (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v))
    (got : L.result=.rows)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (publicSuffix : List Bool) (privateSuffix : List PairCode) :
    ∃ E : Equiv.Perm (LateOpenedEpoch.Work A L),
    (∀t, floorPivot A L.retained t=LateOpenedEpoch.pivot A L (E t)) ∧ ∀
    (work : (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))→LiteralLatePivotPhase.Work A rows)
    (ws : _)
      (_ret : LateOpenedEpoch.pivot A L (E (work L.retained))=.row ws)
      (_h : LateCertifiedMatrix.Valid k A.F L (A.pack ws)),
      (1:ℝ)/2 * PhysicalPublicAction.mass (LateCertifiedMatrix.action k A.F A.guards A.book A.usable L (A.pack ws)) ReplySuccess
      ≤ prob (fun tr : LiteralSparseFair.Raw (LiteralFirstReturnUniform.prefixLen A L (A.pack ws))×
        RawFibre (canonical I) (canonical ∘ ends) =>
        (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
          (privatePacket I ends tr.2 privateSuffix)
          (fun rows=>(LiteralFloorFirstReturn.phase A rows (work rows) (tr.1.val++publicSuffix)).1)).isSome) := by
  obtain ⟨E,piv⟩ := alignment A L arg
  have law (t : LateOpenedEpoch.Work A L) (bits : List Bool) :
      LiteralFloorFirstReturn.phase A L.retained t bits=LiteralLateFirstReturn.phase A L.retained (E t) bits := by
    change LiteralLateFirstReturn.afterPivot _ _ _ _ bits (floorPivot A L.retained t)=_
    rw [piv t]
    rfl
  refine ⟨E,piv,?_⟩
  intro work ws ret h
  let sem := Function.update (β:=LiteralLatePivotPhase.Work A) work L.retained (E (work L.retained))
  have eq : sem L.retained=E (work L.retained) := Function.update_self _ _ _
  have forwarded : LateOpenedEpoch.pivot A L (sem L.retained)=.row ws := eq.symm ▸ ret
  have before := LiteralFirstReturnUniform.original A b I ends L seen sem got forwarded h odd cop publicSuffix privateSuffix
  apply le_trans before
  apply prob_mono
  intro tr win
  let packet := privatePacket I ends tr.2 privateSuffix
  let D := physical A.source b A.limits I
  let left := fun rows=>(LiteralLateFirstReturn.phase A rows (sem rows) (tr.1.val++publicSuffix)).1
  let right := fun rows=>(LiteralFloorFirstReturn.phase A rows (work rows) (tr.1.val++publicSuffix)).1
  have tie : left L.retained=right L.retained := by
    dsimp only [left,right]
    rw [eq]
    exact congrArg Prod.fst (law (work L.retained) (tr.1.val++publicSuffix)).symm
  have decoded obs kept scalars
      (came : (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D packet).1=.returned obs kept .rows scalars) :
      readSlots kept=some L.retained := by
    have trace := LiteralReachedArchive.actual_log A.source b A.limits I ends tr.2 privateSuffix
    dsimp only at trace
    rw [show (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
      (physical A.source b A.limits I) (privatePacket I ends tr.2 privateSuffix)).1=_ from came] at trace
    rw [seen]
    exact trace.1
  have ordered := same_at_reached PrivateCompletedTape.read D packet left right L.retained decoded tie
  change (LiteralArchiveLazy.drive PrivateCompletedTape.read D packet left).isSome at win
  change (LiteralArchiveLazy.drive PrivateCompletedTape.read D packet right).isSome
  rw [←ordered]
  exact win


end ReachedPivotPermutation
set_option linter.hashCommand false in
#print axioms ReachedPivotPermutation.uniform_work
