module

public import LiteralLateFirstReturn
public import LateAuxiliaryFloorPool
public import LateOpenedAuxiliaryQuota

@[expose] public section

/-! Astra 6.2. The genuine Euclidean floor-rank auxiliary execution
feeds the same deferred first-return procedure, on one fixed public
permutation of its reached auxiliary coin book. -/
namespace LiteralFloorFirstReturn
open LiteralLateFirstReturn LiteralLatePivotPhase LiteralReachedArchive
open LiteralLateEpochComparison LiteralLateFibre NativeObservedArchive NativeMixedLedger NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate MainPrivateStoppedDriver MainInternalChildLoop
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open LateUniformOpenedProbes (auxiliaryDraws)
open scoped Classical
set_option maxHeartbeats 7100000
set_option maxRecDepth 27000
set_option synthInstance.maxSize 8192

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m)

noncomputable def phase
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))
    (work : LiteralLatePivotPhase.Work A rows) (bits : List Bool) :=
  LiteralLateFirstReturn.afterPivot A.F A.pack rows (Nat.clog 2 (8*A.pages)) bits
    (LateAuxiliaryFloorPool.execute (j:=k) (N:=u*v) (auxiliaryDraws A.aux) A.auxSeed.base.form
      (LateOpenedAuxiliaryRows.bad A.aux A.auxSeed) (LiteralLatePivotPhase.snapshot rows) work)

theorem addressed
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))
    (width : 16≤LateAuxiliarySchedule.fieldHeight k (u*v)) :
    ∃ E : Equiv.Perm (LateOpenedEpoch.Work A L), ∀t bits,
      phase A L.retained t bits=LiteralLateFirstReturn.phase A L.retained (E t) bits := by
  let xs := auxiliaryDraws A.aux
  have support (x : OriginalAuxiliaryPool.FieldDraw) (hx : x∈xs) :
      LateAuxiliaryOrderedPivot.supported x k (u*v) m := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    rw [←hi]
    rw [show xs.get i=LateUniformOpenedProbes.trip (A.aux (LateOpenedAuxiliaryRows.index A.aux i)).val from
      LateOpenedAuxiliaryRows.draw_at A.aux i]
    exact LateOpenedAuxiliaryQuota.supported_at A.aux (LateOpenedAuxiliaryRows.index A.aux i)
  obtain ⟨E,eq⟩ := LateAuxiliaryFloorPool.actual (j:=k) (N:=u*v) xs A.auxSeed.base.form
    (LateOpenedAuxiliaryRows.bad A.aux A.auxSeed) (LiteralLatePivotPhase.snapshot L.retained) width support
  refine ⟨E,fun t bits=>?_⟩
  unfold phase LiteralLateFirstReturn.phase LiteralLatePivotPhase.pivot
  rw [eq t]
  rfl

section Reached
variable (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
variable [Fintype (RawFibre (canonical I) (canonical ∘ ends))]
variable [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]

theorem half_at
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (e : L=observed A.source b A.limits I ends)
    (width : 16≤LateAuxiliarySchedule.fieldHeight k (u*v))
    (work : (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))→LiteralLatePivotPhase.Work A rows)
    (bits : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v))→List Bool)
    (got : L.result=.rows) (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (suffix : List PairCode) :
    ∃ E : Equiv.Perm (LateOpenedEpoch.Work A L), ∀ (ws) (_ret : LateOpenedEpoch.pivot A L (E (work L.retained))=.row ws)
      (h : LateCertifiedMatrix.Valid k A.F L (A.pack ws))
      (coin : (LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).Tape)
      (out : Output A.F L)
      (_yes : ((LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).run coin).output=some out)
      (bs : List Bool),
      bits L.retained = LiteralSparsePacket.write
        (LatePublicSparseTape.fairEquiv k A.F L (A.pack ws) A.guards A.book A.usable h coin)++bs →
      (1:ℝ)/2≤PrivateVirtualUniform.prob (fun r : RawFibre (canonical I) (canonical ∘ ends) =>
        (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
          (privatePacket I ends r suffix) (fun rows=>(phase A rows (work rows) (bits rows)).1)).isSome) := by
  obtain ⟨E,law⟩:=addressed A L width
  refine ⟨E,?_⟩
  intro ws ret h coin out yes bs placed
  have payload := LiteralLateFirstReturn.packed_return A L (E (work L.retained)) ret h coin out yes bs
  dsimp only at payload
  have moved := (law (work L.retained) (bits L.retained)).trans (by rw [placed,payload])
  have ready := congrArg Prod.fst moved
  subst L
  exact LiteralNativeFirstReturn.half A.source b A.limits I ends k A.F (A.pack ws) A.guards A.book
    A.usable h coin out yes (fun rows=>(phase A rows (work rows) (bits rows)).1) got ready odd cop suffix

end Reached


end LiteralFloorFirstReturn
set_option linter.hashCommand false in
#print axioms LiteralFloorFirstReturn.half_at
