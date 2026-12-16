module

public import LiteralLateFirstReturn
public import LiteralSparseFair

@[expose] public section

/-! Astra 6.2. Integrate over the real sparse bit prefix and the attained
private fibre, keeping the actual failed solver trials in the law. -/
namespace LiteralFirstReturnUniform
open LiteralLateEpochComparison LiteralLateFibre
open NativeMixedLedger NativeObservedArchive NativeSparseReady
open MainPrivateEpochProbability MainPrivatePostQuota
open PhysicalPublicContinuation PhysicalNativeGate MainPrivateStoppedDriver
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open SparseSolverField PrivateVirtualUniform
open scoped Classical BigOperators
set_option maxHeartbeats 7200000
set_option maxRecDepth 24500
set_option synthInstance.maxSize 8192

private theorem product_lower {P X : Type*} [Fintype P] [Fintype X]
    (good : P→Prop) (hit : P→X→Prop) (c : ℝ)
    (charge : ∀p,good p→c≤prob (hit p)) :
    c*prob good≤prob (fun z : P×X=>hit z.1 z.2) := by
  rw [prob_prod]
  have each (x : P) : c*indicator (good x)≤prob (hit x) := by
    by_cases ok : good x
    · simpa only [indicator,if_pos ok,mul_one] using charge x ok
    · simpa only [indicator,if_neg ok,mul_zero] using prob_nonnegative (hit x)
  have total := avg_mono each
  have price : (∑ p : P,c*indicator (good p))/(Fintype.card P:ℝ)=c*prob good := by
    rw [←Finset.mul_sum,prob]
    ring
  rw [price] at total
  exact total

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
variable [Fintype (RawFibre (canonical I) (canonical ∘ ends))]
variable [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]

noncomputable def prefixLen (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (w : PivotRows (u*v).size) :=
  Nat.clog 2 (8*A.pages) +
    (3*LatePublicSparseErasure.rowCount L w+LatePublicSparseTape.columns A.F L w)*
      width (LatePublicSparseErasure.rowCount L w)

theorem original
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (e : L=observed A.source b A.limits I ends)
    (work : (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))→LiteralLatePivotPhase.Work A rows)
    (got : L.result=.rows)
    {ws} (ret : LateOpenedEpoch.pivot A L (work L.retained)=.row ws)
    (h : LateCertifiedMatrix.Valid k A.F L (A.pack ws))
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (publicSuffix : List Bool) (privateSuffix : List PairCode) :
    (1:ℝ)/2 * PhysicalPublicAction.mass (LateCertifiedMatrix.action k A.F A.guards A.book A.usable L (A.pack ws)) ReplySuccess
      ≤ prob (fun tr : LiteralSparseFair.Raw (prefixLen A L (A.pack ws))×RawFibre (canonical I) (canonical ∘ ends) =>
      (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
        (privatePacket I ends tr.2 privateSuffix)
        (fun rows=>(LiteralLateFirstReturn.phase A rows (work rows) (tr.1.val++publicSuffix)).1)).isSome) := by
  let C := LatePublicSparseTape.Coins k A.F L (A.pack ws)
  let R := RawFibre (canonical I) (canonical ∘ ends)
  let B := LiteralSparseFair.Raw (prefixLen A L (A.pack ws))
  let z : C≃B := LiteralSparseFair.fair _ _ _ _
  let good (t : C) : Prop := LatePublicSparseTape.compute k A.F L (A.pack ws) t≠none
  let wins (t : List Bool) (r : R) : Prop :=
    (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
      (privatePacket I ends r privateSuffix)
      (fun rows=>(LiteralLateFirstReturn.phase A rows (work rows) (t++publicSuffix)).1)).isSome
  have pulled := prob_equiv (z.prodCongr (Equiv.refl R)) (fun tr : B×R=>wins tr.1.val tr.2)
  change prob (fun tr : C×R=>wins (LiteralSparsePacket.write tr.1) tr.2)=
    prob (fun tr : B×R=>wins tr.1.val tr.2) at pulled
  change _≤prob (fun tr : B×R=>wins tr.1.val tr.2)
  rw [←pulled,←LatePublicSparseTape.success_probability k A.F L (A.pack ws) A.guards A.book A.usable h]
  change (1:ℝ)/2*prob good≤prob (fun tr : C×R=>wins (LiteralSparsePacket.write tr.1) tr.2)
  refine product_lower (P:=C) (X:=R) good (fun t r=>wins (LiteralSparsePacket.write t) r) (1/2) ?_
  intro t live
  let σ := LatePublicSparseTape.fairEquiv k A.F L (A.pack ws) A.guards A.book A.usable h
  let coin := σ.symm t
  have name : LatePublicSparseTape.fairEquiv k A.F L (A.pack ws) A.guards A.book A.usable h coin=t :=
    σ.apply_symm_apply t
  have reply := LatePublicSparseTape.compute_payload k A.F L (A.pack ws) A.guards A.book A.usable h coin
  rw [name] at reply
  cases done : ((LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).run coin).output with
  | none =>
    rw [done] at reply
    exact (live reply).elim
  | some out =>
    have pos := LiteralLateFirstReturn.half_at A b I ends L e work
      (fun _=>LiteralSparsePacket.write t++publicSuffix) got ret h coin out done publicSuffix
      (by rw [name]) odd cop privateSuffix
    exact pos

end LiteralFirstReturnUniform
set_option linter.hashCommand false in
#print axioms LiteralFirstReturnUniform.original
