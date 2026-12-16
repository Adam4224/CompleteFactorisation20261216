module

public import ReachedPublicAverage
public import FairKalaiIndex

@[expose] public section

/-! Astra 6.2. Compute the sparse prefix length from the returned rows.
Its certified width agrees on valid matrices. Invalid matrices have
zero comparison payoff and may use their own actual column count. -/
noncomputable section
namespace ReachedActualSparseWidth
open NativeMixedPrepared NativeMixedLedger NativeObservedArchive SparseSolverField
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open PhysicalPublicContinuation MainPrivateStoppedDriver
open scoped Classical
set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

def size {N raw s : ℕ} (F : Family N s) (mark : ℕ)
    (rows : NativePhysicalPrepared.Returned raw) (ws : PivotRows s) :=
  let m:=rows.length+ws.length
  let flags:=LiteralPublicFlags.flags F (⟨rows,ws⟩ : Archive raw s)
  let c:=(LatePublicSparseErasure.keys (RetainedColumnCodes.code F.probeCount) flags).length
  mark+(3*m+c)*width m

theorem valid {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
    (A : LateOpenedEpoch.Tuple k (u*v) n m) (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))
    (ws : PivotRows (u*v).size) (ok : LateCertifiedMatrix.Valid k A.F L ws) :
    size A.F (Nat.clog 2 (8*A.pages)) L.retained ws=LiteralFirstReturnUniform.prefixLen A L ws := by
  have eq:=LiteralPublicFlags.flags_eq A.F (archive L ws) (fun _=>rfl) (observedValue L) ok.rows
  change LiteralPublicFlags.flags A.F (⟨L.retained,ws⟩ : Archive _ _) =
    LatePublicSparseErasure.table A.F L ws at eq
  unfold size
  rw [eq]
  rfl

def readPrefix (n : ℕ) : Reader (List Bool) :=
  (FairKalaiIndex.word n).bind (fun w=>.done (KalaiExactCoin.encode n w))

theorem prefix_mean (n : ℕ) (pay : List Bool→ℝ) :
    (readPrefix n).mean pay=avg (fun w : LiteralSparseFair.Raw n=>pay w.val) := by
  rw [readPrefix,mean_bind,FairKalaiIndex.word_mean]
  calc
    _ = avg (fun w : KalaiExactCoin.Word n=>pay (KalaiExactCoin.encode n w)) := by
      simp only [mean,avg,KalaiExactCoin.word_card,Nat.cast_pow,Nat.cast_ofNat]
    _ = _ := avg_equiv (LiteralSparseFair.rawEquiv n) (fun w=>pay w.val)

end ReachedActualSparseWidth
set_option linter.hashCommand false in
#print axioms ReachedActualSparseWidth.valid
set_option linter.hashCommand false in
#print axioms ReachedActualSparseWidth.prefix_mean
