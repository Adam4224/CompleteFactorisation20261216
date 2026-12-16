module

public import ReachedActualSparseWidth
public import ReachedAuxiliaryPivot

@[expose] public section

/-! Astra 6.2. The reached pivot chooses the size of the sparse packet.
The public reader supplies the actual rows and packet to literal square
recovery. All returned pivot outcomes contribute to its expectation. -/
noncomputable section
namespace ReachedNativePublicReader
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open MainInternalChildLoop (Outcome)
open NativeMixedLedger NativeObservedArchive LiteralReachedArchive
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 7000

def quota {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) : Outcome N W→ℕ
  | .failed | .factor _ _ => 0
  | .row w => ReachedActualSparseWidth.size F j rows (pack w)

def solve {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (p : Outcome N W) :
    Reader (ReachedPublicCursor.Public N s) :=
  (ReachedActualSparseWidth.readPrefix (quota F pack rows j p)).bind fun bits=>
    .done (LiteralLateFirstReturn.afterPivot F pack rows j bits p).1

theorem solve_mean {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (p : Outcome N W)
    (pay : ReachedPublicCursor.Public N s→ℝ) :
    (solve F pack rows j p).mean pay =
      avg (fun w : LiteralSparseFair.Raw (quota F pack rows j p)=>
        pay (LiteralLateFirstReturn.afterPivot F pack rows j w.val p).1) := by
  rw [solve,mean_bind]
  exact ReachedActualSparseWidth.prefix_mean _ _

variable {k N n m : ℕ} [NeZero N] (A : LateOpenedEpoch.Tuple k N n m)

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    Reader (ReachedPublicCursor.Public N N.size) :=
  (ReachedAuxiliaryPivot.atRows A rh grh rows).bind
    (solve A.F A.pack rows (Nat.clog 2 (8*A.pages)))

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]

theorem original (A : LateOpenedEpoch.Tuple k (u*v) n m)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))
    (pay : ReachedPublicCursor.Public (u*v) (u*v).size→ℝ) :
    (run A rh grh rows).mean pay =
      avg (fun t : LiteralLatePivotPhase.Work A rows=>
        let p:=ReachedPivotPermutation.floorPivot A rows t
        let len:=quota A.F A.pack rows (Nat.clog 2 (8*A.pages)) p
        avg (fun w : LiteralSparseFair.Raw len=>pay (LiteralFloorFirstReturn.phase A rows t w.val).1)) := by
  rw [run,mean_bind]
  let xs:=LateUniformOpenedProbes.auxiliaryDraws A.aux
  let bad:=LateOpenedAuxiliaryRows.bad A.aux A.auxSeed
  let snap:=LiteralLatePivotPhase.snapshot rows
  let full:=solve A.F A.pack rows (Nat.clog 2 (8*A.pages))
  have law:=ReachedAuxiliaryPivot.execute_mean rh grh k (u*v) xs A.auxSeed.base.form bad snap
    (fun p=>(full p).mean pay)
  apply law.trans
  apply congrArg avg
  funext t
  exact solve_mean _ _ _ _ _ _

end ReachedNativePublicReader
set_option linter.hashCommand false in
#print axioms ReachedNativePublicReader.original
