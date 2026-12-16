module

public import LateAuxiliaryReturnedBounds
public import LateAuxiliaryRoutedPool

@[expose] public section

/-! Astra 6.2. All returned pivots of the literal opened late pool
carry their positive rational lists and uniform atom coordinates. -/
noncomputable section
namespace LateAuxiliaryOpenedAtomBounds
open Filter LateAuxiliarySchedule IntegerInputScales
open LateAuxiliaryRoutedCertificates (selected Fval)
open LateAuxiliaryRoutedPivot (Book run)
open LateAuxiliaryReturnedBounds (width allCoordinates rational)
open NativeReturnedBox (Within)
open OriginalAuxiliaryPool (FieldDraw)
open OriginalPhysicalSetupPool (auxRun physical)
open KalaiAdaptiveTranscript
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 6100000

theorem actual {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀ (n l : ℕ) {Obs Res : Type*}
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List FieldDraw) (bad : Fin xs.length→ℤ)
      (log : Log Obs Records Res l) (t : Book (j:=j) (N:=N) xs.get log) (rows),
      LateAuxiliaryRoutedPool.execute (j:=j) (N:=N) f xs bad log t=.row rows →
      ∀pe i W,(pe,i,W)∈rows → Within (width N) W ∧ ∀a∈W,
        let Q:=(xs.get i).1
        let r:=(xs.get i).2.1
        0<r*a.point.2-Q*a.point.1 ∧ Q*a.point.1+SmallPart.value a.rational=r*a.point.2 ∧
        RetainedRationalProvenance.Verified (LateAuxiliaryPoolBudget.upper N) r a := by
  filter_upwards [allCoordinates late] with N geometry
  intro nz n l Obs Res f xs bad L t rows ret pe i W entry
  have live : run (j:=j) (N:=N) xs.get f bad (List.finRange xs.length) L t=.row rows := by
    cases e : auxRun (physical (N:=N) f) xs <;> simp only [LateAuxiliaryRoutedPool.execute,e] at ret
    all_goals first | exact ret | cases ret
  obtain ⟨_,_,_,_,selected,hit⟩ := selected xs.get f bad L (List.finRange xs.length) t live entry
  exact ⟨geometry _ (xs.get i).1 (xs.get i).2.1 pe.1 (Fval xs.get f i) (bad i) selected W hit,
    rational (Fval xs.get f i) (bad i) selected W hit⟩

end LateAuxiliaryOpenedAtomBounds
set_option linter.hashCommand false in
#print axioms LateAuxiliaryOpenedAtomBounds.actual
