module

public import ReachedFastGateDraft
public import ReachedFiveScreenScan

@[expose] public section

/-! Astra 6.2. The instantiated first part of a private slot on an
advancing fair tape. The five actual capped gates return the same law
on their complete, possibly early, scan result as the original table. -/
noncomputable section
namespace ReachedNativeFiveScreens
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open MainPrivateScreenScan MainPrivateScreenReports
open LatePrivateReports (neutral stamp)
open scoped Classical
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def gate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) :
    ReachedFiveScreenScan.Gate N := fun j a ap =>
  if a≤N then
    (ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test N N.size
      (LatePrivateCutoffs.baseCutoff k N j) (cutoff N j) N.size a ap).bind
      fun t=>.done (stamp N j ap t)
  else .done (stamp N j ap (neutral a ap))

theorem gate_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ)
    (j : Fin 5) (a : ℕ) (ap : 0<a) (pay : Report N j a → ℝ) :
    (gate rh grh k N j a ap).mean pay =
      avg (fun z => pay (LatePrivateReports.report k N j a ap z)) := by
  by_cases fit : a≤N
  · simpa only [gate,if_pos fit,mean_bind,mean,LatePrivateReports.report] using
      ReachedFastGateDraft.privateScreen_mean rh grh k N j a ap fit (fun t=>pay (stamp N j ap t))
  · simp only [gate,if_neg fit,mean,LatePrivateReports.report,LatePrivateReports.tree,dif_neg fit]
    exact (avg_const (LatePrivateReports.Coins k N j) _).symm

theorem printed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N a : ℕ)
    (caps : Caps) (used : Counts) (s : State a) (pay : ScanResult N a → ℝ) :
    (ReachedFiveScreenScan.reached caps (gate rh grh k N) printedOrder used s).mean pay =
      avg (fun z : LatePrivateReports.Table k N =>
        pay (scan caps (LatePrivateReports.reports k N z) printedOrder used s)) :=
  ReachedFiveScreenScan.printed _ caps _ (gate_mean rh grh k N) used s pay

end ReachedNativeFiveScreens
set_option linter.hashCommand false in
#print axioms ReachedNativeFiveScreens.printed
