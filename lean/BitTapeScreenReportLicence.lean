module

public import BitTapeScreenReportStamp

@[expose] public section

/-! Lift the shared cofactor gate to any of the five reached
private screens, charging cutoff construction and the stamp. -/
noncomputable section
namespace BitTape.ScreenReport.Stamp
open BitYFeasible (Small)
open BitYPrivate (ScreenCase cutoff_width cutoff_pair_fast)
open LatePrivateReports (stamp)
open BitScreenArithmeticCutoffs (base_cutoff_eq target_eq)
open BitTape.Elliptic (fee_small)
open TreeIO (state)
set_option maxHeartbeats 125000
set_option maxRecDepth 260
attribute [local irreducible] BitScreenArithmeticCutoffs.baseCutoff BitScreenArithmeticCutoffs.target TreeIO.fee
open LateInternalGatePrices (genus elliptic)

theorem small (d : ℕ) :
    Small ScreenCase.width (fun s => extra s+(size (job s)+2)^d) := by
  let W := ScreenCase.width
  have c := Small.const (w:=W)
  have n : Small W ScreenCase.size := Small.scale.mono (fun s => Nat.le_add_left _ _)
  have a : Small W (fun s => s.cofactor.size) := n.mono (fun s => Nat.size_le_size s.fit)
  have b : Small W (fun s => s.base.size) := (cutoff_width.pull ScreenCase.schedule).mono (fun s => by
    exact Nat.le_trans (Nat.le_add_right s.base.size s.target.size) (Nat.le_add_right _ s.size.size))
  have y : Small W (fun s => s.target.size) := (cutoff_width.pull ScreenCase.schedule).mono (fun s => by
    exact Nat.le_trans (Nat.le_add_left s.target.size s.base.size) (Nat.le_add_right _ s.size.size))
  have sz : Small W (fun s => size (job s)) := ((((n.add n).add b).add y).add n).add a
  have r : Small W room := (c 16).mul (Small.scale.add (c 5))
  have v : Small W visits :=
    ((c 4).mul ((Small.scale.add (c 2)).pow (BitYSeed.exp cutoff_pair_fast))).add (c 200)
  have prep : Small W prepWork := fee_small prepCode ((r.add ((c 80).mul (sz.add (c 1)))).add v)
  have middle := r.add (trees_small a)
  have done : Small W finishWork := fee_small finishCode (((middle.add (c 1)).add middle).add (c 240))
  have fee : Small W extra := (((((c 5).mul r).add (c 14)).add (prep.add (c 1))).add (c 1)).add done
  exact fee.add ((sz.add (c 2)).pow d)


end BitTape.ScreenReport.Stamp
#print axioms BitTape.ScreenReport.Stamp.small
