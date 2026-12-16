module

public import BitTapeScreenReportClient
public import BitTapeScreenReportLicence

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
set_option maxHeartbeats 245000
set_option maxRecDepth 1200

open LateInternalGatePrices (genus elliptic)
attribute [local irreducible] BitScreenArithmeticCutoffs.baseCutoff BitScreenArithmeticCutoffs.target
  LateInternalGatePrices.genus LateInternalGatePrices.elliptic
private theorem add_mul (x a b z : ℕ) (h : x+a ≤ b) :
    x+a*(z+1) ≤ b*(z+1) := by
  have p := Nat.succ_pos z
  have r := Nat.mul_le_mul_right (z+1) h
  rw [Nat.add_mul] at r
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right x p) _).trans r

private theorem major (x : Job) (a d d' w : ℕ)
    (ok : a+(size x+2)^d ≤ (w+2)^d') :
    a+gateCost d true x ≤ (w+2)^d' * (genus x.base+elliptic x.target+1) := by
  rw [gateCost,scale,ite_eq_left (rfl : true=true)]
  exact add_mul a ((size x+2)^d) ((w+2)^d') (genus x.base+elliptic x.target) ok

theorem allowance (d : ℕ) (s : ScreenCase) : extra s+gateCost d true (job s) ≤
    privateCost (small d).choose s.schedule.k s.schedule.N s.schedule.screen := by
  have h := major (job s) (extra s) d (small d).choose s.width ((small d).choose_spec s)
  unfold privateCost
  dsimp only [job,ScreenCase.base,ScreenCase.target,ScreenCase.width,BitYPrivate.CutoffArgs.width] at h
  exact h

end BitTape.ScreenReport.Stamp
#print axioms BitTape.ScreenReport.Stamp.allowance
