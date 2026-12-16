module

public import BitTapeScreenReportClient
public import BitTapeScreenReportAllowance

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
theorem agree (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : ScreenCase)
    (pos : 0<s.cofactor) :
    BitPrivatePaidScreen.gate rh grh s.schedule.k s.schedule.N s.schedule.screen s.cofactor pos =
      SmallFactorStreamedTrials.transform (readGate rh grh true (job s) pos)
        (stamp s.schedule.N s.schedule.screen pos) := by
  have p := Nat.lt_of_lt_of_le pos s.fit
  rw [BitPrivatePaidScreen.gate_eq rh grh _ _ p,BitScreenArithmeticGate.gate_agrees,
    BitScreenArithmeticGate.gateInput,ite_eq_left s.fit,←base_cutoff_eq _ p,←target_eq p]
  rfl

theorem on_stamp {P : Draw.Block Pair.Port} {d : ℕ} (policy : GateSpec P d)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : ScreenCase)
    (pos : 0<s.cofactor) {w t : List Bool} {r}
    (h : SmallFactorStreamedTrials.transform (readGate rh grh true (job s) pos)
        (stamp s.schedule.N s.schedule.screen pos) w=some (r,t)) :
    ∃ u, w=u++t ∧ (block P).Exec (state (src s) true) (state (privateOutput r) false)
      u (privateCost (small d).choose s.schedule.k s.schedule.N s.schedule.screen) := by
  obtain ⟨v,hv,e⟩ := Private.Forest.map_some h
  subst r
  have live : 0<s.schedule.N.size := Nat.size_pos.mpr (pos.trans_le s.fit)
  obtain ⟨sound,u,eq,p⟩ := policy rh grh true (job s) live pos s.fit (a:=v) (w:=w) (t:=t) hv
  have result := run (P:=P) s pos (t:=v) sound p
  exact ⟨u,eq,result.mono (allowance d s)⟩

theorem complete {P : Draw.Block Pair.Port} {d : ℕ} (policy : GateSpec P d) :
    PrivateSpec (block P) (small d).choose := by
  intro rh grh k N i a pos fit w t r h
  let s : ScreenCase := ⟨⟨k,N,i⟩,a,fit⟩
  apply on_stamp policy rh grh s pos (w:=w) (t:=t) (r:=r)
  rw [←agree]
  exact h

end BitTape.ScreenReport.Stamp
#print axioms BitTape.ScreenReport.Stamp.complete
