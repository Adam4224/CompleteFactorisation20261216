module

public import BitTapeNodeCost
public import BitTapeDFSChargeGeneral
public import BitTapeCertificate

@[expose] public section

/-! A sufficient and machine-independent success condition for a tape
attempt. The scheduler pays for every draw, including all the schedules
for which nothing is known about the probability of success. -/
noncomputable section
namespace BitTape.Engine
open BitZFair (law)
open Filter Real IntegerInputScales
open LateAuxiliarySchedule (epsilon)
open NativeLiteralPrimeTest (test)
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

def Wins (P : Engine) : Prop :=
  ∃ᶠ k : ℕ in atTop, 15≤k ∧ ∀ᶠ N : ℕ in atTop, 1<N → test N=false →
    ∃ x : ℝ, 0<x ∧ x≤P.chance N k ∧ 1/x≤exp (epsilon k*H N)

theorem sufficient {P : Engine} (pr : ∀ N, test N=true ↔ Nat.Prime N) (h : Wins P) :
    DFS.Certified (Node.block P) ((P.gate.depth:ℝ)*(64/9:ℝ)^(1/3:ℝ)) := by
  apply DFS.certify (by positivity)
  refine DFS.charge_general (q:=Panel.probability P) P.gate.positive
    (fun N l => Panel.positive P l (pr N)) (Node.cost P pr)
    (fun N l t => Panel.prob_prime P (Nat.zero_lt_of_lt l) t) ?_
  apply h.mono
  intro k hk
  refine ⟨hk.1,?_⟩
  filter_upwards [hk.2] with N hn
  intro l no gt lt
  obtain ⟨x,pos,hit,e⟩ := hn l no
  refine ⟨x,pos,e,le_trans ?_ (Panel.selected P (Nat.zero_lt_of_lt l) no gt lt)⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hit (by positivity)) (by positivity)

theorem sharp {P : Engine} (pr : ∀ N, test N=true ↔ Nat.Prime N)
    (one : P.gate.depth=1) (h : Wins P) :
    DFS.Certified (Node.block P) ((64/9:ℝ)^(1/3:ℝ)) := by
  simpa only [one,Nat.cast_one,one_mul] using sufficient pr h

end BitTape.Engine
#print axioms BitTape.Engine.sufficient
#print axioms BitTape.Engine.sharp
