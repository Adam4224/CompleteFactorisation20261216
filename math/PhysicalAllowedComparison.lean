module

public import CompleteBandMoment

@[expose] public section

/-! Astra 6.2. Removing the prime divisors of a step preserves a
constant fraction of every complete dyadic band in the physical range. -/
noncomputable section
namespace PhysicalAllowedComparison
open Finset Filter Real CompleteBandMoment PrivateSplitSupply ScalarContentBounds
open scoped Classical BigOperators Topology

theorem population (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ P : ℕ in atTop,∀h : ℕ,0<h → log h≤(P:ℝ)/8 →
      0<(allowed P h).card ∧ ((band P).card:ℝ)≤3*((allowed P h).card:ℝ) := by
  filter_upwards [PhysicalParentBand.population rh grh,eventually_ge_atTop (2:ℕ)] with P pop two
  intro h hp hs
  let J := band P
  let B := J.filter (·∣h)
  let G := allowed P h
  have pp : (0:ℝ)<P := Nat.cast_pos.mpr (by omega)
  have l := log_le_log (by norm_num : (0:ℝ)<2) (Nat.ofNat_le_cast.mpr two)
  have lp := (log_pos (by norm_num : (1:ℝ)<2)).trans_le l
  have l2 : log (2*P:ℕ)≤2*log (P:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) pp.ne'];linarith only [l]
  have big : 0<log (2*P:ℕ) := log_pos (by exact_mod_cast (show 1<2*P by omega))
  have bound := pop h hp hs
  rw [←allowedEq] at bound
  change (P:ℝ)/(8*log (2*P:ℕ))≤(G.card:ℝ) at bound
  have gp : 0<G.card := Nat.cast_pos.mp ((div_pos pp (mul_pos (by norm_num) big)).trans_le bound)
  have size := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) big)).mp bound
  have sum : (B.card:ℝ)*log (P:ℝ)≤logMass B := by
    calc
      _ = ∑_p∈B,log (P:ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun p ph => log_le_log pp (Nat.cast_le.mpr
        ((mem_Ioc.mp (mem_filter.mp (mem_filter.mp ph).1).1).1.le)))
  have rem := ramified hp J (fun _ mem => (mem_filter.mp mem).2)
  change logMass B≤log h at rem
  have upper := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg G.card)
  have b2 : (B.card:ℝ)≤2*(G.card:ℝ) := (mul_le_mul_iff_left₀ lp).mp (by
    nlinarith only [upper,hs,rem,sum,size])
  have both := card_filter_add_card_filter_not (s:=J) (p:=fun p=>p∣h)
  change B.card+G.card=J.card at both
  have eq : (B.card:ℝ)+(G.card:ℝ)=(J.card:ℝ) := by exact_mod_cast both
  exact ⟨gp,by change (J.card:ℝ)≤3*(G.card:ℝ);linarith only [b2,eq]⟩

theorem price {P h k : ℕ} {f g : ℕ→ℝ} {C : ℝ}
    (cp : 0≤C) (fg : ∀p∈allowed P h,∀t∈allowed P k,f p≤C*g t)
    (pos : ∀t∈allowed P k,0≤g t) (gp : 0<(allowed P k).card)
    (budget : ((band P).card:ℝ)≤3*((allowed P k).card:ℝ)) :
    (∑p∈allowed P h,f p)≤(3*C)*(∑t∈allowed P k,g t) := by
  let A := allowed P h
  let B := allowed P k
  have bp := (Nat.cast_pos.mpr gp : (0:ℝ)<B.card)
  have a : (A.card:ℝ)≤3*(B.card:ℝ) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ (band P)))).trans budget
  have z := mul_nonneg cp (sum_nonneg pos)
  apply (mul_le_mul_iff_left₀ bp).mp
  calc
    (∑p∈A,f p)*(B.card:ℝ) = ∑p∈A, ∑_t∈B, f p := by simp [sum_mul,mul_comm]
    _ ≤ ∑_p∈A,∑t∈B,C*g t := sum_le_sum (fun p ph => sum_le_sum (fun t th => fg p ph t th))
    _ = (A.card:ℝ)*(C*(∑t∈B,g t)) := by simp [mul_sum]
    _ ≤ (3*(B.card:ℝ))*(C*(∑t∈B,g t)) := mul_le_mul_of_nonneg_right a z
    _ = _ := by ring

end PhysicalAllowedComparison
#print axioms PhysicalAllowedComparison.population
#print axioms PhysicalAllowedComparison.price
