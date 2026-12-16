module

public import KalaiExactCoin
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Astra 6.2. A lower bound for the actual accepted mass from the
checked supply of split-prime pairs. -/

noncomputable section
namespace KalaiOuterAcceptance
open Filter Finset KalaiClassLaw KalaiDyadicProposal KalaiAcceptedIdeal
open scoped Classical Topology

abbrev bandStart (N : ℕ) := cap N / 4
abbrev scale (N : ℕ) := Nat.clog 2 (cap N)

theorem scale_covers (N : ℕ) : cap N ≤ 2 ^ scale N :=
  Nat.le_pow_clog (by decide) _

private theorem split_count_le (N a : ℕ) :
    (PrivateSplitForms.forms (3 * N) a).card ≤ Fintype.card (Reduced N) := by
  let P := PrivateSplitForms.forms (3 * N) a
  have hx (z : P) : ∃ x : Reduced N, x.a = z.val.1 ∧ x.r = z.val.2 := by
    obtain ⟨hz, hr⟩ := mem_filter.mp z.property
    have hp : 0 < z.val.1 := (Nat.zero_le a).trans_lt (mem_Ioc.mp (mem_product.mp hz).1).1
    change ∃ x : Accepted (disc N), x.a = z.val.1 ∧ x.r = z.val.2
    have D : disc N = -((3 * N : ℕ) : ℤ) := by simp only [disc, Nat.cast_mul, Nat.cast_ofNat]
    rw [D]
    exact split_accepted hp hr
  let f (z : P) : Reduced N := (hx z).choose
  have h : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact Prod.ext ((hx x).choose_spec.1.symm.trans
      ((congrArg Accepted.a he).trans (hx y).choose_spec.1))
      ((hx x).choose_spec.2.symm.trans
        ((congrArg Accepted.r he).trans (hx y).choose_spec.2))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f h

private theorem labels_card_upper (k : ℕ) : (labels k).card ≤ (k + 1) ^ 2 := by
  unfold labels
  apply (card_filter_le _ _).trans
  rw [card_product, card_range, pow_two]

private theorem denominator_bound (N : ℕ) (ha : 0 < bandStart N) :
    denominator (scale N) ≤ 28 * (bandStart N : ℝ) * ((scale N : ℝ) + 1) ^ 2 := by
  let a := bandStart N
  let L := cap N
  let k := scale N
  have hL : 0 < L := by change 0 < L / 4 at ha; omega
  have hLa : L ≤ 7 * a := by
    change 0 < L / 4 at ha
    change L ≤ 7 * (L / 4)
    omega
  have hp : 2 ^ k < 2 * L := (KalaiExactCoin.block_bounds L hL).2
  have hpow : 2 ^ (k + 1) ≤ 28 * a := by
    rw [pow_succ']
    have h := (Nat.mul_lt_mul_of_pos_left hp (by decide : 0 < 2)).le
    exact h.trans (by omega)
  have h := Nat.mul_le_mul (labels_card_upper k) hpow
  calc
    denominator k ≤ (((k + 1) ^ 2 * (28 * a) : ℕ) : ℝ) := by
      unfold denominator
      exact_mod_cast h
    _ = 28 * (a : ℝ) * ((k : ℝ) + 1) ^ 2 := by push_cast; ring

theorem split_acceptance_bound (N : ℕ) (ha : 2 ≤ bandStart N)
    (supply : (bandStart N : ℝ) / (4 * Real.log (2 * bandStart N : ℕ)) ≤
      ((PrivateSplitForms.forms (3 * N) (bandStart N)).card : ℝ)) :
    1 / (448 * ((scale N : ℝ) + 1) ^ 2 * Real.log (2 * bandStart N : ℕ)) ≤
      proposalSuccess (scale N) (scale_covers N) := by
  let a := bandStart N
  let k := scale N
  let ℓ := Real.log (2 * a : ℕ)
  have hal : 0 < a := (by decide : 0 < 2).trans_le ha
  have hl : 0 < ℓ := Real.log_pos (by exact_mod_cast (show 1 < 2 * a by omega))
  have hd : 0 < denominator k :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr (labels_nonempty _))) (by positivity)
  have hden := denominator_bound N hal
  have hc : (a : ℝ) / (4 * ℓ) ≤ (Fintype.card (Reduced N) : ℝ) :=
    supply.trans (by exact_mod_cast split_count_le N a)
  rw [proposal_success _ (KalaiRootBound.class_root_bound N)]
  apply le_trans ?_ (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ 4 * denominator k))
  change 1 / (448 * ((k : ℝ) + 1) ^ 2 * ℓ) ≤
    (a : ℝ) / (4 * ℓ) / (4 * denominator k)
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hden hl.le]

private theorem band_tendsto : Tendsto bandStart atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((4 * b) ^ 2)] with N hN
  have h : 4 * b ≤ cap N := Nat.le_sqrt.mpr (by
    rw [← pow_two]
    exact hN.trans (by omega))
  change b ≤ cap N / 4
  omega

private theorem band_square_lt {N : ℕ} (hN : 0 < N) : (2 * bandStart N) ^ 2 < 3 * N := by
  have h := Nat.sqrt_le (4 * N)
  change cap N * cap N ≤ 4 * N at h
  have hb : 4 * bandStart N ≤ cap N := by
    change 4 * (cap N / 4) ≤ cap N
    omega
  have hsq := Nat.pow_le_pow_left hb 2
  rw [pow_two] at hsq
  have h' : 4 * (2 * bandStart N) ^ 2 ≤ 4 * N := by nlinarith only [h, hsq]
  omega

private theorem log_modulus_bound : ∀ᶠ N : ℕ in atTop,
    Real.log (4 * (3 * N) : ℕ) ≤ (bandStart N : ℝ) ^ (1 / 10 : ℝ) := by
  have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1 / 10))
  have hcast : Tendsto (fun N : ℕ => (bandStart N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp band_tendsto
  filter_upwards [hcast.eventually hl, band_tendsto.eventually (eventually_ge_atTop (2 : ℕ)),
    eventually_ge_atTop (1 : ℕ)] with N hr ha hN
  let a := bandStart N
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hL : cap N + 1 ≤ 4 * a + 4 := by
    change cap N + 1 ≤ 4 * (cap N / 4) + 4
    omega
  have hsq : 4 * N < (cap N + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.lt_succ_sqrt (4 * N)
  have hsize : 12 * N ≤ 192 * a ^ 2 := by
    have hsmall : 4 * a + 4 ≤ 6 * a := by have := ha; change 2 ≤ a at this; omega
    have h1 := Nat.pow_le_pow_left (hL.trans hsmall) 2
    nlinarith only [hsq, h1, sq_nonneg a]
  have hpow : 192 * a ^ 2 ≤ a ^ 10 := by
    rw [show (10 : ℕ) = 8 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ ((show 192 ≤ 2 ^ 8 by decide).trans (Nat.pow_le_pow_left ha 8))
  have hreal : (4 * (3 * N) : ℕ) ≤ a ^ 10 := by omega
  have hlog := Real.log_le_log
    (Nat.cast_pos.mpr (by omega : 0 < 4 * (3 * N))) (Nat.cast_le.mpr hreal)
  rw [Nat.cast_pow, ← Real.rpow_natCast, Real.log_rpow (by linarith only [haR])] at hlog
  change ‖Real.log (a : ℝ)‖ ≤ (1 / 10 : ℝ) * ‖(a : ℝ) ^ (1 / 10 : ℝ)‖ at hr
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith only [haR])),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hr
  exact hlog.trans (by norm_num; linarith only [hr])

theorem eventually_split_acceptance (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N →
      1 / (448 * ((scale N : ℝ) + 1) ^ 2 * Real.log (2 * bandStart N : ℕ)) ≤
        proposalSuccess (scale N) (scale_covers N) := by
  filter_upwards [band_tendsto.eventually (PrivateSplitForms.supply rh grh),
    band_tendsto.eventually (eventually_ge_atTop (2 : ℕ)), log_modulus_bound,
    eventually_ge_atTop (1 : ℕ)] with N hs ha hlog hn hodd
  letI : NeZero (3 * N) := ⟨by omega⟩
  have ham : Odd (3 * N) := (by decide : Odd (3 : ℕ)).mul hodd
  exact split_acceptance_bound N ha (hs (3 * N) ham (band_square_lt hn) hlog)

theorem eventually_acceptance_poly (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N →
      1 / (448 * ((scale N : ℝ) + 1) ^ 3) ≤ proposalSuccess (scale N) (scale_covers N) := by
  filter_upwards [eventually_split_acceptance rh grh,
    band_tendsto.eventually (eventually_ge_atTop (2 : ℕ))] with N hs ha hodd
  let k := scale N
  let a := bandStart N
  have hp : 2 * a ≤ 2 ^ k := by
    apply le_trans ?_ (scale_covers N)
    change 2 * (cap N / 4) ≤ cap N
    omega
  have hl : 0 < Real.log (2 * a : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * a by omega))
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (show 0 < 2 * a by omega)) (Nat.cast_le.mpr hp)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hbound : Real.log (2 * a : ℕ) ≤ (k : ℝ) + 1 := by
    linarith only [hlog, mul_le_mul_of_nonneg_left htwo hk]
  apply le_trans ?_ (hs hodd)
  change 1 / (448 * ((k : ℝ) + 1) ^ 3) ≤
    1 / (448 * ((k : ℝ) + 1) ^ 2 * Real.log (2 * a : ℕ))
  rw [pow_succ, ← mul_assoc]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hbound (by positivity))

end KalaiOuterAcceptance

#print axioms KalaiOuterAcceptance.split_acceptance_bound
#print axioms KalaiOuterAcceptance.eventually_split_acceptance
#print axioms KalaiOuterAcceptance.eventually_acceptance_poly
