module

public import BitProbeArithmeticInput

@[expose] public section

/-! A uniform power saving gives the required absolute error on both
printed endpoints, without exceptional terms in either field. -/
noncomputable section
namespace BitProbePowerSaving

open Real NumberField Finset BitProbeArithmeticInput
open ProbeAbsoluteWindow ProbeActualPrimeSums ProbeExceptionalMass ProbeExactLOTransfer
open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open scoped Classical NumberField Topology
set_option autoImplicit false
set_option maxRecDepth 18500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 5000

def Estimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] (y : ℕ), 0 < y →
    |vonMangoldtPrefix (baseTerm (K := K)) y - (y : ℝ)| ≤
      C * (1 + (Module.finrank ℚ K : ℝ) + logDiscr K) *
        (((y+1 : ℕ) : ℝ) ^ (127/128 : ℝ)) + 3

private theorem absorb {x t d : ℝ} (hx : 1 ≤ x) (ht : 10 ≤ t) (hd : 1 ≤ d)
    (large : t^8 / 4 ≤ log x) {c : ℝ} (small : c ≤ 1/256) :
    t * (4*t) * ((x+1) ^ (127/128 : ℝ)) + 3 ≤ x * exp (-c*sqrt (log x/d)) := by
  have xp : 0 < x := by linarith
  have six : (10 : ℝ)^6 ≤ t^6 := pow_le_pow_left₀ (by norm_num) ht _
  have eight : 1000000*t^2 ≤ t^8 := by
    nlinarith only [mul_le_mul_of_nonneg_right six (sq_nonneg t)]
  have sq : 100 ≤ t^2 := by nlinarith
  have lx : 1 ≤ log x := by linarith only [large, eight, sq]
  have coeff : 8*t^2+3 ≤ exp (log x/256) := by
    linarith only [large, eight, sq, add_one_le_exp (log x/256)]
  have root : sqrt (log x/d) ≤ log x := by
    apply (Real.sqrt_le_left (by linarith : 0 ≤ log x)).mpr
    exact (div_le_self (by linarith : 0 ≤ log x) hd).trans (by nlinarith)
  have decay : c * sqrt (log x/d) ≤ (1/256)*log x :=
    mul_le_mul small root (Real.sqrt_nonneg _) (by norm_num)
  have shifted : (x+1) ^ (127/128 : ℝ) ≤ 2 * x ^ (127/128 : ℝ) := by
    calc
      _ ≤ (2*x) ^ (127/128 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (127/128 : ℝ) * x ^ (127/128 : ℝ) :=
        Real.mul_rpow (by norm_num) xp.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * x ^ (127/128 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num)) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  calc
    _ ≤ (8*t^2+3) * x ^ (127/128 : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left shifted (sq_nonneg t),
        Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 127/128)]
    _ ≤ exp (log x/256) * x ^ (127/128 : ℝ) :=
      mul_le_mul_of_nonneg_right coeff (by positivity)
    _ = exp (log x/256 + log x*(127/128)) := by
      rw [Real.rpow_def_of_pos xp, Real.exp_add]
    _ ≤ exp (log x + -c*sqrt (log x/d)) := by
      apply Real.exp_le_exp.mpr
      linarith only [decay]
    _ = _ := by rw [Real.exp_add, Real.exp_log xp]

private theorem endpoints {K : Type} [Field K] [NumberField K] {C c : ℝ} {T : ℕ}
    (hC : 0 < C) (small : c ≤ 1/256) (hT : 10 ≤ T) (CT : C ≤ T)
    (deg : Module.finrank ℚ K ≤ 2*T) (disc : logDiscr K ≤ T)
    (bound : ∀ y : ℕ, 0 < y →
      |vonMangoldtPrefix (baseTerm (K := K)) y - (y : ℝ)| ≤
        C * (1 + (Module.finrank ℚ K : ℝ) + logDiscr K) *
          (((y+1 : ℕ) : ℝ) ^ (127/128 : ℝ)) + 3) :
    Endpoints K c T none := by
  intro y hy
  have lower : ProbePrintedWindow.xNat T/2 ≤ y := by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Nat.div_le_self _ _
    · rfl
  have half : 0 < ProbePrintedWindow.xNat T/2 := by
    rw [← Nat.cast_pos (α := ℝ), ProbePrintedWindow.cast_half_xNat hT]
    exact div_pos (ProbeEffectiveWindow.window_pos _) (by norm_num)
  have yp := half.trans_le lower
  have large := ProbeEffectiveWindow.log_half_window_lower T hT
  rw [← ProbePrintedWindow.cast_half_xNat hT] at large
  have ly : (T : ℝ)^8 / 4 ≤ Real.log y :=
    large.trans (Real.log_le_log (by exact_mod_cast half) (by exact_mod_cast lower))
  have ht : (10 : ℝ) ≤ T := by exact_mod_cast hT
  have hd : (Module.finrank ℚ K : ℝ) ≤ 2*(T : ℝ) := by exact_mod_cast deg
  have dp : 1 ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have mult : C * (1 + (Module.finrank ℚ K : ℝ) + logDiscr K) ≤ (T : ℝ)*(4*(T : ℝ)) :=
    (mul_le_mul_of_nonneg_left (by linarith : 1 + (Module.finrank ℚ K : ℝ) +
      logDiscr K ≤ 4*(T : ℝ)) hC.le).trans (mul_le_mul_of_nonneg_right CT (by positivity))
  simp only [value, sub_zero]
  apply (bound y yp).trans
  rw [Nat.cast_add, Nat.cast_one]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right mult (by positivity :
    0 ≤ ((y : ℝ)+1) ^ (127/128 : ℝ))) 3).trans
      (absorb (by exact_mod_cast (show 1 ≤ y from yp)) ht dp ly small)

theorem sources (bound : Estimate) :
    ∃ c : ℝ, 0 < c ∧ ProbeTowerAbsolutePool.Sources c := by
  obtain ⟨C, hC, estimate⟩ := bound
  let c := 1 / (256+C)
  have hc : 0 < c := by unfold c; positivity
  have small : c ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨c,hc,Filter.Eventually.of_forall ?_⟩
  intro N n P w odd wide
  let T := NativeProbeIdealField.prec P w
  have pg := ProbePrintedWindow.precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)
  have hT : 10 ≤ T := pg.1
  have dn : n+2 ≤ T := pg.2.2.1
  have big : max (10 : ℝ) (max (2/(c/2)) (256*8)) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr wide)
  have CT : C ≤ T := by
    apply le_trans _ (max_le_iff.mp (max_le_iff.mp big).2).1
    unfold c
    rw [div_div_eq_mul_div, div_div_eq_mul_div, div_one]; linarith
  have d := NativePrintedProbeBook.degreeK P
  refine ⟨none, ⟨odd, wide, ?_, ?_, ?_⟩⟩
  · exact endpoints (K := P.K) hC small hT CT (by rw [d]; omega)
      (NativeProbeInitializedSupply.base_log_lt P w).le (estimate P.K)
  · intro b hb
    cases hb
  · intro u irr non kept
    let _ := irr
    let L := Extension u
    have degree : Module.finrank ℚ L = 2*(n+2) := by
      rw [← Module.finrank_mul_finrank ℚ P.K L, d, NativeProbeKummer.degree u, Nat.mul_comm]
    have discrPos : 0 < (NumberField.discr L).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
    have discrLe : (NumberField.discr L).natAbs ≤ Delta P :=
      NativeProbeInitializedSupply.extension_discr_le P u non (NativeProbeParameters.supports P kept)
    have logUpper : logDiscr L ≤ (T : ℝ) := by
      apply (Real.log_le_log (by exact_mod_cast discrPos)
        (by exact_mod_cast discrLe : ((NumberField.discr L).natAbs : ℝ) ≤ Delta P)).trans
      exact (ProbePrintedWindow.termlog_below_threshold (discrPos.trans_le discrLe)
        pg.2.2.2.2.1).le
    refine ⟨none, endpoints (K := L) hC small hT CT (by rw [degree]; omega)
      logUpper (estimate L), Or.inr ?_⟩
    intro b hb
    cases hb

end BitProbePowerSaving

set_option linter.hashCommand false in
#print axioms BitProbePowerSaving.sources
