module

public import PerronKernel
public import SmoothPhaseBounds

@[expose] public section

/-! Astra 6.2. From a bound on the genuine finite Euler product on
one vertical line to the exact smooth prefix bound used in equation (9). -/
noncomputable section
namespace SmoothPrefixTransfer
open MeasureTheory Complex CharacterPhases SmoothEulerSeries SmoothPerron PerronKernel
open scoped BigOperators Classical

theorem incLower {n : ℕ} (np : 0<n) : 1/((n+1:ℕ):ℝ)≤ increment n := by
  have p : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have q : 0<((n+1:ℕ):ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne'] at h
  have e : (n:ℝ)/((n+1:ℕ):ℝ)-1= -(1/((n+1:ℕ):ℝ)) := by push_cast;field_simp <;> ring
  rw [e] at h
  unfold increment
  linarith only [h]

theorem integralEstimate {n : ℕ} (F : ℝ→ℂ) (S : ℂ) (np : 0<n) {σ η W : ℝ} (half : 1/2≤σ)
    (ep : 0<η) (eo : 2*η≤1) (wz : 0≤W) (analytic : ∀t,‖F t‖≤W*(weight t)^η)
    (identity : (∫t,F t*(kernel σ (Real.log ((n+1:ℕ):ℝ)) t-kernel σ (Real.log (n:ℝ)) t))=S*(increment n:ℂ)) :
    ‖S‖≤((4*8^(2*η))*(2/η))*W*((n+1:ℕ):ℝ)^(σ+2*η) := by
  let q : ℝ := ((n+1:ℕ):ℝ)
  let a := Real.log q
  let b := Real.log (n:ℝ)
  let h := a-b
  let G : ℝ := 4*(8:ℝ)^(2*η)
  have qp : 0<q := Nat.cast_pos.mpr (Nat.succ_pos n)
  have geom : 1/q≤h := incLower np
  have hp : 0<h := (one_div_pos.mpr qp).trans_le geom
  have ab : b<a := sub_pos.mp hp
  have gz : 0≤G := by dsimp [G];positivity
  let C := W*(G*(Real.exp (σ*a)*h*h^(-(2*η))))
  have major (t : ℝ) :
      ‖F t*(kernel σ a t-kernel σ b t)‖≤C*density η t := by
    rw [norm_mul]
    apply (mul_le_mul (analytic t) (envelope half ab ep eo t) (norm_nonneg _)
      (mul_nonneg wz (Real.rpow_nonneg (weightPos t).le _))).trans_eq
    dsimp only [C,G,h,density]
    rw [show -1-η=η+(-1-2*η) by ring,Real.rpow_add (weightPos t)]
    ring
  have bound := norm_integral_le_of_norm_le ((densityIntegrable ep).const_mul C) (Filter.Eventually.of_forall major)
  rw [identity,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    _root_.abs_of_nonneg (show 0≤ increment n from hp.le),integral_const_mul,densityIntegral ep] at bound
  have inv : h⁻¹≤q := by
    rw [←one_div,div_le_iff₀ hp];rw [div_le_iff₀ qp] at geom;linarith only [geom,mul_comm q h]
  have cap : h^(-(2*η))≤q^(2*η) := by
    rw [Real.rpow_neg hp.le,←Real.inv_rpow hp.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hp.le) inv (by positivity)
  have pow : Real.exp (σ*a)=q^σ := by rw [Real.rpow_def_of_pos qp];dsimp [a];rw [mul_comm]
  apply le_of_mul_le_mul_right _ hp
  change ‖S‖*h≤((G*(2/η))*W*q^(σ+2*η))*h
  apply bound.trans
  dsimp only [C]
  rw [pow,Real.rpow_add qp]
  calc
    _ = ((G*(2/η))*W*q^σ*h)*h^(-(2*η)) := by ring
    _ ≤ ((G*(2/η))*W*q^σ*h)*q^(2*η) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by ring

theorem prefixEstimate {m y n : ℕ} (χ : Character m) (np : 0<n) {σ η W : ℝ} (half : 1/2≤σ)
    (so : σ≤1) (ep : 0<η) (eo : 2*η≤1) (wz : 0≤W)
    (analytic : ∀t,‖product χ y (PerronRamp.slope σ t)‖≤W*(weight t)^η) :
    ‖DividedCharacters.interval χ y 0 n‖≤((4*8^(2*η))*(2/η))*W*((n+1:ℕ):ℝ)^(σ+2*η) := by
  exact integralEstimate _ _ np half ep eo wz analytic (sharp χ y np (by linarith only [half]) (so.trans (by norm_num)))

def eta : ℝ := 1/128
def sigma : ℝ := 1/2+eta
def loss : ℝ := 1/32

theorem parameters {y : ℕ} {C : ℝ} (cz : 0≤C)
    (analytic : ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → ∀t,
      ‖product χ y (PerronRamp.slope sigma t)‖≤(C*(m:ℝ)^(2*eta))*(weight t)^eta) :
    SmoothPhaseBounds.PrefixBound y (1/2+loss) loss (((4*8^(2*eta))*(2/eta))*C*2) := by
  intro m mp χ hc n
  by_cases nz : n=0
  · subst n
    simp only [DividedCharacters.interval,Finset.Ioc_self,Finset.sum_empty,norm_zero,CharP.cast_eq_zero]
    unfold eta loss;positivity
  have np := Nat.pos_of_ne_zero nz
  have m₁ : 1≤(m:ℝ) := by exact_mod_cast mp
  have n₁ : 1≤(n:ℝ) := by exact_mod_cast np
  have w := prefixEstimate χ np (y := y) (show 1/2≤sigma by norm_num [sigma,eta]) (show sigma≤1 by norm_num [sigma,eta])
    (show 0<eta by norm_num [eta]) (show 2*eta≤1 by norm_num [eta])
    (mul_nonneg cz (Real.rpow_nonneg (Nat.cast_nonneg m) (2*eta))) (analytic m mp χ hc)
  have e₁ : (m:ℝ)^(2*eta)≤(m:ℝ)^loss := Real.rpow_le_rpow_of_exponent_le m₁ (by norm_num [eta,loss])
  have e₂ : ((n+1:ℕ):ℝ)^(sigma+2*eta)≤2*((n:ℝ)^(1/2+loss)) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg (n+1)) (show ((n+1:ℕ):ℝ)≤2*(n:ℝ) by push_cast;linarith) (show 0≤sigma+2*eta by norm_num [sigma,eta])
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h
    apply h.trans (mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num [sigma,eta,loss]))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num))
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show sigma+2*eta≤1 by norm_num [sigma,eta]))
  have g : 0≤(4*8^(2*eta))*(2/eta) := by unfold eta;positivity
  apply w.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₁ cz) g) e₂
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg g (mul_nonneg cz (Real.rpow_nonneg (Nat.cast_nonneg _) _)))).trans_eq ?_)
  ring

end SmoothPrefixTransfer
#print axioms SmoothPrefixTransfer.prefixEstimate
#print axioms SmoothPrefixTransfer.parameters
