module

public import BitGenusAnalyticStarkScalars
public import LPPActualClassNumber
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-! Astra 6.2. The quartic completed zeta sample value in LPP II, Proposition 4.2. -/
noncomputable section
namespace BitGenusAnalyticTestValue

open NumberField LPPActualPicard LPPActualClassNumber LPPWeilFieldModel LPPCMMajorOrder
open LPPWeilBox LPPQuarticRealSubfield
open scoped BigOperators Polynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def cut (D : ℝ) : ℝ := 1/(4*Real.log D)
def sample (D : ℝ) : ℝ := 1+cut D

abbrev c : ℝ := 2*Real.pi

def slopeScale (D : ℝ) : ℝ :=
  Real.exp (-2*sample D+4*cut D*Real.log c)

/-- The real-axis value of the pole-cleared completion for signature (0,2). -/
def complete (D s Z : ℝ) : ℝ :=
  s*(s-1)*D^(s/2)*c^(-2*s)*Real.Gamma s^2*Z

private theorem log_pi_ge_one : 1 ≤ Real.log Real.pi := by
  have h : Real.exp 1 < Real.pi :=
    Real.exp_one_lt_d9.trans ((by norm_num : (2.7182818286:ℝ)<3).trans Real.pi_gt_three)
  simpa only [Real.log_exp] using
    (Real.log_le_log_iff (Real.exp_pos 1) Real.pi_pos).mpr h.le

theorem scalar {D Z : ℝ} (hD : 1<D) (hZ : 1≤Z) :
    Real.sqrt D/(4*c^2*Real.log D*Real.exp (15/8)*slopeScale D) ≤
      complete D (sample D) Z := by
  let t := cut D
  let s := sample D
  let a := Real.log c
  let b := Real.log 2
  let B := Real.sqrt D/(4*c^2*Real.log D)
  let G := Real.Gamma s
  have dp : 0<D := zero_lt_one.trans hD
  have dl : 0<Real.log D := Real.log_pos hD
  have cp : 0<c := mul_pos (by norm_num) Real.pi_pos
  have tpos : 0<t := one_div_pos.mpr (mul_pos (by norm_num) dl)
  have hs : s=1+t := rfl
  have ht : t*Real.log D=1/4 := by
    dsimp [t,cut]
    field_simp [dl.ne'] <;> ring
  have s1 : 1≤s := by linarith only [hs,tpos]
  have sp : 0<s := zero_lt_one.trans_le s1
  have p : 1≤a-b := by
    change 1≤Real.log (2*Real.pi)-Real.log 2
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
    linarith only [log_pi_ge_one]
  have gamma : Real.exp (-b*t)≤G := by
    have e := BitGenusAnalyticStarkScalars.gamma_lower s1
    change Real.exp (-Real.log 2*(s-1))≤G at e
    rwa [show s-1=t by linarith only [hs]] at e
  have gammaSq : Real.exp (-2*b*t)≤G^2 := by
    rw [show -2*b*t=(-b*t)+(-b*t) by ring, Real.exp_add,pow_two]
    exact mul_le_mul gamma gamma (Real.exp_pos _).le (Real.Gamma_pos_of_pos sp).le
  have powD : D^(s/2)=Real.sqrt D*Real.exp (1/8) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos dp,Real.rpow_def_of_pos dp,←Real.exp_add]
    congr 1
    rw [hs]
    linarith only [ht, show Real.log D*((1+t)/2)=Real.log D*(1/2)+(t*Real.log D)/2 by ring]
  have cpow : c^(-2*s)*slopeScale D =
      (c^2)⁻¹*Real.exp (-2*s+2*t*a) := by
    rw [Real.rpow_def_of_pos cp,slopeScale,←Real.exp_add]
    change Real.exp (a*(-2*s)+(-2*s+4*t*a))=(c^2)⁻¹*Real.exp (-2*s+2*t*a)
    have c2 : c^2=Real.exp (2*a) := by
      change c^(2:ℕ)=Real.exp (2*Real.log c)
      rw [←Real.rpow_two c,Real.rpow_def_of_pos cp]
      congr 1
      ring
    rw [c2,←Real.exp_neg,←Real.exp_add]
    congr 1
    rw [hs]
    ring
  have B_eq : B=t*Real.sqrt D*(c^2)⁻¹ := by
    dsimp [B,t,cut]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  have expBound : Real.exp (-(15/8:ℝ)) ≤
      Real.exp (1/8+(-2*s+2*t*a))*G^2 := by
    calc
      _ ≤ Real.exp ((1/8+(-2*s+2*t*a))+(-2*b*t)) := by
        apply Real.exp_le_exp.mpr
        have z := mul_nonneg tpos.le (sub_nonneg.mpr p)
        nlinarith only [hs,z]
      _ = Real.exp (1/8+(-2*s+2*t*a))*Real.exp (-2*b*t) := by rw [Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left gammaSq (Real.exp_pos _).le
  have B0 : 0≤B := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have x0 : 0≤Real.exp (1/8+(-2*s+2*t*a))*G^2 := by positivity
  have sz : 1≤s*Z := by
    calc
      (1:ℝ)=1*1 := by ring
      _ ≤ s*Z := mul_le_mul s1 hZ (by norm_num) sp.le
  have rich : B*Real.exp (-(15/8:ℝ)) ≤ complete D s Z*slopeScale D := by
    calc
      _ ≤ B*(Real.exp (1/8+(-2*s+2*t*a))*G^2) :=
        mul_le_mul_of_nonneg_left expBound B0
      _ ≤ B*(Real.exp (1/8+(-2*s+2*t*a))*G^2)*(s*Z) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left sz (mul_nonneg B0 x0)
      _ = _ := by
        unfold complete
        change _ = s*(s-1)*D^(s/2)*c^(-2*s)*G^2*Z*slopeScale D
        rw [powD,show s-1=t by linarith only [hs],B_eq,Real.exp_add]
        calc
          _ = s*t*(Real.sqrt D*Real.exp (1/8))*G^2*Z*((c^2)⁻¹*Real.exp (-2*s+2*t*a)) := by ring
          _ = _ := by rw [←cpow]; ring
  have qp : 0<slopeScale D := Real.exp_pos _
  have sc : (0:ℝ)<Real.exp (15/8)*slopeScale D := mul_pos (Real.exp_pos _) qp
  have e : Real.exp (-(15/8:ℝ))*Real.exp (15/8)=1 := by
    rw [←Real.exp_add]
    norm_num
  rw [show 4*c^2*Real.log D*Real.exp (15/8)*slopeScale D =
    (4*c^2*Real.log D)*(Real.exp (15/8)*slopeScale D) by ring, ←div_div]
  apply (div_le_iff₀ sc).mpr
  change B≤complete D s Z*(Real.exp (15/8)*slopeScale D)
  calc
    B=B*Real.exp (-(15/8:ℝ))*Real.exp (15/8) := by rw [mul_assoc,e,mul_one]
    _ ≤ (complete D s Z*slopeScale D)*Real.exp (15/8) :=
      mul_le_mul_of_nonneg_right rich (Real.exp_pos _).le
    _ = _ := by ring

/-- The convergent right-half-plane ideal series in its real form. -/
def idealTerm (L : Type*) [Field L] [NumberField L] (s : ℝ)
    (I : {I : Ideal (𝓞 L) // I ≠ ⊥}) : ℝ :=
  (Ideal.absNorm I.val : ℝ)^(-s)

theorem one_le_ideal_series (L : Type*) [Field L] [NumberField L] (s : ℝ)
    (hs : Summable (idealTerm L s)) : 1≤∑' I, idealTerm L s I := by
  classical
  let U : {I : Ideal (𝓞 L) // I ≠ ⊥} := ⟨⊤,top_ne_bot⟩
  have e := Summable.sum_le_tsum ({U} : Finset _) (fun I _ =>
    Real.rpow_nonneg (Nat.cast_nonneg (Ideal.absNorm I.val)) (-s)) hs
  simpa [U,idealTerm,Ideal.absNorm_top,Real.one_rpow] using e

theorem actual {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (R : Regular p a b)
    (converges : Summable (idealTerm (QuarticField p a b) (sample (fullDisc R)))) :
    Real.sqrt (fullDisc R)/
      (4*(2*Real.pi)^2*Real.log (fullDisc R)*Real.exp (15/8)*slopeScale (fullDisc R)) ≤
      complete (fullDisc R) (sample (fullDisc R))
        (∑' I, idealTerm (QuarticField p a b) (sample (fullDisc R)) I) := by
  have hD : (1:ℝ)<fullDisc R := by
    exact_mod_cast (LPPActualIndexData.actual R).deltaK_gt_one
  exact scalar hD (one_le_ideal_series _ _ converges)

end BitGenusAnalyticTestValue

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticTestValue.actual
