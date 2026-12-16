module

public import BitGenusRealZetaMajorant
public import BitGenusAnalyticTestValue
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

/-! Astra 6.2. The real quadratic sample-value estimate of LPP II, Lemma 4.1(e).
The two analytic hypotheses isolate rational xi convexity and real-field xi monotonicity. -/
noncomputable section
namespace BitGenusRealZetaBound

open NumberField LPPActualPicard LPPCMMajorOrder LPPTraceField
open scoped BigOperators Polynomial
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def zetaQ (s : ℝ) : ℝ := (riemannZeta (s:ℂ)).re

theorem zetaQ_eq_series {s : ℝ} (hs : 1<s) :
    zetaQ s = ∑' n : ℕ, (n:ℝ)^(-s) := by
  have h : (riemannZeta (s:ℂ)) = (↑(∑' n : ℕ, (n:ℝ)^(-s)) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa only [Complex.ofReal_re] using hs),
      Complex.ofReal_tsum]
    congr 1
    funext n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,one_div]
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

private theorem zetaQ_nonneg {s : ℝ} (hs : 1<s) : 0≤zetaQ s := by
  rw [zetaQ_eq_series hs]
  exact tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- The pole-cleared rational completion, with its endpoint value. -/
def rationalXi (s : ℝ) : ℝ :=
  if s=1 then 1/2 else s*(s-1)*Real.pi^(-s/2)*(Real.Gamma (s/2)/2)*zetaQ s

/-- The real-axis value of the pole-cleared completion for signature (2,0). -/
def complete (D s Z : ℝ) : ℝ :=
  s*(s-1)*D^(s/2)*Real.pi^(-s)*(Real.Gamma (s/2)/2)^2*Z

def comparisonPoint (D : ℝ) : ℝ := 1+2/Real.log D

theorem rationalXi_one : rationalXi 1=1/2 := by simp [rationalXi]

theorem rationalXi_four : rationalXi 4=Real.pi^2/15 := by
  have z : zetaQ 4=Real.pi^4/90 := by
    unfold zetaQ
    rw [show ((4:ℝ):ℂ)=4 by norm_num,riemannZeta_four]
    rw [show ((Real.pi:ℂ)^4/(90:ℂ)) = ((Real.pi^4/90:ℝ):ℂ) by
      simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat],
      Complex.ofReal_re]
  rw [rationalXi,if_neg (by norm_num : (4:ℝ)≠1),z]
  norm_num only [show (4:ℝ)/2=2 by norm_num,show -(4:ℝ)/2 = -(2:ℝ) by norm_num,
    Real.Gamma_two]
  rw [Real.rpow_neg Real.pi_pos.le,Real.rpow_two]
  field_simp [Real.pi_pos.ne']
  all_goals ring

theorem rationalXi_sq_le (conv : ConvexOn ℝ (Set.Icc (1:ℝ) 4) rationalXi)
    {s : ℝ} (hs : 1<s) (h4 : s≤4) : rationalXi s^2≤s/4 := by
  have h := conv.2 (show (1:ℝ) ∈ Set.Icc 1 4 by norm_num)
    (show (4:ℝ) ∈ Set.Icc 1 4 by norm_num)
    (show 0≤(4-s)/3 by linarith) (show 0≤(s-1)/3 by linarith)
    (show (4-s)/3+(s-1)/3=1 by ring)
  change rationalXi ((4-s)/3*1+(s-1)/3*4)≤
    (4-s)/3*rationalXi 1+(s-1)/3*rationalXi 4 at h
  rw [show (4-s)/3*1+(s-1)/3*4=s by ring,rationalXi_one,rationalXi_four] at h
  have piBound : Real.pi^2/15≤1 := by
    have p : Real.pi≤(7/2:ℝ) := Real.pi_lt_d6.le.trans (by norm_num)
    have upper := mul_le_mul p p Real.pi_pos.le (by norm_num : (0:ℝ)≤7/2)
    rw [pow_two]
    linarith only [upper]
  have H : rationalXi s≤(s+2)/6 := by
    have e := mul_le_mul_of_nonneg_left piBound (show 0≤(s-1)/3 by linarith)
    linarith only [h,e]
  have Q0 : 0≤rationalXi s := by
    rw [rationalXi,if_neg hs.ne']
    have z := zetaQ_nonneg hs
    have G := Real.Gamma_pos_of_pos (show 0<s/2 by linarith)
    have P := Real.rpow_nonneg Real.pi_pos.le (-s/2)
    have S : 0≤s-1 := sub_nonneg.mpr hs.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hs).le S) P)
      (div_nonneg G.le (by norm_num))) z
  calc
    _ ≤ ((s+2)/6)^2 := by
      rw [pow_two,pow_two]
      exact mul_le_mul H H Q0 (by linarith)
    _ ≤ _ := by
      have e := mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr h4)
      nlinarith only [e]

theorem comparisonPoint_gt_one {D : ℝ} (hD : 1<D) : 1<comparisonPoint D :=
  lt_add_of_pos_right 1 (div_pos (by norm_num) (Real.log_pos hD))

theorem comparisonPoint_le_three {D : ℝ} (hD : 3≤D) : comparisonPoint D≤3 := by
  have ep : Real.exp 1 < D :=
    (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286:ℝ)<3)).trans_le hD
  have dp : 0<D := lt_trans (by norm_num) (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hD)
  have hl : 1≤Real.log D := by
    simpa only [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 1) dp).mpr ep.le
  have e : (2:ℝ)/Real.log D≤2 :=
    (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr (by linarith)
  unfold comparisonPoint
  linarith

theorem at_comparison {D Z : ℝ} (hD : 3≤D)
    (h : rationalXi (comparisonPoint D)^2≤comparisonPoint D/4)
    (major : Z≤zetaQ (comparisonPoint D)^2) :
    complete D (comparisonPoint D) Z≤Real.exp 1*Real.log D*Real.sqrt D/8 := by
  let s := comparisonPoint D
  have d1 : 1<D := lt_of_lt_of_le (by norm_num) hD
  have dp : 0<D := zero_lt_one.trans d1
  have dl : 0<Real.log D := Real.log_pos d1
  have s1 : 1<s := comparisonPoint_gt_one d1
  have sp : 0<s := zero_lt_one.trans s1
  have t : 0<s-1 := sub_pos.mpr s1
  have xp : D^(s/2)=Real.sqrt D*Real.exp 1 := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos dp,Real.rpow_def_of_pos dp,←Real.exp_add]
    congr 1
    dsimp [s,comparisonPoint]
    field_simp [dl.ne'] <;> ring
  have qs : (Real.pi^(-s/2))^2=Real.pi^(-s) := by
    rw [Real.rpow_def_of_pos Real.pi_pos,Real.rpow_def_of_pos Real.pi_pos,pow_two,←Real.exp_add]
    congr 1
    ring
  have coef : 0≤s*(s-1)*D^(s/2)*Real.pi^(-s)*(Real.Gamma (s/2)/2)^2 := by
    positivity
  have form : complete D s (zetaQ s^2)=D^(s/2)/(s*(s-1))*rationalXi s^2 := by
    rw [complete,rationalXi,if_neg s1.ne']
    rw [mul_pow,mul_pow,mul_pow,mul_pow,qs]
    field_simp [sp.ne', t.ne']
    all_goals ring
  calc
    _ ≤ complete D s (zetaQ s^2) := mul_le_mul_of_nonneg_left major coef
    _ = _ := form
    _ ≤ D^(s/2)/(s*(s-1))*(s/4) :=
      mul_le_mul_of_nonneg_left h (div_nonneg (Real.rpow_nonneg dp.le _) (mul_pos sp t).le)
    _ = _ := by
      rw [xp,show s-1=2/Real.log D by dsimp [s,comparisonPoint]; ring]
      field_simp [dl.ne',sp.ne']
      all_goals ring

/-- The inverse real quadratic factor at any point up to the comparison point. -/
theorem inverse_bound {D x : ℝ} (hD : 3≤D) (h1 : 1<x) (hx : x≤comparisonPoint D)
    (Z : ℝ → ℝ)
    (h : rationalXi (comparisonPoint D)^2≤comparisonPoint D/4)
    (mono : MonotoneOn (fun s => complete D s (Z s)) (Set.Ioc 1 (comparisonPoint D)))
    (major : Z (comparisonPoint D)≤zetaQ (comparisonPoint D)^2)
    (pos : 0<complete D x (Z x)) :
    8/(Real.exp 1*Real.log D*Real.sqrt D)≤(complete D x (Z x))⁻¹ := by
  have s1 := comparisonPoint_gt_one (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hD)
  have upper := (mono ⟨h1,hx⟩ ⟨s1,le_rfl⟩ hx).trans (at_comparison hD h major)
  have p : 0<Real.exp 1*Real.log D*Real.sqrt D :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.log_pos (lt_of_lt_of_le (by norm_num) hD)))
      (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hD))
  rw [←one_div]
  apply (div_le_div_iff₀ p pos).mpr
  linarith only [upper]

theorem sample_mem {D Dfull : ℝ} (hD : 3≤D) (hle : D≤Dfull) :
    BitGenusAnalyticTestValue.sample Dfull ∈ Set.Ioc 1 (comparisonPoint D) := by
  have d : 1<D := lt_of_lt_of_le (by norm_num) hD
  have f : 1<Dfull := d.trans_le hle
  have ld := Real.log_pos d
  have lf := Real.log_pos f
  have hlog := (Real.log_le_log_iff (zero_lt_one.trans d) (zero_lt_one.trans f)).mpr hle
  constructor
  · exact lt_add_of_pos_right 1 (one_div_pos.mpr (mul_pos (by norm_num) lf))
  · change 1+1/(4*Real.log Dfull)≤1+2/Real.log D
    apply add_le_add_right
    apply (div_le_div_iff₀ (mul_pos (by norm_num) lf) ld).mpr
    linarith only [hlog,lf]

section Actual
variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

def traceComplete (s : ℝ) : ℝ :=
  complete (realDisc a b R.regular) s (BitGenusIdealZeta.value (TraceOrder a b) s)

theorem actual
    (h : rationalXi (comparisonPoint (realDisc a b R.regular))^2≤
      comparisonPoint (realDisc a b R.regular)/4)
    (mono : MonotoneOn (traceComplete R) (Set.Ioc 1 (comparisonPoint (realDisc a b R.regular)))) :
    8/(Real.exp 1*Real.log (realDisc a b R.regular)*Real.sqrt (realDisc a b R.regular))≤
      (traceComplete R (BitGenusAnalyticTestValue.sample (fullDisc R)))⁻¹ := by
  let D := realDisc a b R.regular
  let s := BitGenusAnalyticTestValue.sample (fullDisc R)
  have d2 := NumberField.abs_discr_gt_two (K:=TraceOrder a b) (by rw [finrankTrace]; decide)
  rw [Int.abs_eq_natAbs] at d2
  change 2<(D:ℤ) at d2
  have d3 : 3≤D := by omega
  have d3R : (3:ℝ)≤D := by exact_mod_cast d3
  have d1R : (1:ℝ)<D := lt_of_lt_of_le (by norm_num) d3R
  have dvd : D∣fullDisc R := (dvd_pow_self D (by decide : (2:ℕ)≠0)).trans
    (LPPActualIndexData.relativeDiscriminant R)
  have dle := Nat.le_of_dvd (Nat.zero_lt_of_lt (LPPActualIndexData.actual R).deltaK_gt_one) dvd
  have mem : s∈ Set.Ioc 1 (comparisonPoint D) := sample_mem d3R (by exact_mod_cast dle)
  have major := BitGenusRealZetaMajorant.quadratic (TraceOrder a b) (finrankTrace a b)
    (comparisonPoint_gt_one d1R)
  rw [←zetaQ_eq_series (comparisonPoint_gt_one d1R)] at major
  have z : 1≤BitGenusIdealZeta.value (TraceOrder a b) s :=
    BitGenusAnalyticTestValue.one_le_ideal_series _ _ (BitGenusIdealZeta.summable _ mem.1)
  have pos : 0<traceComplete R s := by
    change 0<complete (D:ℝ) s (BitGenusIdealZeta.value (TraceOrder a b) s)
    unfold complete
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (zero_lt_one.trans mem.1) (sub_pos.mpr mem.1))
      (Real.rpow_pos_of_pos (zero_lt_one.trans d1R) _)) (Real.rpow_pos_of_pos Real.pi_pos _))
      (pow_pos (div_pos (Real.Gamma_pos_of_pos (by linarith only [mem.1])) (by norm_num)) _))
      (zero_lt_one.trans_le z)
  exact inverse_bound d3R mem.1 mem.2 _ h mono major pos

end Actual

end BitGenusRealZetaBound

set_option linter.hashCommand false in
#print axioms BitGenusRealZetaBound.actual
