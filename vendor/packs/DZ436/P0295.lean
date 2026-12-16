-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0296
public import DZ436.P0287
public import DZ436.P0254
public import DZ436.P0279
public import DZ436.P0249
public import DZ436.P0262
public import DZ436.P0294
public import DZ436.P0278
public import DZ436.P0282
public import DZ436.P0288

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.DoubleCocycleAndBetaArithmetic
section






namespace DedekindZetaZeroFree.KPActualFullKernelArithmetic

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneLiftedRegulatedDiagonalAlgebra

noncomputable section

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]

private lemma BoneL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 a
private lemma BoneR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a
private lemma BnegR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a (-1) = 1 :=
  (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.2.1

private lemma BnegL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) (-1) a = 1 := by
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1, BnegR]
  simp
private lemma Bnegleft (a b : (LocalField F q)ˣ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (-a) b = KPHilbert.B3 F ζ hζ (Sum.inr q) a b := by
  rw [show -a = (-1) * a by simp, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1, BnegL, one_mul]

theorem steinberg_shifted_cube (c y : (LocalField F q)ˣ)
    (hD : (y : LocalField F q)^3 + (c : LocalField F q) ≠ 0) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) c
      (Units.mk0 ((y : LocalField F q)^3 + (c : LocalField F q)) hD) = 1 := by
  let D : (LocalField F q)ˣ := Units.mk0 ((y : LocalField F q)^3 + (c : LocalField F q)) hD
  let BL (d : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun x => KPHilbert.B3 F ζ hζ (Sum.inr q) x d
      map_one' := BoneL F ζ hζ q d
      map_mul' := fun x y => (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 x y d }
  let BR (d : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) d
      map_one' := BoneR F ζ hζ q d
      map_mul' := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 d }
  have hs := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.1
    (-(y^3)/c) (D/c) (by simp [D]; field_simp; ring)
  change BL (D/c) (-(y^3)/c) = 1 at hs
  rw [map_div] at hs
  have hn : BL (D/c) (-(y^3)) = 1 := by
    change KPHilbert.B3 F ζ hζ (Sum.inr q) (-(y^3)) (D/c) = 1
    rw [Bnegleft]; exact (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1 _ _ |>.1
  rw [hn, one_div, inv_eq_one] at hs
  change BR c (D/c) = 1 at hs
  rw [map_div] at hs
  have hh : BR c c = 1 := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 c |>.1
  simpa [hh, BR, D] using hs

end
end DedekindZetaZeroFree.KPActualFullKernelArithmetic

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.RegulatedDiagonalKernel
section















section

namespace DedekindZetaZeroFree.KPRankOneRegulatedDiagonalKernel

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShells KPRankOneReverseRegulatorSpecialization
open KPRankOneLiftedRegulatedDiagonalAlgebra

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

def jointRationalDomain : Set (ℂ × ℂ) :=
  {p | (residueCardinality (LocalField F q) : ℝ)⁻¹ < ‖p.2‖ ∧
    ‖p.2‖ < 1 ∧ ‖p.2‖ ^ 3 < ‖t F q p.1‖ ∧ ‖t F q p.1‖ < 1}

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in

theorem jointRationalDomain_open_connected_nonempty :
    IsOpen (jointRationalDomain F q) ∧
      IsPreconnected (jointRationalDomain F q) ∧
      (jointRationalDomain F q).Nonempty := by
  let c : ℝ := residueCardinality (LocalField F q)
  have hc : 1 < c := by
    change (1 : ℝ) < (residueCardinality (LocalField F q) : ℝ)
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation (LocalField F q)))))
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  let l := Real.log c
  have hl : 0 < l := Real.log_pos hc
  let E : ℂ × ℂ → ℂ × ℂ := fun z => (Complex.exp z.1, Complex.exp z.2)
  let S : Set (ℂ × ℂ) := {z | -l < z.2.re ∧ z.2.re < 0 ∧ 3*z.2.re < 6*z.1.re-l ∧ 6*z.1.re-l < 0}
  have hn (z : ℂ) : ‖t F q (Complex.exp z)‖ = Real.exp (6*z.re-l) := by
    simp only [t, norm_mul, norm_inv, norm_pow, Complex.norm_exp]
    rw [show ‖(residueCardinality (LocalField F q) : ℂ)‖ = c by simp [c]]
    rw [← Real.exp_log hc0, ← Real.exp_neg, ← Real.exp_nat_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  have hE (z : ℂ × ℂ) : E z ∈ jointRationalDomain F q ↔ z ∈ S := by
    change c⁻¹ < ‖Complex.exp z.2‖ ∧ ‖Complex.exp z.2‖ < 1 ∧ ‖Complex.exp z.2‖^3 < ‖t F q (Complex.exp z.1)‖ ∧ ‖t F q (Complex.exp z.1)‖ < 1 ↔ _
    rw [Complex.norm_exp, hn, ← Real.exp_log hc0, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_zero]
    simp only [Real.exp_lt_exp]
    rfl
  have hD : jointRationalDomain F q = E '' S := by
    apply Set.Subset.antisymm
    · intro p hp
      have hQ : p.2 ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hc0) hp.1)
      have ht : t F q p.1 ≠ 0 := norm_pos_iff.mp (lt_trans (pow_pos (norm_pos_iff.mpr hQ) 3) hp.2.2.1)
      have hr : p.1 ≠ 0 := by intro hz; simp [hz, t] at ht
      have he : E (Complex.log p.1, Complex.log p.2) = p := by simp [E, Complex.exp_log hr, Complex.exp_log hQ]
      exact ⟨_, (hE _).mp (he.symm ▸ hp), he⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hE z).mpr hz
  have hs : Convex ℝ S := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    change -l < (a • x.2 + b • y.2).re ∧ (a • x.2 + b • y.2).re < 0 ∧ 3*(a • x.2 + b • y.2).re < 6*(a • x.1 + b • y.1).re-l ∧ 6*(a • x.1 + b • y.1).re-l < 0
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    change -l < a*x.2.re+b*y.2.re ∧ a*x.2.re+b*y.2.re < 0 ∧ 3*(a*x.2.re+b*y.2.re) < 6*(a*x.1.re+b*y.1.re)-l ∧ 6*(a*x.1.re+b*y.1.re)-l < 0
    rcases hx with ⟨hx1,hx2,hx3,hx4⟩
    rcases hy with ⟨hy1,hy2,hy3,hy4⟩
    constructor
    · nlinarith [mul_pos ha (sub_pos.mpr hx1), mul_pos hb (sub_pos.mpr hy1)]
    constructor
    · nlinarith [mul_pos ha (neg_pos.mpr hx2), mul_pos hb (neg_pos.mpr hy2)]
    constructor
    · nlinarith [mul_pos ha (sub_pos.mpr hx3), mul_pos hb (sub_pos.mpr hy3)]
    · nlinarith [mul_pos ha (neg_pos.mpr hx4), mul_pos hb (neg_pos.mpr hy4)]
  have hSn : S.Nonempty := by
    refine ⟨(0, (-l/2 : ℝ)), ?_⟩
    change -l < -l/2 ∧ -l/2 < 0 ∧ 3*(-l/2) < 6*0-l ∧ 6*0-l < 0
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous (fun z : ℂ × ℂ => t F q z.1) := continuous_const.mul (continuous_fst.pow 6)
    exact (isOpen_lt continuous_const continuous_snd.norm).inter ((isOpen_lt continuous_snd.norm continuous_const).inter ((isOpen_lt (continuous_snd.norm.pow 3) hcont.norm).inter (isOpen_lt hcont.norm continuous_const)))
  · rw [hD]
    exact hs.isPreconnected.image E ((Complex.continuous_exp.comp continuous_fst).prodMk (Complex.continuous_exp.comp continuous_snd)).continuousOn
  · rw [hD]
    exact hSn.image E

theorem cone_iff_jointRationalDomain (r t₀ : ℂˣ)
    (ht₀ : (t₀ : ℂ) = t F q (r : ℂ)) (lam : ℂ) :
    KPJointRegulator.cone (LocalField F q) t₀ lam ↔
      ((r : ℂ), Q F q lam) ∈ jointRationalDomain F q := by
  have hres : KPCubicUnitIndices.residueCard (LocalField F q) = residueCardinality (LocalField F q) := rfl
  have hq1 : 1 < (residueCardinality (LocalField F q) : ℝ) := by
    rw [← hres]
    exact_mod_cast (lt_of_lt_of_le (by norm_num)
      (KPCubicUnitIndices.two_le_residueCard (LocalField F q)))
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := lt_trans one_pos hq1
  have lt_iff : ∀ a b : ℝ,
      (residueCardinality (LocalField F q) : ℝ).rpow a
        < (residueCardinality (LocalField F q) : ℝ).rpow b ↔ a < b := by
    intro a b
    change (residueCardinality (LocalField F q) : ℝ) ^ a
      < (residueCardinality (LocalField F q) : ℝ) ^ b ↔ a < b
    exact Real.rpow_lt_rpow_left_iff hq1
  have hneg1 : (residueCardinality (LocalField F q) : ℝ)⁻¹
      = (residueCardinality (LocalField F q) : ℝ).rpow (-1) := by
    change (residueCardinality (LocalField F q) : ℝ)⁻¹
      = (residueCardinality (LocalField F q) : ℝ) ^ (-1 : ℝ)
    exact (Real.rpow_neg_one _).symm
  have hz0 : (1 : ℝ) = (residueCardinality (LocalField F q) : ℝ).rpow 0 := by
    change (1 : ℝ) = (residueCardinality (LocalField F q) : ℝ) ^ (0 : ℝ)
    exact (Real.rpow_zero _).symm
  have hQ : ‖Q F q lam‖ = (residueCardinality (LocalField F q) : ℝ).rpow (-lam.re) := by
    unfold Q
    rw [Complex.norm_exp]
    have hre : (-lam * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)).re
        = -lam.re * Real.log (residueCardinality (LocalField F q) : ℝ) := by
      rw [Complex.mul_re]
      simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    rw [hre]
    change Real.exp (-lam.re * Real.log (residueCardinality (LocalField F q) : ℝ))
      = (residueCardinality (LocalField F q) : ℝ) ^ (-lam.re)
    rw [Real.rpow_def_of_pos hq]
    ring_nf
  have hQ3' : ((residueCardinality (LocalField F q) : ℝ).rpow (-lam.re)) ^ 3
      = (residueCardinality (LocalField F q) : ℝ).rpow (-3 * lam.re) := by
    have hcast : ((residueCardinality (LocalField F q) : ℝ).rpow (-lam.re)) ^ 3
        = ((residueCardinality (LocalField F q) : ℝ).rpow (-lam.re)).rpow (3 : ℝ) := by
      change ((residueCardinality (LocalField F q) : ℝ).rpow (-lam.re)) ^ 3
        = ((residueCardinality (LocalField F q) : ℝ).rpow (-lam.re)) ^ (3 : ℝ)
      exact (Real.rpow_natCast _ 3).symm
    rw [hcast]
    have hmul : ((residueCardinality (LocalField F q) : ℝ).rpow (-lam.re)).rpow (3 : ℝ)
        = (residueCardinality (LocalField F q) : ℝ).rpow (-lam.re * 3) := by
      change ((residueCardinality (LocalField F q) : ℝ) ^ (-lam.re)) ^ (3 : ℝ)
        = (residueCardinality (LocalField F q) : ℝ) ^ (-lam.re * 3)
      rw [← Real.rpow_mul (le_of_lt hq)]
    rw [hmul]
    congr 1
    ring
  have ht : ‖t F q (r : ℂ)‖ = ‖(t₀ : ℂ)‖ := by rw [ht₀]
  unfold KPJointRegulator.cone jointRationalDomain
  simp only [Set.mem_setOf_eq, hQ, hQ3', ht, hres]
  constructor
  · rintro ⟨h0, h1, hlo, hhi⟩
    refine ⟨?_, ?_, hlo, hhi⟩
    · rw [hneg1]; exact (lt_iff _ _).mpr (by linarith)
    · rw [hz0]; exact (lt_iff _ _).mpr (by linarith)
  · rintro ⟨hlo, hhi, htlo, hthi⟩
    refine ⟨?_, ?_, htlo, hthi⟩
    · have h : (residueCardinality (LocalField F q) : ℝ).rpow (-lam.re)
          < (residueCardinality (LocalField F q) : ℝ).rpow 0 := by
        simpa only [hz0] using hhi
      have := (lt_iff _ _).mp h
      linarith
    · have h : (residueCardinality (LocalField F q) : ℝ).rpow (-1)
          < (residueCardinality (LocalField F q) : ℝ).rpow (-lam.re) := by
        simpa only [hneg1] using hlo
      have := (lt_iff _ _).mp h
      linarith

end

end DedekindZetaZeroFree.KPRankOneRegulatedDiagonalKernel

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.DoubleCoefficientRestriction
section







namespace DedekindZetaZeroFree.KPActualResidueSources
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShells KPRankOneReverseRegulatorSpecialization KPActualScalarBinding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg) [DecidableEq S.D]
 def Good {K L : Type} [Field K] [Field L] (f : K →+* L) (a : L) (x : RatFunc K) (b : L) : Prop :=
  Polynomial.eval₂ f a x.denom ≠ 0 ∧ RatFunc.eval f a x = b
variable {K L : Type} [Field K] [Field L] {f : K →+* L} {a : L}
private lemma good_C (c : K) : Good f a (RatFunc.C c) (f c) := by
  simp [Good]
private lemma good_X : Good f a (RatFunc.X : RatFunc K) a := by
  simp [Good]
private lemma good_mul {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x*y) (b*c) := by
  refine ⟨?_, by rw [RatFunc.eval_mul f a hx.1 hy.1, hx.2, hy.2]⟩
  intro h
  have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_mul_dvd x y) h
  rw [Polynomial.eval₂_mul] at h'
  exact (mul_ne_zero hx.1 hy.1) h'
private lemma good_add {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x+y) (b+c) := by
  refine ⟨?_, by rw [RatFunc.eval_add f a hx.1 hy.1, hx.2, hy.2]⟩
  intro h
  have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_add_dvd x y) h
  rw [Polynomial.eval₂_mul] at h'
  exact (mul_ne_zero hx.1 hy.1) h'
private lemma good_neg {x : RatFunc K} {b : L} (hx : Good f a x b) : Good f a (-x) (-b) := by
  simpa using good_mul (good_C (f := f) (a := a) (-1)) hx
private lemma good_sub {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x-y) (b-c) := by
  simpa [sub_eq_add_neg] using good_add hx (good_neg hy)
private lemma good_one : Good f a (1 : RatFunc K) 1 := by
  simpa using good_C (f := f) (a := a) 1
private lemma good_zero : Good f a (0 : RatFunc K) 0 := by
  simpa using good_C (f := f) (a := a) 0
private lemma good_inv {x : RatFunc K} {b : L} (hx : Good f a x b) (hb : b ≠ 0) :
    Good f a x⁻¹ b⁻¹ := by
  have hnum : Polynomial.eval₂ f a x.num ≠ 0 := by
    intro h
    have : b = 0 := by rw [← hx.2, RatFunc.eval, h, zero_div]
    exact hb this
  have hxn : x ≠ 0 := by
    intro h; subst x; simpa using hnum
  have hi : Polynomial.eval₂ f a x⁻¹.denom ≠ 0 := by
    intro h
    exact hnum (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_inv_dvd x) h)
  refine ⟨hi, ?_⟩
  have hm := good_mul hx (show Good f a x⁻¹ (RatFunc.eval f a x⁻¹) from ⟨hi, rfl⟩)
  have he : b * RatFunc.eval f a x⁻¹ = 1 := by
    rw [← hm.2, mul_inv_cancel₀ hxn, RatFunc.eval_one]
  apply (mul_left_cancel₀ hb)
  rw [he, mul_inv_cancel₀ hb]
private lemma good_div {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) (hc : c ≠ 0) :
    Good f a (x/y) (b/c) := by
  simpa [div_eq_mul_inv] using good_mul hx (good_inv hy hc)
private lemma good_pow {x : RatFunc K} {b : L} (hx : Good f a x b) (n : ℕ) :
    Good f a (x^n) (b^n) := by
  induction n with
  | zero => simpa using (good_one (f := f) (a := a))
  | succ n hn => simpa [pow_succ] using good_mul hn hx
private lemma good_zpow {x : RatFunc K} {b : L} (hx : Good f a x b) (hb : b ≠ 0) (n : ℤ) :
    Good f a (x^n) (b^n) := by
  cases n with
  | ofNat n => simpa using good_pow hx n
  | negSucc n => simpa [zpow_negSucc] using good_inv (good_pow hx (n+1)) (pow_ne_zero _ hb)
private lemma good_sum {ι : Type*} (s : Finset ι) (x : ι → RatFunc K) (b : ι → L)
    (h : ∀ i ∈ s, Good f a (x i) (b i)) : Good f a (∑ i ∈ s, x i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (good_zero (f := f) (a := a))
  | @insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    exact good_add (h i (Finset.mem_insert_self _ _)) (hs fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem good_restriction (p : ShellNumerator) (r : ℂˣ)
    (hd : shellDenominator F q (r : ℂ) 1 ≠ 0) :
    Good (RingHom.id ℂ) (r : ℂ) (restrictionAtOne F q p)
      (evaluateNumerator p r 1 / shellDenominator F q r 1) := by
  have hq : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (ValuativeRel.valuation (LocalField F q)).integer)).ne'
  have ht : t F q (r : ℂ) ≠ 0 := mul_ne_zero (inv_ne_zero hq) (pow_ne_zero _ r.ne_zero)
  have hn : Good (RingHom.id ℂ) (r : ℂ)
      (p.sum (fun ij c => RatFunc.C c * (RatFunc.X : Rr)^ij.1))
      (evaluateNumerator p r 1) := by
    classical
    simp only [evaluateNumerator, one_zpow, mul_one, Finsupp.sum]
    apply good_sum
    intro ij hij
    exact good_mul (good_C _) (good_zpow good_X r.ne_zero _)
  have hT : Good (RingHom.id ℂ) (r : ℂ)
      (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)
      (t F q (r : ℂ)) := good_mul (good_C _) (good_pow good_X _)
  have hD := good_mul (good_mul (good_sub good_one hT)
    (good_sub good_one (good_inv hT ht)))
    (good_sub good_one (good_C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ))))
  rw [restrictionAtOne_eq]
  simpa only [shellDenominator, one_pow, one_zpow, mul_one, RingHom.id_apply] using good_div hn hD (by simpa only [shellDenominator, one_pow, one_zpow, mul_one, RingHom.id_apply] using hd)

private theorem actual_own_chamber_composition
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (p : KPExceptionalRaw.actualTorus F ζ hζ q → ShellNumerator)
    (hp : IsShellExpansion F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ p)
    (r : ℂˣ) (hr : IsRegular F q r) (ht : 1 < ‖t F q (r : ℂ)‖) (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    Integrable (fun x : LocalField F q =>
      ((forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r).val
        (kernelW (LocalField F q) S.borel .minus * nLift F ζ hζ q x *
          openCoordinate F ζ hζ q 0)).val h) μ ∧
    H F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r 0 h =
      centerIntegralCoordinate F ζ hζ q S.heisenberg S.borel μ .minus (additiveParameter F q r)
        (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r)
        (openCoordinate F ζ hζ q 0) h ∧
    centerIntegralCoordinate F ζ hζ q S.heisenberg S.borel μ .minus (additiveParameter F q r)
        (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r)
        (openCoordinate F ζ hζ q 0) h =
      actualDoubleCoefficient F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r h ∧
    RatFunc.eval (RingHom.id ℂ) (r : ℂ) (restrictionAtOne F q (p h)) =
      actualDoubleCoefficient F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r h := by
  have hc : ConvergenceRegion F q r 0 := by
    constructor
    · norm_num
    · convert ht using 1 <;> norm_num
  have hz : convergenceHalfPlane .minus (additiveParameter F q r) := by
    apply (convergence_iff_geometric (LocalField F q) .minus _).mpr
    simp only [reduceCtorEq, if_false, KPRankOneRootParameter.t,
      root_parameter_additiveParameter, norm_inv]
    change ‖t F q (r : ℂ)‖⁻¹ < 1
    exact (inv_lt_one₀ (lt_trans zero_lt_one ht)).mpr ht
  let f := forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r
  obtain ⟨hi, he⟩ := J.integral_eq .minus (additiveParameter F q r) hz f
    (openCoordinate F ζ hζ q 0) h
  have hb : ∀ v : (LocalField F q)ˣ,
      (f.val (kernelW (LocalField F q) S.borel .minus * nLift F ζ hζ q
        (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) * openCoordinate F ζ hζ q 0)).val h =
      (KPCubicHaar.abs (LocalField F q) (v : LocalField F q) : ℂ) *
        reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r 0 h v := by
    intro v
    have hb := congrArg (fun V : CenterModule S.heisenberg => V.val h)
      (actual_reverse_chart F ζ hζ q S P r f v)
    have ha : localAbs (LocalField F q) v =
        KPCubicHaar.abs (LocalField F q) (v : LocalField F q) := by
      simp only [localAbs, KPCubicHaar.abs, if_neg v.ne_zero, Real.rpow_intCast]
      rfl
    simpa only [kernelW, (S.openCell P).weyl_eq, reverseIntegrand,
      S.openCell_ordinary P, normPower, zero_mul, Complex.exp_zero, mul_one, ha,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, f,
      KPRankOneReverseRegulatorShellsRaw.reverseRoot, reverseRoot,
      KPRankOneReverseRegulatorShellsRaw.additiveParameter, additiveParameter]
      using hb
  have hint := KPRankOneBruhatKernelTransport.inverse_substitution (LocalField F q) μ
    (fun x => (f.val (kernelW (LocalField F q) S.borel .minus * nLift F ζ hζ q x *
      openCoordinate F ζ hζ q 0)).val h)
    (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r 0 h) hi hb
  have hH : H F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r 0 h =
      centerIntegralCoordinate F ζ hζ q S.heisenberg S.borel μ .minus (additiveParameter F q r) f
        (openCoordinate F ζ hζ q 0) h := hint.2.symm
  have hval : RatFunc.eval (RingHom.id ℂ) (r : ℂ) (restrictionAtOne F q (p h)) =
      H F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r 0 h := by
    have hd := shellDenominator_ne_zero F q r hr 0 hc
    simp only [Q, neg_zero, zero_mul, Complex.exp_zero] at hd
    have hp' := hp r hr 0 hc h
    simp only [Q, neg_zero, zero_mul, Complex.exp_zero] at hp'
    exact (good_restriction F q (p h) r hd).2.trans hp'.symm
  exact ⟨hi, hH, he.symm, hval.trans (hH.trans he.symm)⟩

private theorem exterior_infinite (a : ℂ) (ha : a ≠ 0) :
    {z : ℂ | 1 < ‖a * z ^ 6‖}.Infinite := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((2 : ℂ) / a) (by decide : 0 < 6)
  have hm : a * z ^ 6 = 2 := by rw [hz]; field_simp
  have ho : IsOpen {z : ℂ | 1 < ‖a * z ^ 6‖} :=
    isOpen_lt continuous_const ((continuous_const.mul (continuous_id.pow 6)).norm)
  apply infinite_of_mem_nhds z
  apply ho.mem_nhds
  change 1 < ‖a * z ^ 6‖
  rw [hm, Complex.norm_ofNat]
  norm_num

private theorem ratfunc_eq_of_infinite (R S : RatFunc ℂ)
    (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ z ∈ s, Polynomial.eval z R.denom ≠ 0 ∧ Polynomial.eval z S.denom ≠ 0 ∧
      RatFunc.eval (RingHom.id ℂ) z R = RatFunc.eval (RingHom.id ℂ) z S) : R = S := by
  have hp : R.num * S.denom = S.num * R.denom := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hs.mono
    intro z hz
    obtain ⟨hr, hs, he⟩ := h z hz
    simp only [RatFunc.eval, Polynomial.eval₂_id] at he
    simpa only [Set.mem_setOf_eq, Polynomial.eval_mul] using (div_eq_div_iff hr hs).mp he
  exact (RatFunc.num_mul_eq_mul_denom_iff (RatFunc.denom_ne_zero S)).mp hp |>.trans
    (RatFunc.num_div_denom S)

private theorem actual_rational_coefficient_restriction
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (p : KPExceptionalRaw.actualTorus F ζ hζ q → ShellNumerator)
    (hp : IsShellExpansion F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ p)
    (h : KPExceptionalRaw.actualTorus F ζ hζ q) (R : Rr)
    (hR : ∀ (r : ℂˣ), IsRegular F q r → 1 < ‖t F q (r : ℂ)‖ →
      Polynomial.eval (r : ℂ) (RatFunc.denom R) ≠ 0 →
      RatFunc.eval (RingHom.id ℂ) (r : ℂ) R =
        actualDoubleCoefficient F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r h) :
    R = restrictionAtOne F q (p h) := by
  classical
  let Rone := restrictionAtOne F q (p h)
  have hq : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (ValuativeRel.valuation (LocalField F q)).integer)).ne'
  have hinf : {z : ℂ | 1 < ‖t F q z‖}.Infinite :=
    exterior_infinite _ (inv_ne_zero hq)
  let poles : Set ℂ := {z | Polynomial.eval z R.denom = 0} ∪
    {z | Polynomial.eval z Rone.denom = 0}
  have hfinite : poles.Finite :=
    (Polynomial.finite_setOf_isRoot (RatFunc.denom_ne_zero R)).union
      (Polynomial.finite_setOf_isRoot (RatFunc.denom_ne_zero Rone))
  apply ratfunc_eq_of_infinite R Rone _ (hinf.diff hfinite)
  intro z hz
  obtain ⟨ht, hpole⟩ := hz
  change 1 < ‖t F q z‖ at ht
  have hRden : Polynomial.eval z R.denom ≠ 0 := fun he => hpole (Or.inl he)
  have hSden : Polynomial.eval z Rone.denom ≠ 0 := fun he => hpole (Or.inr he)
  have hz0 : z ≠ 0 := by
    intro he
    simp [he, t] at ht
    exact (not_lt_of_ge zero_le_one ht)
  let r : ℂˣ := Units.mk0 z hz0
  have hr : IsRegular F q r := by
    intro he
    have he' : t F q z = 1 := by
      change 1 - t F q z = 0 at he
      exact (sub_eq_zero.mp he).symm
    rw [he'] at ht
    norm_num at ht
  refine ⟨hRden, hSden, ?_⟩
  have heR := hR r hr ht hRden
  have heS := (actual_own_chamber_composition F ζ hζ q S P I μ J
    rep hrep d φ hφ hcφ p hp r hr ht h).2.2.2
  exact heR.trans heS.symm

set_option backward.isDefEq.respectTransparency false in
private theorem exists_rational_double
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    ∃ R : RatFunc ℂ, ∀ r : ℂˣ, IsRegular F q r →
      Good (RingHom.id ℂ) (r : ℂ) R
        (actualDoubleCoefficient F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r h) := by
  classical
  obtain ⟨L, hL, ψ, hψ⟩ :=
    KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps.compact_profile_uniform_laurent
      F ζ hζ q S.heisenberg S.borel P I (S.openCell P) rep hrep d φ hφ hcφ
  obtain ⟨pp, hpp, _⟩ := J.numerators L hL .plus
  obtain ⟨pm, hpm, _⟩ := J.numerators L hL .minus
  let g := openCoordinate F ζ hζ q 0
  let b := I.borelPart g
  let m : ℤ := -KPRankOneReverseRegulatorShellsRaw.valuationIndex F q (S.borel.coordinate (S.borel.retract b))
  let c (j i n : ℤ) : ℂ :=
    (centerTorus F ζ hζ q S.heisenberg S.borel .plus (S.borel.retract b)
      (((pm j) ((pp i) (ψ n))).val.val (I.compactPart g))).val h
  let N : RatFunc ℂ := ∑ j ∈ pm.support, ∑ i ∈ pp.support, ∑ n ∈ ψ.support,
    RatFunc.C (c j i n) * (RatFunc.X : RatFunc ℂ)^(-j) * RatFunc.X^i * RatFunc.X^n
  let U : RatFunc ℂ := RatFunc.C ((residueCardinality (LocalField F q) : ℂ)⁻¹) * RatFunc.X^6
  let R : RatFunc ℂ := (RatFunc.C (deltaHalf S.borel b) * RatFunc.X^m * N) / ((1-U)*(1-U⁻¹))
  refine ⟨R, ?_⟩
  intro r hr
  let a := additiveParameter F q r
  have hdplus : denominator (LocalField F q) .plus a = 1 - t F q (r : ℂ) := by
    simp only [denominator, if_true, KPRankOneRootParameter.t, a, root_parameter_additiveParameter, t]
  have hdminus : denominator (LocalField F q) .minus a = 1 - (t F q (r : ℂ))⁻¹ := by
    simp only [denominator, reduceCtorEq, if_false, a, root_parameter_additiveParameter, t,
      mul_inv_rev, inv_inv, inv_pow]
    ring
  have hq : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (ValuativeRel.valuation (LocalField F q)).integer)).ne'
  have ht : t F q (r : ℂ) ≠ 0 := mul_ne_zero (inv_ne_zero hq) (pow_ne_zero _ r.ne_zero)
  have hdm : 1 - (t F q (r : ℂ))⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply hr
    exact sub_eq_zero.mpr (inv_eq_one.mp he.symm).symm
  have hactual : actualDoubleCoefficient F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r h =
      deltaHalf S.borel b * (r : ℂ)^m *
        (∑ j ∈ pm.support, ∑ i ∈ pp.support, ∑ n ∈ ψ.support,
          c j i n * (r : ℂ)^(-j) * (r : ℂ)^i * (r : ℂ)^n) /
          ((1 - t F q (r : ℂ)) * (1 - (t F q (r : ℂ))⁻¹)) := by
    have hsplus := J.shell_eq L .plus pp hpp a (hdplus ▸ hr) (ψ.sum (fun n f => (r : ℂ)^n • f))
    have hsminus := J.shell_eq L .minus pm hpm a (hdminus ▸ hdm)
      (centerContinuedLevel F ζ hζ q S.heisenberg S.borel I L .plus pp a (ψ.sum (fun n f => (r : ℂ)^n • f)))
    have hin : actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P) rep hrep d φ hφ hcφ r =
        centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I .plus a (ψ.sum (fun n f => (r : ℂ)^n • f)).val := hψ r
    change J.op .plus a (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I .plus a
      (ψ.sum (fun n f => (r : ℂ)^n • f)).val) =
      centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I .minus (-a)
        (centerContinuedLevel F ζ hζ q S.heisenberg S.borel I L .plus pp a
          (ψ.sum (fun n f => (r : ℂ)^n • f))).val at hsplus
    rw [← hin] at hsplus
    have hcomp := (congrArg (J.op .minus a) hsplus).trans hsminus
    change J.op .minus a (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r) = _ at hcomp
    have hcval := congrArg (fun f => (f.val g).val h) hcomp
    change actualDoubleCoefficient F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r h = _ at hcval
    rw [hcval]
    with_unfolding_all simp only [targetParameter, sourceParameter, targetSign, sourceSign, id_eq,
      show Sign.minus ≠ Sign.plus from by decide, ite_false, neg_neg]
    have heplus : (evaluationUnit (LocalField F q) .plus a : ℂ) = (r : ℂ) := by
      simp [evaluationUnit, a, KPRankOneRootParameter.rUnit, root_parameter_additiveParameter]
    have heminus : (evaluationUnit (LocalField F q) .minus a : ℂ) = (r : ℂ)⁻¹ := by
      simp [evaluationUnit, a, KPRankOneRootParameter.rUnit, root_parameter_additiveParameter]
    have hnorm : normPower (LocalField F q) (S.borel.coordinate (S.borel.retract b)) a = (r : ℂ)^m := by
      have hn := KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps.reverse_compact_normPower_root
        F q (S.borel.coordinate (S.borel.retract b)) r
      have he : normPower (LocalField F q) (S.borel.coordinate (S.borel.retract b)) a =
          (normPower (LocalField F q) (S.borel.coordinate (S.borel.retract b)) (-a))⁻¹ := by
        simp only [normPower, neg_mul, Complex.exp_neg, inv_inv]
      exact he.trans ((congrArg Inv.inv hn).trans (by simp only [m, zpow_neg]))
    change (centerInducingAction F ζ hζ q S.heisenberg S.borel .plus (targetParameter .minus a) b
      (((centerContinuedLevel F ζ hζ q S.heisenberg S.borel I L .minus pm a)
        ((centerContinuedLevel F ζ hζ q S.heisenberg S.borel I L .plus pp a)
          (ψ.sum (fun n f => (r : ℂ)^n • f)))).val.val (I.compactPart g))).val h = _
    change ((deltaHalf S.borel b * normPower (LocalField F q) (S.borel.coordinate (S.borel.retract b))
      (targetParameter .minus a)) • centerTorus F ζ hζ q S.heisenberg S.borel .plus (S.borel.retract b)
      (((centerContinuedLevel F ζ hζ q S.heisenberg S.borel I L .minus pm a)
        ((centerContinuedLevel F ζ hζ q S.heisenberg S.borel I L .plus pp a)
          (ψ.sum (fun n f => (r : ℂ)^n • f)))).val.val (I.compactPart g))).val h = _
    have htpar : targetParameter .minus a = a := by simp [targetParameter, sourceParameter]
    rw [htpar, hnorm]
    simp only [centerContinuedLevel, centerEvaluate, Finsupp.sum, hdplus, hdminus,
      heplus, heminus, LinearMap.smul_apply, LinearMap.sum_apply,
      Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
      map_smul, map_sum, smul_eq_mul, inv_zpow, ← zpow_neg]
    simp only [c, Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv, mul_inv_rev]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro n hn
    ring
  have hU : Good (RingHom.id ℂ) (r : ℂ) U (t F q (r : ℂ)) :=
    good_mul (good_C _) (good_pow good_X _)
  have hN : Good (RingHom.id ℂ) (r : ℂ) N
      (∑ j ∈ pm.support, ∑ i ∈ pp.support, ∑ n ∈ ψ.support,
        c j i n * (r : ℂ)^(-j) * (r : ℂ)^i * (r : ℂ)^n) := by
    apply good_sum
    intro j hj
    apply good_sum
    intro i hi
    apply good_sum
    intro n hn
    exact good_mul (good_mul (good_mul (good_C _) (good_zpow good_X r.ne_zero _))
      (good_zpow good_X r.ne_zero _)) (good_zpow good_X r.ne_zero _)
  have hR := good_div (good_mul (good_mul (good_C (deltaHalf S.borel b))
    (good_zpow good_X r.ne_zero m)) hN)
    (good_mul (good_sub good_one hU) (good_sub good_one (good_inv hU ht))) (mul_ne_zero hr hdm)
  exact ⟨hR.1, hR.2.trans hactual.symm⟩

theorem actual_restriction_eq_double_coefficient
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (p : KPExceptionalRaw.actualTorus F ζ hζ q → ShellNumerator)
    (hp : IsShellExpansion F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ p)
    (r : ℂˣ) (hr : IsRegular F q r) (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    Polynomial.eval (r : ℂ) (RatFunc.denom (restrictionAtOne F q (p h))) ≠ 0 ∧
    RatFunc.eval (RingHom.id ℂ) (r : ℂ) (restrictionAtOne F q (p h)) =
      actualDoubleCoefficient F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r h := by
  obtain ⟨R, hR⟩ := exists_rational_double F ζ hζ q S P I μ J rep hrep d φ hφ hcφ h
  have he : R = restrictionAtOne F q (p h) :=
    actual_rational_coefficient_restriction F ζ hζ q S P I μ J rep hrep d φ hφ hcφ p hp h R
      (fun s hs _ _ => (hR s hs).2)
  exact ⟨restriction_regular F q (p h) r hr, he ▸ (hR r hr).2⟩

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.ShiftedBetaContinuation
section







noncomputable section
namespace DedekindZetaZeroFree
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open scoped NumberField
set_option autoImplicit false
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance : IsNonarchimedeanLocalField (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
local instance : MeasurableSpace (q.adicCompletion F) := borel (q.adicCompletion F)
local instance : BorelSpace (q.adicCompletion F) := ⟨rfl⟩

namespace ShiftedBetaAlgebra
open scoped Classical
 def Regular {F : Type*} [Field F] (u : F) (r : RatFunc F) : Prop :=
  r.denom.eval u ≠ 0

private lemma regular_C {F : Type*} [Field F] (u c : F) : Regular u (RatFunc.C c) := by
  simp [Regular]
private lemma regular_X {F : Type*} [Field F] (u : F) : Regular u (RatFunc.X : RatFunc F) := by
  simp [Regular]
private lemma regular_add {F : Type*} [Field F] {u : F} {r s : RatFunc F}
    (hr : Regular u r) (hs : Regular u s) : Regular u (r+s) := by
  exact fun h => (mul_ne_zero hr hs) (by
    simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r s) h)
private lemma regular_mul {F : Type*} [Field F] {u : F} {r s : RatFunc F}
    (hr : Regular u r) (hs : Regular u s) : Regular u (r*s) := by
  exact fun h => (mul_ne_zero hr hs) (by
    simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r s) h)
private lemma regular_inv {F : Type*} [Field F] {u : F} {r : RatFunc F}
    (_hr : Regular u r) (hv : RatFunc.eval (RingHom.id F) u r ≠ 0) : Regular u r⁻¹ := by
  intro h
  have hn := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd r) h
  apply hv
  simp [RatFunc.eval, hn]
private lemma eval_inv {F : Type*} [Field F] {u : F} {r : RatFunc F}
    (hr : Regular u r) (hv : RatFunc.eval (RingHom.id F) u r ≠ 0) :
    RatFunc.eval (RingHom.id F) u r⁻¹ = (RatFunc.eval (RingHom.id F) u r)⁻¹ := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hv
  have hm := RatFunc.eval_mul (f := RingHom.id F) (a := u) hr (regular_inv hr hv)
  rw [mul_inv_cancel₀ hr0, RatFunc.eval_one] at hm
  exact eq_inv_of_mul_eq_one_right hm.symm

 def Evaluates {F : Type*} [Field F] (u : F) (r : RatFunc F) (v : F) : Prop :=
  Regular u r ∧ RatFunc.eval (RingHom.id F) u r = v
private lemma Evaluates.const {F : Type*} [Field F] (u v : F) : Evaluates u (RatFunc.C v) v :=
  ⟨regular_C u v, by simp⟩
private lemma Evaluates.var {F : Type*} [Field F] (u : F) : Evaluates u RatFunc.X u :=
  ⟨regular_X u, by simp⟩
private lemma Evaluates.add {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r+s) (a+b) := by
  refine ⟨regular_add hr.1 hs.1, ?_⟩
  rw [RatFunc.eval_add (RingHom.id F) u hr.1 hs.1, hr.2, hs.2]
private lemma Evaluates.mul {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r*s) (a*b) := by
  refine ⟨regular_mul hr.1 hs.1, ?_⟩
  rw [RatFunc.eval_mul (RingHom.id F) u hr.1 hs.1, hr.2, hs.2]
private lemma Evaluates.neg {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) : Evaluates u (-r) (-a) := by
  simpa only [map_neg, map_one, neg_one_mul] using (Evaluates.const u (-1)).mul hr
private lemma Evaluates.sub {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) : Evaluates u (r-s) (a-b) := by
  simpa only [sub_eq_add_neg] using hr.add hs.neg
private lemma Evaluates.inv {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (ha : a ≠ 0) : Evaluates u r⁻¹ a⁻¹ := by
  have hv : RatFunc.eval (RingHom.id F) u r ≠ 0 := hr.2 ▸ ha
  exact ⟨regular_inv hr.1 hv, by rw [eval_inv hr.1 hv, hr.2]⟩
private lemma Evaluates.div {F : Type*} [Field F] {u a b : F} {r s : RatFunc F}
    (hr : Evaluates u r a) (hs : Evaluates u s b) (hb : b ≠ 0) : Evaluates u (r/s) (a/b) := by
  simpa only [div_eq_mul_inv] using hr.mul (hs.inv hb)
private lemma Evaluates.pow {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (n : ℕ) : Evaluates u (r^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using Evaluates.const u 1
  | succ n ih => simpa only [pow_succ] using ih.mul hr
private lemma Evaluates.zpow {F : Type*} [Field F] {u a : F} {r : RatFunc F}
    (hr : Evaluates u r a) (ha : a ≠ 0) (n : ℤ) : Evaluates u (r^n) (a^n) := by
  cases n with
  | ofNat n => simpa using hr.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hr.pow (n+1)).inv (pow_ne_zero _ ha)
private lemma Evaluates.sum {F I : Type*} [Field F] {u : F} (s : Finset I)
    {r : I → RatFunc F} {a : I → F} (h : ∀ i ∈ s, Evaluates u (r i) (a i)) :
    Evaluates u (∑ i ∈ s, r i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero] using Evaluates.const u 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

 def rationalR {E : Type*} [Field E] (a m b : E) (ram : Bool) (f : ℕ) : RatFunc E :=
  let A : RatFunc E := RatFunc.C a
  let B : RatFunc E := RatFunc.C b
  let Q : RatFunc E := RatFunc.X
  if ram then RatFunc.C m * A ^ f * Q ^ (1-(f : ℤ)) / (Q-A)
  else RatFunc.C m * (B-A) * (Q-A*B) / ((1-B)*(B-Q)*(Q-A))
private theorem rationalR_evaluates_one {E : Type*} [Field E] (a m b : E)
    (ha : a ≠ 1) (hb0 : b ≠ 0) (hb : b ≠ 1) (ram : Bool) (f : ℕ) :
    Evaluates (1 : E) (rationalR a m b ram f)
      (m / (1-a) * if ram then a^f else
        (1-a*b)*(1-a*b⁻¹)/((1-b)*(1-b⁻¹))) := by
  have hA := Evaluates.const (1 : E) a
  have hB := Evaluates.const (1 : E) b
  have hM := Evaluates.const (1 : E) m
  have hQ := Evaluates.var (1 : E)
  have h1 := Evaluates.const (1 : E) 1
  cases ram with
  | true =>
    have he := ((hM.mul (hA.pow f)).mul (hQ.zpow one_ne_zero (1-(f : ℤ)))).div
      (hQ.sub hA) (sub_ne_zero.mpr ha.symm)
    convert he using 1 <;> simp only [rationalR, ite_true, one_zpow, mul_one]
    ring
  | false =>
    have he := ((hM.mul (hB.sub hA)).mul (hQ.sub (hA.mul hB))).div
      (((h1.sub hB).mul (hB.sub hQ)).mul (hQ.sub hA))
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hb.symm) (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr ha.symm))
    simp only [rationalR, Bool.false_eq_true, ite_false] at *
    convert he using 1 <;> try simp only [map_one]
    field_simp

private lemma Evaluates.ne_zero {E : Type*} [Field E] {u a : E} {r : RatFunc E}
    (hr : Evaluates u r a) (ha : a ≠ 0) : r ≠ 0 := by
  intro h
  exact ha (by simpa [h] using hr.2.symm)
 def Twice (z Q : ℂ) (r : RatFunc (RatFunc ℂ)) (a : ℂ) : Prop :=
  ∃ v : RatFunc ℂ, Evaluates (RatFunc.C Q) r v ∧ Evaluates z v a
private lemma Twice.const (z Q a : ℂ) : Twice z Q (RatFunc.C (RatFunc.C a)) a :=
  ⟨_, Evaluates.const _ _, Evaluates.const _ _⟩
private lemma Twice.parameter (z Q ε : ℂ) :
    Twice z Q (RatFunc.C (RatFunc.C ε*RatFunc.X)) (ε*z) :=
  ⟨_, Evaluates.const _ _, (Evaluates.const _ _).mul (Evaluates.var _)⟩
private lemma Twice.var (z Q : ℂ) : Twice z Q RatFunc.X Q :=
  ⟨_, Evaluates.var _, Evaluates.const _ _⟩
private lemma Twice.mul {z Q a b : ℂ} {r s : RatFunc (RatFunc ℂ)}
    (hr : Twice z Q r a) (hs : Twice z Q s b) : Twice z Q (r*s) (a*b) := by
  obtain ⟨v,hv,ev⟩ := hr
  obtain ⟨w,hw,ew⟩ := hs
  exact ⟨v*w,hv.mul hw,ev.mul ew⟩
private lemma Twice.add {z Q a b : ℂ} {r s : RatFunc (RatFunc ℂ)}
    (hr : Twice z Q r a) (hs : Twice z Q s b) : Twice z Q (r+s) (a+b) := by
  obtain ⟨v,hv,ev⟩ := hr
  obtain ⟨w,hw,ew⟩ := hs
  exact ⟨v+w,hv.add hw,ev.add ew⟩
private lemma Twice.sub {z Q a b : ℂ} {r s : RatFunc (RatFunc ℂ)}
    (hr : Twice z Q r a) (hs : Twice z Q s b) : Twice z Q (r-s) (a-b) := by
  obtain ⟨v,hv,ev⟩ := hr
  obtain ⟨w,hw,ew⟩ := hs
  exact ⟨v-w,hv.sub hw,ev.sub ew⟩
private lemma Twice.div {z Q a b : ℂ} {r s : RatFunc (RatFunc ℂ)}
    (hr : Twice z Q r a) (hs : Twice z Q s b) (hb : b ≠ 0) : Twice z Q (r/s) (a/b) := by
  obtain ⟨v,hv,ev⟩ := hr
  obtain ⟨w,hw,ew⟩ := hs
  exact ⟨v/w,hv.div hw (ew.ne_zero hb),ev.div ew hb⟩
private lemma Twice.pow {z Q a : ℂ} {r : RatFunc (RatFunc ℂ)}
    (hr : Twice z Q r a) (n : ℕ) : Twice z Q (r^n) (a^n) := by
  obtain ⟨v,hv,ev⟩ := hr
  exact ⟨v^n,hv.pow n,ev.pow n⟩
private lemma Twice.zpow {z Q a : ℂ} {r : RatFunc (RatFunc ℂ)}
    (hr : Twice z Q r a) (ha : a ≠ 0) (n : ℤ) : Twice z Q (r^n) (a^n) := by
  obtain ⟨v,hv,ev⟩ := hr
  exact ⟨v^n,hv.zpow (ev.ne_zero ha) n,ev.zpow ha n⟩
private lemma Twice.sum {z Q : ℂ} {I : Type*} (s : Finset I)
    {r : I → RatFunc (RatFunc ℂ)} {a : I → ℂ} (h : ∀ i ∈ s, Twice z Q (r i) (a i)) :
    Twice z Q (∑ i ∈ s,r i) (∑ i ∈ s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using Twice.const z Q 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
private lemma Twice.eval {z Q a : ℂ} {r : RatFunc (RatFunc ℂ)} (hr : Twice z Q r a) :
    RatFunc.eval (RingHom.id ℂ) z (RatFunc.eval (RingHom.id (RatFunc ℂ)) (RatFunc.C Q) r) = a := by
  obtain ⟨v,ev,hv⟩ := hr
  rw [ev.2]
  exact hv.2

section
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
 def characterR (m : ℂ) (ξ : CubicUnitCharacters.Character K)
    (ε : CubicCharacters.Mu3) : RatFunc (RatFunc ℂ) :=
  let a : RatFunc (RatFunc ℂ) := RatFunc.C (RatFunc.C (CubicUnitCharacters.residueCard K : ℂ)⁻¹)
  let b : RatFunc (RatFunc ℂ) := RatFunc.C (RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X)
  let Q : RatFunc (RatFunc ℂ) := RatFunc.X
  if ξ = 1 then RatFunc.C (RatFunc.C m) * (b-a) * (Q-a*b) / ((1-b)*(b-Q)*(Q-a))
  else RatFunc.C (RatFunc.C m) * a ^ CubicUnitCharacters.conductor K ξ * Q ^ (1-(CubicUnitCharacters.conductor K ξ : ℤ)) / (Q-a)
private theorem characterR_one (m : ℂ) (ξ : CubicUnitCharacters.Character K) (ε : CubicCharacters.Mu3) :
    Evaluates (1 : RatFunc ℂ) (characterR K m ξ ε)
      (RatFunc.C (m/(1-(CubicUnitCharacters.residueCard K : ℂ)⁻¹)) *
        KPRankoneCubicScalarSum.betaFactor K ξ (RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X)) := by
  let a : ℂ := (CubicUnitCharacters.residueCard K : ℂ)⁻¹
  let b : RatFunc ℂ := RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X
  have ha : (RatFunc.C a : RatFunc ℂ) ≠ 1 := by
    intro h
    have hq : 2 ≤ CubicUnitCharacters.residueCard K := KPCubicUnitIndices.two_le_residueCard K
    have ha0 : a ≠ 1 := by
      intro e
      have en : (CubicUnitCharacters.residueCard K : ℂ) = 1 := inv_eq_one.mp e
      have hn : CubicUnitCharacters.residueCard K = 1 := by exact_mod_cast en
      omega
    apply ha0
    exact RatFunc.C_injective (by simpa only [map_one] using h)
  have hb0 : b ≠ 0 := mul_ne_zero (by simpa using Units.ne_zero (ε : ℂˣ)) RatFunc.X_ne_zero
  have hb : b ≠ 1 := by
    intro h
    have he := congrArg (RatFunc.eval (RingHom.id ℂ) 0) h
    have hC : Regular (0 : ℂ) (RatFunc.C ((ε : ℂˣ) : ℂ)) := regular_C _ _
    have hX : Regular (0 : ℂ) (RatFunc.X : RatFunc ℂ) := regular_X _
    simp only [b,RatFunc.eval_mul (RingHom.id ℂ) 0 hC hX,RatFunc.eval_C,RatFunc.eval_X,
      RingHom.id_apply,mul_zero,RatFunc.eval_one] at he
    exact zero_ne_one he
  by_cases hξ : ξ = 1
  · have he := rationalR_evaluates_one (RatFunc.C a) (RatFunc.C m) b ha hb0 hb false
      (CubicUnitCharacters.conductor K ξ)
    convert he using 1
    · simp only [characterR,hξ,ite_true,rationalR,ite_false]
      rfl
    · simp only [KPRankoneCubicScalarSum.betaFactor,hξ,ite_true,
        KPRankoneCubicScalarSum.unramifiedFactor, map_natCast,map_inv₀,map_div,map_sub,map_one]
      simp [a,b, map_div, map_sub, map_natCast, map_inv₀]
  · have he := rationalR_evaluates_one (RatFunc.C a) (RatFunc.C m) b ha hb0 hb true
      (CubicUnitCharacters.conductor K ξ)
    convert he using 1
    · simp only [characterR,hξ,ite_false,rationalR,ite_true]
      rfl
    · simp only [KPRankoneCubicScalarSum.betaFactor,hξ,ite_false,map_natCast,map_inv₀,
        map_div,map_sub,map_one]
      simp [a,b, map_div, map_sub, map_natCast, map_inv₀]
 def shiftedModel (m : ℂ) (j : ℤ) (u : (ValuativeRel.valuation K).integerˣ) : RatFunc (RatFunc ℂ) :=
  (RatFunc.X : RatFunc (RatFunc ℂ)) ^ (-j) * (1-RatFunc.X) / 3 *
    ∑ᶠ ξ : CubicUnitCharacters.Character K, ∑ᶠ ε : CubicCharacters.Mu3,
      RatFunc.C ((RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X)^j * RatFunc.C ((ξ u : ℂˣ) : ℂ)) * characterR K m ξ ε
private theorem shiftedModel_one [Finite (CubicUnitCharacters.Character K)]
    (m : ℂ) (j : ℤ) (u : (ValuativeRel.valuation K).integerˣ) :
    Evaluates (1 : RatFunc ℂ) (shiftedModel K m j u) 0 := by
  letI : Fintype (CubicUnitCharacters.Character K) := Fintype.ofFinite _
  letI : Fintype CubicCharacters.Mu3 := Fintype.ofFinite _
  have hsum := Evaluates.sum (u := (1 : RatFunc ℂ)) Finset.univ (fun (ξ : CubicUnitCharacters.Character K) _ =>
    Evaluates.sum Finset.univ (fun (ε : CubicCharacters.Mu3) _ =>
      (Evaluates.const (1 : RatFunc ℂ)
        ((RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X)^j * RatFunc.C ((ξ u : ℂˣ) : ℂ))).mul
        (characterR_one K m ξ ε)))
  have hfac := (((Evaluates.var (1 : RatFunc ℂ)).zpow one_ne_zero (-j)).mul
      ((Evaluates.const (1 : RatFunc ℂ) 1).sub (Evaluates.var (1 : RatFunc ℂ)))).div
        (Evaluates.const (1 : RatFunc ℂ) 3) (by norm_num)
  have he := hfac.mul hsum
  simpa only [shiftedModel,finsum_eq_sum_of_fintype,sub_self,mul_zero,zero_mul,zero_div,one_zpow,map_one,map_ofNat] using he

private theorem characterR_twice (m z Q : ℂ) (hQ : Q ≠ 0)
    (ξ : CubicUnitCharacters.Character K) (ε : CubicCharacters.Mu3)
    (hA : Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹ ≠ 0)
    (hb : 1-((ε : ℂˣ) : ℂ)*z ≠ 0) (hbQ : ((ε : ℂˣ) : ℂ)*z-Q ≠ 0) :
    Twice z Q (characterR K m ξ ε)
      (if ξ = 1 then m*(((ε : ℂˣ) : ℂ)*z-(CubicUnitCharacters.residueCard K : ℂ)⁻¹)*
        (Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹*(((ε : ℂˣ) : ℂ)*z))/
        ((1-((ε : ℂˣ) : ℂ)*z)*(((ε : ℂˣ) : ℂ)*z-Q)*(Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹))
       else m*((CubicUnitCharacters.residueCard K : ℂ)⁻¹)^CubicUnitCharacters.conductor K ξ*
         Q^(1-(CubicUnitCharacters.conductor K ξ : ℤ))/(Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹)) := by
  have hM := Twice.const z Q m
  have hC := Twice.const z Q (CubicUnitCharacters.residueCard K : ℂ)⁻¹
  have hB := Twice.parameter z Q ((ε : ℂˣ) : ℂ)
  have hX := Twice.var z Q
  have h1 := Twice.const z Q 1
  by_cases hξ : ξ = 1
  · have he := ((hM.mul (hB.sub hC)).mul (hX.sub (hC.mul hB))).div
      (((h1.sub hB).mul (hB.sub hX)).mul (hX.sub hC))
      (mul_ne_zero (mul_ne_zero hb hbQ) hA)
    simpa only [characterR,hξ,ite_true,map_one] using he
  · have he := ((hM.mul (hC.pow (CubicUnitCharacters.conductor K ξ))).mul
      (hX.zpow hQ (1-(CubicUnitCharacters.conductor K ξ : ℤ)))).div (hX.sub hC) hA
    simpa only [characterR,hξ,ite_false] using he
private theorem shiftedModel_twice [Finite (CubicUnitCharacters.Character K)]
    (m z Q : ℂ) (hz : z ≠ 0) (hQ : Q ≠ 0) (j : ℤ) (u : (valuation K).integerˣ)
    (hA : Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹ ≠ 0)
    (hb : ∀ ε : CubicCharacters.Mu3, 1-((ε : ℂˣ) : ℂ)*z ≠ 0)
    (hbQ : ∀ ε : CubicCharacters.Mu3, ((ε : ℂˣ) : ℂ)*z-Q ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) z (RatFunc.eval (RingHom.id (RatFunc ℂ)) (RatFunc.C Q)
      (shiftedModel K m j u)) =
      Q^(-j)*(1-Q)/3 * ∑ᶠ ξ : CubicUnitCharacters.Character K, ∑ᶠ ε : CubicCharacters.Mu3,
        ((((ε : ℂˣ) : ℂ)*z)^j*((ξ u : ℂˣ) : ℂ)) *
          (if ξ = 1 then m*(((ε : ℂˣ) : ℂ)*z-(CubicUnitCharacters.residueCard K : ℂ)⁻¹)*
            (Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹*(((ε : ℂˣ) : ℂ)*z))/
            ((1-((ε : ℂˣ) : ℂ)*z)*(((ε : ℂˣ) : ℂ)*z-Q)*(Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹))
           else m*((CubicUnitCharacters.residueCard K : ℂ)⁻¹)^CubicUnitCharacters.conductor K ξ*
             Q^(1-(CubicUnitCharacters.conductor K ξ : ℤ))/(Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹)) := by
  letI : Fintype (CubicUnitCharacters.Character K) := Fintype.ofFinite _
  letI : Fintype CubicCharacters.Mu3 := Fintype.ofFinite _
  have hc (ξ : CubicUnitCharacters.Character K) (ε : CubicCharacters.Mu3) :
      Twice z Q (RatFunc.C ((RatFunc.C ((ε : ℂˣ) : ℂ)*RatFunc.X)^j*RatFunc.C ((ξ u : ℂˣ) : ℂ)))
        ((((ε : ℂˣ) : ℂ)*z)^j*((ξ u : ℂˣ) : ℂ)) := by
    have he := ((Evaluates.const z ((ε : ℂˣ) : ℂ)).mul (Evaluates.var z)).zpow
      (mul_ne_zero (Units.ne_zero _) hz) j
    exact ⟨_,Evaluates.const _ _,he.mul (Evaluates.const _ _)⟩
  have hsum := Twice.sum Finset.univ (fun (ξ : CubicUnitCharacters.Character K) _ =>
    Twice.sum Finset.univ (fun (ε : CubicCharacters.Mu3) _ =>
      (hc ξ ε).mul (characterR_twice K m z Q hQ ξ ε hA (hb ε) (hbQ ε))))
  have hfac := (((Twice.var z Q).zpow hQ (-j)).mul
      ((Twice.const z Q 1).sub (Twice.var z Q))).div (Twice.const z Q 3) (by norm_num)
  have he := (hfac.mul hsum).eval
  simpa only [shiftedModel,finsum_eq_sum_of_fintype,map_one,map_ofNat] using he

end
end ShiftedBetaAlgebra

namespace ShiftedBetaPower
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
private theorem absPower (ρ : ℂ) (x : Kˣ) :
    Complex.exp (-ρ * (Real.log (KPCubicHaar.abs K (x : K)) : ℂ)) =
      Complex.exp (-ρ * (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ)) ^
        (-KPCubicExpansion.valuationExponent K x) := by
  rw [KPJointRegulator.MellinBetaIntegrability.abs_eq_rpow_valuationExponent]
  have hq : 0 < (CubicUnitCharacters.residueCard K : ℝ) := by
    exact_mod_cast (show 0 < CubicUnitCharacters.residueCard K from by
      have h : 2 ≤ CubicUnitCharacters.residueCard K := KPCubicUnitIndices.two_le_residueCard K
      omega)
  rw [Real.log_zpow]
  push_cast
  rw [← Complex.exp_int_mul]
  congr 1
  change _ = ((-KPCubicExpansion.valuationExponent K x : ℤ) : ℂ) *
    (-ρ * Complex.log (CubicUnitCharacters.residueCard K : ℂ))
  simp only [Int.cast_neg]
  push_cast
  ring
  rfl
private theorem ramified_shell_substitution {E : Type*} [Field E] (a m Q : E) (f : ℕ) (hf : 1 ≤ f)
    (hQ : Q ≠ 0) (hQA : Q-a ≠ 0) :
    m * (a/Q)^(f-1) * (a/Q-a) / (1-a/Q) =
      (1-Q) * (m * a^f * Q^(1-(f : ℤ)) / (Q-a)) := by
  have hpow : Q ^ (1-(f : ℤ)) = (Q^(f-1))⁻¹ := by
    rw [show 1-(f : ℤ) = -((f-1 : ℕ) : ℤ) by omega,zpow_neg,zpow_natCast]
  rw [hpow,div_pow]
  have haf : a^f = a^(f-1)*a := by
    conv_lhs => rw [show f = (f-1)+1 by omega]
    rw [pow_succ]
  rw [haf]
  field_simp
  <;> ring
private theorem unramified_shell_substitution {E : Type*} [Field E] (a m b Q : E)
    (hQ : Q ≠ 0) (hb : 1-b ≠ 0) (hbQ : b-Q ≠ 0) (hQA : Q-a ≠ 0)
    (ha : a ≠ 0) :
    m * ((1-a)*(b/(1-b)+(a/Q)/(1-a/Q)+a/(b*(a/Q)-a))+1-2*a) =
      (1-Q) * (m*(b-a)*(Q-a*b)/((1-b)*(b-Q)*(Q-a))) := by
  field_simp
  <;> ring

section
variable [MeasurableSpace K] [BorelSpace K]
private theorem prescribed_beta_cone
    (dx : Measure K) [dx.IsAddHaarMeasure] (π : Kˣ)
    (hπ : valuation K (π : K) = uniformizer K)
    (ξ : CubicUnitCharacters.Character K) (b : ℂˣ) (η : Kˣ →ₜ* ℂˣ)
    (hη : ∀ (j : ℤ) (u : (𝒪[K])ˣ),
      η (π^j*KPRankOneCubicProjection.unitInclusion K u) = b^j*(ξ u : ℂˣ))
    (ρ : ℂ) (hρ : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hblo : (CubicUnitCharacters.residueCard K : ℝ).rpow (-ρ.re) < ‖(b : ℂ)‖)
    (hbhi : ‖(b : ℂ)‖ < 1) :
    let A : ℂ := (CubicUnitCharacters.residueCard K : ℂ)⁻¹
    let Q := Complex.exp (-ρ*(Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
    let m : ℂ := (KPRankOneRamifiedBeta.m K dx : ℂ)
    Integrable (fun y : Kˣ => (η y : ℂ)*KPCubicExpansion.betaFunction K ρ y)
      (KPCubicHaar.multiplicativeHaar K dx) ∧
    (∫ y : Kˣ, (η y : ℂ)*KPCubicExpansion.betaFunction K ρ y
      ∂KPCubicHaar.multiplicativeHaar K dx) =
      (1-Q) * (if ξ = 1 then m*((b : ℂ)-A)*(Q-A*(b : ℂ))/((1-(b : ℂ))*((b : ℂ)-Q)*(Q-A))
        else m*A^CubicUnitCharacters.conductor K ξ*Q^(1-(CubicUnitCharacters.conductor K ξ : ℤ))/(Q-A)) := by
  dsimp only
  let q : ℝ := CubicUnitCharacters.residueCard K
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast (show 1 < CubicUnitCharacters.residueCard K from by
      have h : 2 ≤ CubicUnitCharacters.residueCard K := KPCubicUnitIndices.two_le_residueCard K
      omega)
  have hq0 := lt_trans zero_lt_one hq
  let Q := Complex.exp (-ρ*(Real.log q : ℂ))
  let u : ℂˣ := Units.mk0 (Complex.exp ((ρ-1)*(Real.log q : ℂ))) (Complex.exp_ne_zero _)
  have hu : (u : ℂ) = (q : ℂ)⁻¹ / Q := by
    change Complex.exp ((ρ-1)*(Real.log q : ℂ)) = _
    rw [show (ρ-1)*(Real.log q : ℂ) = -(Real.log q : ℂ) - (-ρ*(Real.log q : ℂ)) by ring,
      Complex.exp_sub,Complex.exp_neg]
    rw [← Complex.ofReal_exp, Real.exp_log hq0]
  obtain ⟨hb0,hb1,hu0,hu1⟩ := RegulatedResidue.joint_strip_geometric_bounds q hq ρ hρ1 b hblo hbhi
  have hun := RegulatedResidue.norm_beta_exp_parameter q hq0 ρ
  have hA : ‖KPRankOneRamifiedBeta.a K‖ = q⁻¹ := by
    simp only [KPRankOneRamifiedBeta.a,norm_inv]
    change ‖(q : ℂ)‖⁻¹ = q⁻¹
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0]
  have hm : 0 < KPRankOneRamifiedBeta.m K dx := by
    letI := IsTopologicalAddGroup.rightUniformSpace K
    letI := isUniformAddGroup_of_addCommGroup (G := K)
    have hn : (𝒪[K] : Set K) ∈ nhds (0 : K) := by
      rw [IsValuativeTopology.mem_nhds_iff]
      refine ⟨(1 : (ValueGroupWithZero K)ˣ), ?_⟩
      intro x hx
      exact le_of_lt (by simpa using hx)
    exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds dx hn).ne'
      ((IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_ne_top)
  have hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal (KPRankOneRamifiedBeta.m K dx) := by
    exact (ENNReal.ofReal_toReal ((IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_ne_top)).symm
  have hQn : Q ≠ 0 := Complex.exp_ne_zero _
  have hQnorm : ‖Q‖ = q.rpow (-ρ.re) := by
    rw [Complex.norm_exp]
    dsimp [Q]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [Real.rpow_def_of_pos hq0]
    rw [mul_comm]
  have hQA : Q-(q : ℂ)⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have he := congrArg norm e
    have hlt : q⁻¹ < q.rpow (-ρ.re) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
    rw [hQnorm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0] at he
    linarith
  have hbQ : (b : ℂ)-Q ≠ 0 := sub_ne_zero.mpr (by
    intro e
    have he := congrArg norm e
    rw [hQnorm] at he
    linarith)
  have hbN : 1-(b : ℂ) ≠ 0 := sub_ne_zero.mpr (by
    intro e
    have he := congrArg norm e
    rw [norm_one] at he
    linarith)
  by_cases hξ : ξ = 1
  · have heη := RegulatedResidue.character_eq_eta_of_coordinates K π hπ b η (by
      intro j v
      change η (π^j*KPRankOneCubicProjection.unitInclusion K v) = _
      rw [hη,hξ]
      simp)
    have hreg : KPRankOneUnramifiedBetaShells.ConvergenceRegion K (b : ℂ) (u : ℂ) := by
      change q⁻¹ < _ ∧ _ < 1 ∧ q⁻¹ / _ < _ ∧ _ < 1
      change q⁻¹ < _ ∧ _ < 1 ∧ q⁻¹ / _ < ‖Complex.exp ((ρ-1)*(Real.log q : ℂ))‖ ∧
        ‖Complex.exp ((ρ-1)*(Real.log q : ℂ))‖ < 1
      rw [hun]
      exact ⟨hb0,hb1,hu0,hu1⟩
    obtain ⟨hint,he⟩ := KPRankOneUnramifiedBetaShells.integral_three_region K dx _ hm hvol b u hreg
    have hfun : (fun y : Kˣ => (η y : ℂ)*KPCubicExpansion.betaFunction K ρ y) =
        KPRankOneUnramifiedBetaShells.integrand K b u := by
      funext y
      rw [heη]
      exact RegulatedResidue.betaFunction_eq_unramified_integrand K b ρ y
    refine ⟨hfun.symm ▸ hint, ?_⟩
    rw [hfun]
    change KPRankOneUnramifiedBetaShells.betaIntegral K dx b u = _
    rw [he]
    simp only [KPRankOneUnramifiedBetaShells.formula,hξ,ite_true]
    rw [hu]
    exact unramified_shell_substitution (q : ℂ)⁻¹ _ (b : ℂ) Q hQn hbN hbQ hQA
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'))
  · obtain ⟨hint,he⟩ := betaIntegral_eq_rationalBeta K dx π hπ ξ hξ b η hη u
      (by rw [hA]; exact hb0) hb1 (by rw [hA]; change q⁻¹ / _ < ‖Complex.exp ((ρ-1)*(Real.log q : ℂ))‖; rw [hun]; exact hu0)
      (by change ‖Complex.exp ((ρ-1)*(Real.log q : ℂ))‖ < 1; rw [hun]; exact hu1)
    have hfun : (fun y : Kˣ => (η y : ℂ)*KPCubicExpansion.betaFunction K ρ y) =
        KPRankOneRamifiedBeta.betaIntegrand K η u := by
      funext y
      exact RegulatedResidue.betaFunction_eq_ramified_integrand K η ρ y
    refine ⟨hfun.symm ▸ hint, ?_⟩
    rw [hfun]
    change KPRankOneRamifiedBeta.betaIntegral K dx η u = _
    rw [he]
    simp only [KPRankOneRamifiedBeta.rationalBeta,hξ,ite_false]
    rw [hu]
    exact ramified_shell_substitution (q : ℂ)⁻¹ _ Q _ (KPRankOneRamifiedBeta.conductor_exact K ξ hξ).1 hQn hQA
end

 def shiftedTest (c : Kˣ) (ρ : ℂ) (v : Kˣ) : ℂ :=
  if (v : K)+(c : K)=0 then 0 else
    Complex.exp (-ρ*(Real.log (KPCubicHaar.abs K ((v : K)+(c : K))) : ℂ))
private theorem shiftedTest_mul (c : Kˣ) (ρ : ℂ) (y : Kˣ) :
    shiftedTest K c ρ (-c*y) =
      Complex.exp (-ρ*(Real.log (KPCubicHaar.abs K (c : K)) : ℂ))*
        KPCubicExpansion.betaFunction K ρ y := by
  have he : ((-c*y : Kˣ) : K)+(c : K) = (c : K)*(1-(y : K)) := by
    simp only [Units.val_mul,Units.val_neg]; ring
  have hc : 0 < KPCubicHaar.abs K (c : K) := KPCubicHaar.abs_pos K c.ne_zero
  by_cases hy : y = 1
  · simp [shiftedTest,KPCubicExpansion.betaFunction,hy]
  · have hy0 : 1-(y : K) ≠ 0 := sub_ne_zero.mpr (by
      intro e; apply hy; exact Units.ext e.symm)
    have hs : 0 < KPCubicHaar.abs K (1-(y : K)) := KPCubicHaar.abs_pos K hy0
    simp only [shiftedTest,he,mul_eq_zero, c.ne_zero,hy0,or_self,ite_false,
      KPCubicExpansion.betaFunction,ite_eq_right_iff]
    rw [if_neg hy,KPCubicHaar.abs_mul,Real.log_mul hc.ne' hs.ne',Complex.ofReal_add,
      mul_add,Complex.exp_add]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),← Complex.ofReal_log hs.le]
    congr 1
    ring
section
variable [MeasurableSpace K] [BorelSpace K]
private theorem units_measurableMul : MeasurableMul Kˣ := by
  have hv : Measurable (fun x : Kˣ => (x : K)) := MeasurableSpace.le_map_comap
  constructor <;> intro a
  · change Measurable (fun x : Kˣ => a*x)
    rw [measurable_iff_comap_le]
    unfold Units.instMeasurableSpace
    rw [MeasurableSpace.comap_comp]
    exact (hv.const_mul (a : K)).comap_le
  · change Measurable (fun x : Kˣ => x*a)
    rw [measurable_iff_comap_le]
    unfold Units.instMeasurableSpace
    rw [MeasurableSpace.comap_comp]
    exact (hv.mul_const (a : K)).comap_le
private theorem shifted_character_integral
    (μ : Measure Kˣ) [μ.IsMulLeftInvariant] (c : Kˣ) (ρ : ℂ) (η : Kˣ →ₜ* ℂˣ)
    (hi : Integrable (fun y : Kˣ => (η y : ℂ)*KPCubicExpansion.betaFunction K ρ y) μ) :
    Integrable (fun v : Kˣ => (η v : ℂ)*shiftedTest K c ρ v) μ ∧
    (∫ v : Kˣ, (η v : ℂ)*shiftedTest K c ρ v ∂μ) =
      (η (-c) : ℂ)*Complex.exp (-ρ*(Real.log (KPCubicHaar.abs K (c : K)) : ℂ))*
        ∫ y : Kˣ, (η y : ℂ)*KPCubicExpansion.betaFunction K ρ y ∂μ := by
  letI := units_measurableMul K
  let d := (η (-c) : ℂ)*Complex.exp (-ρ*(Real.log (KPCubicHaar.abs K (c : K)) : ℂ))
  have he (y : Kˣ) : (η (-c*y) : ℂ)*shiftedTest K c ρ (-c*y) =
      d*((η y : ℂ)*KPCubicExpansion.betaFunction K ρ y) := by
    rw [shiftedTest_mul,map_mul,Units.val_mul]
    dsimp [d]; ring
  have ht : Integrable (fun y : Kˣ => (η (-c*y) : ℂ)*shiftedTest K c ρ (-c*y)) μ := by
    simp_rw [he]
    exact hi.const_mul d
  refine ⟨?_, ?_⟩
  · have hr := ht.comp_mul_left (-c)⁻¹
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using hr
  · rw [← integral_mul_left_eq_self (fun v : Kˣ => (η v : ℂ)*shiftedTest K c ρ v) (-c)]
    simp_rw [he]
    rw [integral_const_mul]
end

private theorem multiplicativeHaar_isHaar [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure] :
    (KPCubicHaar.multiplicativeHaar K dx).IsHaarMeasure := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  have hn : (𝒪[K] : Set K) ∈ nhds (0 : K) := by
    rw [IsValuativeTopology.mem_nhds_iff]
    refine ⟨(1 : (ValueGroupWithZero K)ˣ), ?_⟩
    intro x hx
    exact le_of_lt (by simpa using hx)
  have hp := Measure.measure_pos_of_mem_nhds dx hn
  have hf : dx (𝒪[K] : Set K) ≠ ⊤ := (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_ne_top
  exact (kp_rankone_cubic_haar_power_measure K dx _ (ENNReal.toReal_pos hp.ne' hf)
    (ENNReal.ofReal_toReal hf).symm).1
end ShiftedBetaPower

theorem actual_shifted_beta_common_zero
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (dx : Measure (q.adicCompletion F)) [dx.IsAddHaarMeasure]
    (π : (q.adicCompletion F)ˣ)
    (hπ : valuation (q.adicCompletion F) (π : q.adicCompletion F) = uniformizer (q.adicCompletion F)) :
    let K := q.adicCompletion F
    let A : ℂ := (CubicUnitCharacters.residueCard K : ℂ)⁻¹
    let m : ℂ := (KPRankOneRamifiedBeta.m K dx : ℂ)
    let R : CubicUnitCharacters.Character K → ℂ → ℂ → ℂ := fun ξ b Q =>
      if ξ = 1 then m * (b-A) * (Q-A*b) / ((1-b)*(b-Q)*(Q-A))
      else m * A ^ CubicUnitCharacters.conductor K ξ * Q ^ (1-(CubicUnitCharacters.conductor K ξ : ℤ)) / (Q-A)
    let Rrat : CubicUnitCharacters.Character K → CubicCharacters.Mu3 → RatFunc (RatFunc ℂ) := fun ξ ε =>
      let a : RatFunc (RatFunc ℂ) := RatFunc.C (RatFunc.C A)
      let b : RatFunc (RatFunc ℂ) := RatFunc.C (RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X)
      let Q : RatFunc (RatFunc ℂ) := RatFunc.X
      if ξ = 1 then RatFunc.C (RatFunc.C m) * (b-a) * (Q-a*b) / ((1-b)*(b-Q)*(Q-a))
      else RatFunc.C (RatFunc.C m) * a ^ CubicUnitCharacters.conductor K ξ * Q ^ (1-(CubicUnitCharacters.conductor K ξ : ℤ)) / (Q-a)
    let betaRat : ℤ → (𝒪[K])ˣ → RatFunc (RatFunc ℂ) := fun j u =>
      (RatFunc.X : RatFunc (RatFunc ℂ)) ^ (-j) * (1-RatFunc.X) / 3 *
        ∑ᶠ ξ : CubicUnitCharacters.Character K, ∑ᶠ ε : CubicCharacters.Mu3,
          RatFunc.C ((RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X)^j * RatFunc.C ((ξ u : ℂˣ) : ℂ)) * Rrat ξ ε
    ∃ θ : CubicUnitCharacters.Character K → ℂˣ → (Kˣ →ₜ* ℂˣ),
      (∀ ξ b (j : ℤ) (u : (𝒪[K])ˣ),
        θ ξ b (π ^ j * KPRankOneCubicProjection.unitInclusion K u) = b ^ j * (ξ u : ℂˣ)) ∧
      (∀ (c : Kˣ) (t z : ℂˣ) (hz : z^3=t) (ρ : ℂ), KPJointRegulator.cone K t ρ →
        let Q := Complex.exp (-ρ * (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
        Integrable (fun y : Kˣ => if (y : K)^3+(c : K)=0 then 0 else
          KPCubicExpansion.omega K t y * Complex.exp (-ρ * (Real.log (KPCubicHaar.abs K ((y : K)^3+(c : K))) : ℂ)))
          (KPCubicHaar.multiplicativeHaar K dx) ∧
        (∫ y : Kˣ, if (y : K)^3+(c : K)=0 then 0 else
          KPCubicExpansion.omega K t y * Complex.exp (-ρ * (Real.log (KPCubicHaar.abs K ((y : K)^3+(c : K))) : ℂ))
          ∂KPCubicHaar.multiplicativeHaar K dx) =
          Q ^ (-KPCubicExpansion.valuationExponent K c) * (1-Q) / 3 *
            ∑ᶠ ξ : CubicUnitCharacters.Character K, ∑ᶠ ε : CubicCharacters.Mu3,
              (θ ξ ((ε : ℂˣ)*z) (-c) : ℂ) * R ξ (((ε : ℂˣ) : ℂ)*(z : ℂ)) Q) ∧
      (∀ ξ ε, (Rrat ξ ε).denom.eval (1 : RatFunc ℂ) ≠ 0 ∧
        RatFunc.eval (RingHom.id (RatFunc ℂ)) 1 (Rrat ξ ε) =
          RatFunc.C (m/(1-A)) * KPRankoneCubicScalarSum.betaFactor K ξ
            (RatFunc.C ((ε : ℂˣ) : ℂ) * RatFunc.X)) ∧
      (∀ (j : ℤ) (u : (𝒪[K])ˣ),
        (betaRat j u).denom.eval (1 : RatFunc ℂ) ≠ 0 ∧
        RatFunc.eval (RingHom.id (RatFunc ℂ)) 1 (betaRat j u) = 0) ∧
      (∀ (c : Kˣ) (j : ℤ) (u : (𝒪[K])ˣ),
        -c = π ^ j * KPRankOneCubicProjection.unitInclusion K u →
        ∀ (t z : ℂˣ), z^3=t → ∀ (ρ : ℂ), KPJointRegulator.cone K t ρ →
        let Q := Complex.exp (-ρ * (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
        (∫ y : Kˣ, if (y : K)^3+(c : K)=0 then 0 else
          KPCubicExpansion.omega K t y * Complex.exp (-ρ * (Real.log (KPCubicHaar.abs K ((y : K)^3+(c : K))) : ℂ))
          ∂KPCubicHaar.multiplicativeHaar K dx) =
          RatFunc.eval (RingHom.id ℂ) (z : ℂ)
            (RatFunc.eval (RingHom.id (RatFunc ℂ)) (RatFunc.C Q) (betaRat j u))) := by
  dsimp only
  let K := q.adicCompletion F
  have hext (ξ : CubicUnitCharacters.Character K) (b : ℂˣ) :=
    exists_eta_uniformizer_extension K π hπ ξ b
  choose θ hθ using hext
  haveI := KPCubicHaar.cubeUnits_finiteIndex (K := K)
  haveI : Finite (CubicUnitCharacters.Character K) := Nat.finite_of_card_ne_zero (by
    rw [KPCubicExpansion.card_unit_cubic_characters]
    exact Subgroup.index_ne_zero_of_finite)
  have hformula (c : Kˣ) (t z : ℂˣ) (hz : z^3=t) (ρ : ℂ) (hcone : KPJointRegulator.cone K t ρ) :
      let Q := Complex.exp (-ρ*(Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
      (∫ y : Kˣ, if (y : K)^3+(c : K)=0 then 0 else
        KPCubicExpansion.omega K t y*Complex.exp (-ρ*(Real.log (KPCubicHaar.abs K ((y : K)^3+(c : K))) : ℂ))
        ∂KPCubicHaar.multiplicativeHaar K dx) =
        Q^(-KPCubicExpansion.valuationExponent K c)*(1-Q)/3*
          ∑ᶠ ξ : CubicUnitCharacters.Character K, ∑ᶠ ε : CubicCharacters.Mu3,
            (θ ξ ((ε : ℂˣ)*z) (-c) : ℂ)*
              (if ξ = 1 then (KPRankOneRamifiedBeta.m K dx : ℂ)*
                (((ε : ℂˣ) : ℂ)*(z : ℂ)-(CubicUnitCharacters.residueCard K : ℂ)⁻¹)*
                (Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹*(((ε : ℂˣ) : ℂ)*(z : ℂ)))/
                ((1-((ε : ℂˣ) : ℂ)*(z : ℂ))*(((ε : ℂˣ) : ℂ)*(z : ℂ)-Q)*(Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹))
               else (KPRankOneRamifiedBeta.m K dx : ℂ)*((CubicUnitCharacters.residueCard K : ℂ)⁻¹)^CubicUnitCharacters.conductor K ξ*
                Q^(1-(CubicUnitCharacters.conductor K ξ : ℤ))/(Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹)) := by
    have hp := hζ.pow (by norm_num : 0 < 12) (by norm_num : 12 = 4*3)
    have hpK : IsPrimitiveRoot (algebraMap F K (ζ^4)) 3 :=
      hp.map_of_injective (algebraMap F K).injective
    have hv : valuation K (algebraMap F K (ζ^4)) = 1 := by
      apply (pow_eq_one_iff_of_nonneg zero_le (by norm_num : (3:ℕ)≠0)).mp
      rw [← map_pow,hpK.pow_eq_one,map_one]
    let κ : 𝒪[K] := ⟨_,hv.le⟩
    have hκ : IsPrimitiveRoot κ 3 := hpK.of_map_of_injective
      (f := (𝒪[K]).subtype) Subtype.val_injective
    letI := ShiftedBetaPower.multiplicativeHaar_isHaar K dx
    obtain ⟨_,χ,hχ,_,habs,_⟩ := kp_rankone_cubic_character_expansion K κ hκ dx π hπ t z hz
    have hχeq (ξ : CubicUnitCharacters.Character K) (ε : CubicCharacters.Mu3) :
        χ ξ ε = θ ξ ((ε : ℂˣ)*z) := by
      apply ContinuousMonoidHom.ext
      intro y
      obtain ⟨j,u,rfl⟩ := RegulatedResidue.uniformizer_unit_decomposition K π hπ y
      rw [hχ]
      exact (hθ ξ ((ε : ℂˣ)*z) j u).symm
    let qsize : ℝ := CubicUnitCharacters.residueCard K
    have hq : 1 < qsize := by
      dsimp only [qsize]
      exact_mod_cast (show 1 < CubicUnitCharacters.residueCard K from by
        have h : 2 ≤ CubicUnitCharacters.residueCard K := KPCubicUnitIndices.two_le_residueCard K
        omega)
    obtain ⟨hzlo,hzhi⟩ := RegulatedResidue.cube_root_norm_bounds qsize (zero_lt_one.trans hq) t z ρ hz
      hcone.2.2.1 hcone.2.2.2
    have hbet (ξ : CubicUnitCharacters.Character K) (ε : CubicCharacters.Mu3) :=
      ShiftedBetaPower.prescribed_beta_cone K dx π hπ ξ ((ε : ℂˣ)*z) (χ ξ ε) (hχ ξ ε) ρ
        hcone.1 hcone.2.1 (by
          rw [Units.val_mul,norm_mul,Complex.norm_eq_one_of_mem_rootsOfUnity ε.property,one_mul]
          exact hzlo) (by
          rw [Units.val_mul,norm_mul,Complex.norm_eq_one_of_mem_rootsOfUnity ε.property,one_mul]
          exact hzhi)
    have hshift (ξ : CubicUnitCharacters.Character K) (ε : CubicCharacters.Mu3) :=
      ShiftedBetaPower.shifted_character_integral K (KPCubicHaar.multiplicativeHaar K dx) c ρ (χ ξ ε) (hbet ξ ε).1
    have hi : Integrable (fun y : Kˣ => KPCubicExpansion.omega K t y *
        ShiftedBetaPower.shiftedTest K c ρ (y^3)) (KPCubicHaar.multiplicativeHaar K dx) := by
      have hi := KPActualFullKernelArithmetic.actual_shifted_beta_integrable F q dx c t ρ hcone
      convert hi using 1
      funext y
      unfold ShiftedBetaPower.shiftedTest
      simp only [Units.val_pow_eq_pow_val]
      split_ifs <;> simp <;> rfl
    have he := habs (ShiftedBetaPower.shiftedTest K c ρ) hi (fun ξ ε => (hshift ξ ε).1)
    change (∫ y : Kˣ, KPCubicExpansion.omega K t y * ShiftedBetaPower.shiftedTest K c ρ (y^3)
      ∂KPCubicHaar.multiplicativeHaar K dx) = _ at he
    have eorig : (fun y : Kˣ => if (y : K)^3+(c : K)=0 then 0 else
        KPCubicExpansion.omega K t y * Complex.exp (-ρ*(Real.log (KPCubicHaar.abs K ((y : K)^3+(c : K))) : ℂ))) =
      (fun y => KPCubicExpansion.omega K t y * ShiftedBetaPower.shiftedTest K c ρ (y^3)) := by
      funext y
      unfold ShiftedBetaPower.shiftedTest
      simp only [Units.val_pow_eq_pow_val]
      split_ifs <;> simp
    rw [eorig,he]
    have es (ξ : CubicUnitCharacters.Character K) (ε : CubicCharacters.Mu3) := (hshift ξ ε).2
    simp_rw [es,(hbet _ _).2, hχeq,ShiftedBetaPower.absPower K ρ c]
    letI : Fintype (CubicUnitCharacters.Character K) := Fintype.ofFinite _
    letI : Fintype CubicCharacters.Mu3 := Fintype.ofFinite _
    simp only [finsum_eq_sum_of_fintype,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ hξ
    apply Finset.sum_congr rfl
    intro ε hε
    simp only [Units.val_mul]
    split_ifs <;> ring
  refine ⟨θ, hθ, ?_, ?_, ?_, ?_⟩
  · intro c t z hz ρ hcone
    exact ⟨KPActualFullKernelArithmetic.actual_shifted_beta_integrable F q dx c t ρ hcone,
      hformula c t z hz ρ hcone⟩
  · intro ξ ε
    exact ShiftedBetaAlgebra.characterR_one K (KPRankOneRamifiedBeta.m K dx : ℂ) ξ ε
  · intro j u
    exact ShiftedBetaAlgebra.shiftedModel_one K (KPRankOneRamifiedBeta.m K dx : ℂ) j u
  · intro c j u hcu t z hz ρ hcone
    let Q := Complex.exp (-ρ*(Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))
    let qsize : ℝ := CubicUnitCharacters.residueCard K
    have hq : 1 < qsize := by
      dsimp only [qsize]
      exact_mod_cast (show 1 < CubicUnitCharacters.residueCard K from by
        have h : 2 ≤ CubicUnitCharacters.residueCard K := KPCubicUnitIndices.two_le_residueCard K
        omega)
    have hq0 := zero_lt_one.trans hq
    obtain ⟨hzlo,hzhi⟩ := RegulatedResidue.cube_root_norm_bounds qsize hq0 t z ρ hz
      hcone.2.2.1 hcone.2.2.2
    have hQn : Q ≠ 0 := Complex.exp_ne_zero _
    have hQnorm : ‖Q‖ = qsize.rpow (-ρ.re) := by
      rw [Complex.norm_exp]
      dsimp [Q]
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [Real.rpow_def_of_pos hq0,mul_comm]
    have hQA : Q-(CubicUnitCharacters.residueCard K : ℂ)⁻¹ ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have he := congrArg norm e
      have hlt : qsize⁻¹ < qsize.rpow (-ρ.re) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith [hcone.2.1])
      rw [hQnorm,norm_inv] at he
      have hnormq : ‖(CubicUnitCharacters.residueCard K : ℂ)‖ = qsize := by
        change ‖(qsize : ℂ)‖ = qsize
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0]
      rw [hnormq] at he
      linarith
    have hn (ε : CubicCharacters.Mu3) : ‖((ε : ℂˣ) : ℂ)*(z : ℂ)‖ = ‖(z : ℂ)‖ := by
      rw [norm_mul,Complex.norm_eq_one_of_mem_rootsOfUnity ε.property,one_mul]
    have hb (ε : CubicCharacters.Mu3) : 1-((ε : ℂˣ) : ℂ)*(z : ℂ) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have he := congrArg norm e
      rw [norm_one,hn] at he
      linarith
    have hbQ (ε : CubicCharacters.Mu3) : ((ε : ℂˣ) : ℂ)*(z : ℂ)-Q ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have he := congrArg norm e
      rw [hn,hQnorm] at he
      linarith
    have ev := ShiftedBetaAlgebra.shiftedModel_twice K (KPRankOneRamifiedBeta.m K dx : ℂ)
      (z : ℂ) Q z.ne_zero hQn j u hQA hb hbQ
    change _ = RatFunc.eval (RingHom.id ℂ) (z : ℂ)
      (RatFunc.eval (RingHom.id (RatFunc ℂ)) (RatFunc.C Q)
        (ShiftedBetaAlgebra.shiftedModel K (KPRankOneRamifiedBeta.m K dx : ℂ) j u))
    rw [ev,hformula c t z hz ρ hcone]
    have hj : KPCubicExpansion.valuationExponent K c = j := by
      have he := congrArg (KPCubicExpansion.valuationExponent K) hcu
      rw [KPCubicExpansion.valuationExponent_mul,KPCubicExpansion.valuationExponent_zpow,
        KPCubicExpansion.valuationExponent_uniformizer π hπ] at he
      have hu0 : KPCubicExpansion.valuationExponent K (KPRankOneCubicProjection.unitInclusion K u) = 0 :=
        KPCubicExpansion.valuationExponent_unit u
      rw [hu0,mul_one,add_zero] at he
      have hc0 : KPCubicExpansion.valuationExponent K (-c) = KPCubicExpansion.valuationExponent K c := by
        simp [KPCubicExpansion.valuationExponent,Units.val_neg,Valuation.map_neg]
      rw [hc0] at he
      exact he
    rw [hj]
    congr 1
    apply finsum_congr
    intro ξ
    apply finsum_congr
    intro ε
    rw [hcu,hθ,Units.val_mul,Units.val_zpow_eq_zpow_val,Units.val_mul]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.SixthRootParameterBaseChange
section







noncomputable section
namespace DedekindZetaZeroFree.KPActualResidueSources

theorem scaled_root_polynomial_ne_zero (α : ℂ) (hα : α ≠ 0)
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    p.eval₂ (RatFunc.C : ℂ →+* RatFunc ℂ) (RatFunc.C α * RatFunc.X) ≠ 0 := by
  have hx : Transcendental ℂ (RatFunc.C α * RatFunc.X : RatFunc ℂ) := by
    have h := (RatFunc.transcendental_X (K := ℂ)).aeval (Polynomial.C α * Polynomial.X)
      (by simp [hα]) (by simp [hα])
    simpa [Polynomial.aeval_def] using h
  intro he
  apply hp
  apply (transcendental_iff_injective.mp hx)
  simpa only [Polynomial.aeval_def, map_zero, RatFunc.algebraMap_eq_C] using he

theorem scaled_root_rational_denom_ne_zero (α : ℂ) (hα : α ≠ 0) (R : RatFunc ℂ) :
    R.denom.eval₂ (RatFunc.C : ℂ →+* RatFunc ℂ) (RatFunc.C α * RatFunc.X) ≠ 0 :=
  scaled_root_polynomial_ne_zero α hα R.denom (RatFunc.denom_ne_zero R)

end DedekindZetaZeroFree.KPActualResidueSources

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.LaurentComposition
section








open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPActualScalarBinding.ResidueSteps.Reverse
open KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPRankOneShellContinuation KPRankOneGenericComposition
open KPRankOneReverseRegulatorShells
open scoped TensorProduct
noncomputable section
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

private theorem rational_eq_of_regular_infinite
    (R T : RatFunc ℂ) (u : Set ℂ) (hu : u.Infinite)
    (he : ∀ w ∈ u, R.denom.eval w ≠ 0 ∧ T.denom.eval w ≠ 0 ∧
      RatFunc.eval (RingHom.id ℂ) w R = RatFunc.eval (RingHom.id ℂ) w T) : R=T := by
  have hp : R.num*T.denom=T.num*R.denom := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hu.mono
    intro w hw
    obtain ⟨hR,hT,h⟩ := he w hw
    simp only [RatFunc.eval,Polynomial.eval₂_id] at h
    change Polynomial.eval w (R.num*T.denom) = Polynomial.eval w (T.num*R.denom)
    simpa only [Polynomial.eval_mul] using (div_eq_div_iff hR hT).mp h
  have hh := (RatFunc.num_mul_eq_mul_denom_iff (RatFunc.denom_ne_zero T)).mp hp
  rwa [RatFunc.num_div_denom] at hh

private lemma scalar_regular (c : ℂ) (R : RatFunc ℂ) (w : ℂ)
    (hR : R.denom.eval w ≠ 0) :
    (c • R).denom.eval w ≠ 0 ∧
      RatFunc.eval (RingHom.id ℂ) w (c • R) = c * RatFunc.eval (RingHom.id ℂ) w R := by
  rw [RatFunc.smul_eq_C_mul]
  refine ⟨?_, by rw [RatFunc.eval_mul _ _ (by simp) hR, RatFunc.eval_C]; rfl⟩
  intro h
  have hh := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd (RatFunc.C c) R) h
  exact hR (by simpa using hh)

private lemma sum_regular {ι : Type*} (s : Finset ι) (a : ι → RatFunc ℂ) (w : ℂ)
    (ha : ∀ i ∈ s, (a i).denom.eval w ≠ 0) :
    (∑ i ∈ s, a i).denom.eval w ≠ 0 ∧
      RatFunc.eval (RingHom.id ℂ) w (∑ i ∈ s, a i) =
        ∑ i ∈ s, RatFunc.eval (RingHom.id ℂ) w (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hs,es⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hiR := ha i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨?_, by rw [RatFunc.eval_add _ _ hiR hs,es]⟩
    intro h
    apply mul_ne_zero hiR hs
    simpa only [Polynomial.eval_mul] using
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd (a i) (∑ j ∈ s,a j)) h

set_option maxHeartbeats 800000 in

private theorem rational_sum_scalar {ι V : Type*} [AddCommMonoid V] [Module ℂ V]
    (s : Finset ι) (a : ι → RatFunc ℂ) (M : ι → Module.End ℂ V) (c : RatFunc ℂ)
    (U : Set ℂ) (hU : U.Infinite)
    (ha : ∀ w ∈ U, ∀ i ∈ s, (a i).denom.eval w ≠ 0)
    (hc : ∀ w ∈ U, c.denom.eval w ≠ 0)
    (hn : ∀ w ∈ U, (∑ i ∈ s, RatFunc.eval (RingHom.id ℂ) w (a i) • M i) =
      RatFunc.eval (RingHom.id ℂ) w c • LinearMap.id) :
    (∑ i ∈ s, a i • (M i).baseChange (RatFunc ℂ)) = c • LinearMap.id := by
  classical
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let b := Module.Free.chooseBasis ℂ V
  let e := TensorProduct.equivFinsuppOfBasisRight (M := RatFunc ℂ) b
  apply TensorProduct.AlgebraTensorModule.ext
  intro f v
  suffices h : (∑ i ∈ s, a i • (M i).baseChange (RatFunc ℂ)) (1 ⊗ₜ[ℂ] v) =
      (c • LinearMap.id) (1 ⊗ₜ[ℂ] v) by
    calc
      _ = f • (∑ i ∈ s, a i • (M i).baseChange (RatFunc ℂ)) (1 ⊗ₜ[ℂ] v) := by
        rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      _ = f • (c • LinearMap.id) (1 ⊗ₜ[ℂ] v) := congrArg (fun x => f • x) h
      _ = _ := by rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  apply e.injective
  ext j
  change (e ((∑ i ∈ s, a i • (M i).baseChange (RatFunc ℂ)) (1 ⊗ₜ[ℂ] v))) j =
    (e ((c • LinearMap.id) (1 ⊗ₜ[ℂ] v))) j
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul,mul_one, map_sum, LinearMap.id_apply,
    Finsupp.finsetSum_apply,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  dsimp only [e]
  simp only [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  apply rational_eq_of_regular_infinite _ _ U hU
  intro w hw
  have hs := sum_regular s (fun i => (b.repr (M i v)) j • a i) w
    (fun i hi => (scalar_regular _ _ _ (ha w hw i hi)).1)
  have ht := scalar_regular ((b.repr v) j) c w (hc w hw)
  refine ⟨hs.1,ht.1,?_⟩
  rw [hs.2,ht.2]
  have hev : (∑ i ∈ s, RatFunc.eval (RingHom.id ℂ) w ((b.repr (M i v)) j • a i)) =
      ∑ i ∈ s, (b.repr (M i v)) j * RatFunc.eval (RingHom.id ℂ) w (a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (scalar_regular _ _ _ (ha w hw i hi)).2
  rw [hev]
  have hh := congrArg (fun L : Module.End ℂ V => (b.repr (L v)) j) (hn w hw)
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sum,map_smul,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,mul_comm] using hh

private lemma product_regular (a b : RatFunc ℂ) (w : ℂ)
    (ha : a.denom.eval w ≠ 0) (hb : b.denom.eval w ≠ 0) :
    (a*b).denom.eval w ≠ 0 := by
  intro h
  apply mul_ne_zero ha hb
  simpa only [Polynomial.eval_mul] using
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h

private theorem rational_rectangular_composition {ι κ V W : Type*}
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (s : Finset ι) (t : Finset κ) (a : ι → RatFunc ℂ) (b : κ → RatFunc ℂ)
    (A : ι → V →ₗ[ℂ] W) (B : κ → W →ₗ[ℂ] V) (c : RatFunc ℂ)
    (U : Set ℂ) (hU : U.Infinite)
    (ha : ∀ w ∈ U, ∀ i ∈ s, (a i).denom.eval w ≠ 0)
    (hb : ∀ w ∈ U, ∀ j ∈ t, (b j).denom.eval w ≠ 0)
    (hc : ∀ w ∈ U, c.denom.eval w ≠ 0)
    (hn : ∀ w ∈ U,
      (∑ j ∈ t, RatFunc.eval (RingHom.id ℂ) w (b j) • B j).comp
        (∑ i ∈ s, RatFunc.eval (RingHom.id ℂ) w (a i) • A i) =
      RatFunc.eval (RingHom.id ℂ) w c • LinearMap.id) :
    (∑ j ∈ t, b j • (B j).baseChange (RatFunc ℂ)).comp
      (∑ i ∈ s, a i • (A i).baseChange (RatFunc ℂ)) = c • LinearMap.id := by
  classical
  have hh := rational_sum_scalar (t ×ˢ s) (fun ji => b ji.1 * a ji.2)
    (fun ji => (B ji.1).comp (A ji.2)) c U hU
    (fun w hw ji hji => product_regular _ _ w
      (hb w hw ji.1 (Finset.mem_product.mp hji).1)
      (ha w hw ji.2 (Finset.mem_product.mp hji).2)) hc ?_
  · apply LinearMap.ext
    intro v
    have hhv := LinearMap.congr_fun hh v
    simp only [Finset.sum_product,LinearMap.comp_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.id_apply,map_sum,map_smul,Finset.smul_sum,
      smul_smul,LinearMap.baseChange_comp] at hhv ⊢
    rw [Finset.sum_comm]
    simpa only [mul_comm] using hhv
  · intro w hw
    have he (ji : κ × ι) (hji : ji ∈ t ×ˢ s) :
        RatFunc.eval (RingHom.id ℂ) w (b ji.1 * a ji.2) =
          RatFunc.eval (RingHom.id ℂ) w (b ji.1) * RatFunc.eval (RingHom.id ℂ) w (a ji.2) :=
      RatFunc.eval_mul _ _ (hb w hw ji.1 (Finset.mem_product.mp hji).1)
        (ha w hw ji.2 (Finset.mem_product.mp hji).2)
    rw [Finset.sum_congr rfl (fun ji hji => congrArg (fun z => z • ((B ji.1).comp (A ji.2))) (he ji hji))]
    apply LinearMap.ext
    intro v
    have hhv := LinearMap.congr_fun (hn w hw) v
    simp only [Finset.sum_product,LinearMap.comp_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.id_apply,map_sum,map_smul,Finset.smul_sum,
      smul_smul] at hhv ⊢
    rw [Finset.sum_comm]
    simpa only [mul_comm] using hhv

 def Numeric (w : ℂ) (R : RatFunc ℂ) (c : ℂ) : Prop :=
  R.denom.eval w ≠ 0 ∧ RatFunc.eval (RingHom.id ℂ) w R = c
private lemma numeric_const (w c : ℂ) : Numeric w (RatFunc.C c) c := by simp [Numeric]
private lemma numeric_X (w : ℂ) : Numeric w RatFunc.X w := by simp [Numeric]
private lemma numeric_mul {w a b : ℂ} {A B : RatFunc ℂ}
    (ha : Numeric w A a) (hb : Numeric w B b) : Numeric w (A*B) (a*b) := by
  refine ⟨?_, by rw [RatFunc.eval_mul _ _ ha.1 hb.1,ha.2,hb.2]⟩
  intro h
  apply mul_ne_zero ha.1 hb.1
  simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd A B) h
private lemma numeric_add {w a b : ℂ} {A B : RatFunc ℂ}
    (ha : Numeric w A a) (hb : Numeric w B b) : Numeric w (A+B) (a+b) := by
  refine ⟨?_, by rw [RatFunc.eval_add _ _ ha.1 hb.1,ha.2,hb.2]⟩
  intro h
  apply mul_ne_zero ha.1 hb.1
  simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd A B) h
private lemma numeric_sub {w a b : ℂ} {A B : RatFunc ℂ}
    (ha : Numeric w A a) (hb : Numeric w B b) : Numeric w (A-B) (a-b) := by
  simpa [sub_eq_add_neg] using numeric_add ha (numeric_mul (numeric_const w (-1)) hb)
private lemma numeric_inv {w a : ℂ} {A : RatFunc ℂ}
    (ha : Numeric w A a) (ha0 : a ≠ 0) : Numeric w A⁻¹ a⁻¹ := by
  have hA0 : A ≠ 0 := by intro h; subst A; simp [Numeric] at ha; exact ha0 ha.symm
  have hi : A⁻¹.denom.eval w ≠ 0 := by
    intro h
    have hn := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd A) h
    apply ha0
    rw [← ha.2,RatFunc.eval,Polynomial.eval₂_id,hn,zero_div]
  refine ⟨hi,?_⟩
  have he := RatFunc.eval_mul (RingHom.id ℂ) w ha.1 hi
  rw [mul_inv_cancel₀ hA0,RatFunc.eval_one,ha.2] at he
  exact eq_inv_of_mul_eq_one_right he.symm
private lemma numeric_pow {w a : ℂ} {A : RatFunc ℂ}
    (ha : Numeric w A a) (n : ℕ) : Numeric w (A^n) (a^n) := by
  induction n with
  | zero => simpa using numeric_const w 1
  | succ n hn => simpa [pow_succ] using numeric_mul hn ha
private lemma numeric_zpow {w a : ℂ} {A : RatFunc ℂ}
    (ha : Numeric w A a) (ha0 : a ≠ 0) (n : ℤ) : Numeric w (A^n) (a^n) := by
  cases n with
  | ofNat n => simpa using numeric_pow ha n
  | negSucc n => simpa [zpow_negSucc,← inv_pow] using numeric_pow (numeric_inv ha ha0) (n+1)

private theorem actual_rational_coefficient_numeric
    (α w : ℂ) (r₀ : ℂˣ) (hr₀ : (r₀ : ℂ) = α*w)
    (ε : Sign) (hd : denominator (KPExceptionalRaw.LocalField F q) ε (additiveParameter F q r₀) ≠ 0)
    (n : ℤ) :
    Numeric w
      ((rationalDenominator (KPExceptionalRaw.LocalField F q) ε (RatFunc.C α*RatFunc.X))⁻¹ *
        (if ε = .plus then RatFunc.C α*RatFunc.X else (RatFunc.C α*RatFunc.X)⁻¹)^n)
      ((denominator (KPExceptionalRaw.LocalField F q) ε (additiveParameter F q r₀))⁻¹ *
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε (additiveParameter F q r₀) : ℂ)^n) := by
  have hv : Numeric w (RatFunc.C α*RatFunc.X) (r₀ : ℂ) := by
    rw [hr₀]; exact numeric_mul (numeric_const w α) (numeric_X w)
  have hi := numeric_inv hv r₀.ne_zero
  have hroot := root_parameter_additiveParameter F q r₀
  have hdv : Numeric w (rationalDenominator (KPExceptionalRaw.LocalField F q) ε (RatFunc.C α*RatFunc.X))
      (denominator (KPExceptionalRaw.LocalField F q) ε (additiveParameter F q r₀)) := by
    cases ε
    · simpa only [KPRankOneGenericComposition.rationalDenominator,map_one,denominator,ite_true,KPRankOneRootParameter.t,hroot] using
        numeric_sub (numeric_const w 1)
          (numeric_mul (numeric_const w (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ)⁻¹) (numeric_pow hv 6))
    · simpa only [KPRankOneGenericComposition.rationalDenominator,map_one,denominator,show Sign.minus ≠ Sign.plus from by decide,ite_false,hroot] using
        numeric_sub (numeric_const w 1)
          (numeric_mul (numeric_const w (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ)) (numeric_pow hi 6))
  apply numeric_mul (numeric_inv hdv hd)
  have hunit : (evaluationUnit (KPExceptionalRaw.LocalField F q) ε (additiveParameter F q r₀) : ℂ) =
      if ε = .plus then (r₀ : ℂ) else (r₀ : ℂ)⁻¹ := by
    cases ε <;> simp [evaluationUnit,rUnit,hroot]
  rw [hunit]
  cases ε
  · simpa using numeric_zpow hv r₀.ne_zero n
  · simpa using numeric_zpow hi (inv_ne_zero r₀.ne_zero) n

private theorem both_standard_denominators_regular
    (α w : ℂ) (hα : α^6=(residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ))
    (hw0 : w ≠ 0) (hw6 : w^6 ≠ 1) :
    ∃ r₀ : ℂˣ, (r₀ : ℂ)=α*w ∧
      denominator (KPExceptionalRaw.LocalField F q) .plus (additiveParameter F q r₀) ≠ 0 ∧
      denominator (KPExceptionalRaw.LocalField F q) .minus (additiveParameter F q r₀) ≠ 0 := by
  have hq0 : (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (KPExceptionalRaw.LocalField F q))))).ne'
  have hα0 : α ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at hα
    exact hq0 hα.symm
  let r₀ := Units.mk0 (α*w) (mul_ne_zero hα0 hw0)
  have hroot := root_parameter_additiveParameter F q r₀
  have h6 : (r₀ : ℂ)^6 = (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ)*w^6 := by
    change (α*w)^6 = _
    rw [mul_pow,hα]
  have h6ne : (r₀ : ℂ)^6 ≠ (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ) := by
    rw [h6]
    intro he
    exact hw6 ((mul_left_cancel₀ hq0) (by simpa using he))
  refine ⟨r₀,rfl,?_,?_⟩
  · simp only [denominator,ite_true, KPRankOneRootParameter.t,hroot]
    apply sub_ne_zero.mpr
    intro he
    apply h6ne
    exact ((inv_mul_eq_one₀ hq0).mp he.symm).symm
  · simp only [denominator,show Sign.minus ≠ Sign.plus from by decide,ite_false,hroot]
    apply sub_ne_zero.mpr
    intro he
    apply h6ne
    have he' : (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ)*((r₀ : ℂ)^6)⁻¹ = 1 := by
      simpa only [inv_pow] using he.symm
    exact ((mul_inv_eq_one₀ (pow_ne_zero _ r₀.ne_zero)).mp he').symm

private theorem scalar_regular_locus_infinite
    (C : RatFunc ℂ) :
    {w : ℂ | w ≠ 0 ∧ w^6 ≠ 1 ∧ C.denom.eval w ≠ 0}.Infinite := by
  let bad : Set ℂ := {0} ∪ {w | w^6=1} ∪ {w | C.denom.IsRoot w}
  have hp : (Polynomial.X^6-1 : Polynomial ℂ) ≠ 0 := by
    intro he
    have hv := congrArg (Polynomial.eval (0 : ℂ)) he
    norm_num at hv
  have hroots : {w : ℂ | w^6=1}.Finite := by
    convert Polynomial.finite_setOfPred_isRoot hp using 1
    ext w
    simp [Polynomial.IsRoot,sub_eq_zero]
  have hb : bad.Finite := ((Set.finite_singleton 0).union hroots).union
    (Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero C))
  have hi := Set.infinite_univ.sdiff hb
  apply hi.mono
  intro w hw
  rcases hw with ⟨_,hw⟩
  exact ⟨fun h => hw (Or.inl (Or.inl h)),
    fun h => hw (Or.inl (Or.inr h)),fun h => hw (Or.inr h)⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in

theorem rational_composition_of_regular_values
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    (α : ℂ) (hα : α ^ 6 = (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ))
    (J : CompactOpenLevel (KPExceptionalRaw.ActualCover F ζ hζ q))
    (p : LevelLaurentOperator (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus)
    (pRev : LevelLaurentOperator (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus)
    (C : RatFunc ℂ) (ε : Sign)
    (hn : ∀ w : ℂ, w ≠ 0 → w ^ 6 ≠ 1 → C.denom.eval w ≠ 0 →
      ∀ r₀ : ℂˣ, (r₀ : ℂ) = α * w →
      if ε = .plus then
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
          (additiveParameter F q r₀)).comp
          (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
            (additiveParameter F q r₀)) =
          RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id
      else
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
          (additiveParameter F q r₀)).comp
          (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
            (additiveParameter F q r₀)) =
          RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id) :
    if ε = .plus then
      (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
        (RatFunc.C α * RatFunc.X)).comp
        (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
          (RatFunc.C α * RatFunc.X)) = C • LinearMap.id
    else
      (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
        (RatFunc.C α * RatFunc.X)).comp
        (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
          (RatFunc.C α * RatFunc.X)) = C • LinearMap.id := by
  classical
  let v : RatFunc ℂ := RatFunc.C α*RatFunc.X
  let a : ℤ → RatFunc ℂ := fun n =>
    (rationalDenominator (KPExceptionalRaw.LocalField F q) .plus v)⁻¹ * v^n
  let b : ℤ → RatFunc ℂ := fun n =>
    (rationalDenominator (KPExceptionalRaw.LocalField F q) .minus v)⁻¹ * v⁻¹^n
  let U : Set ℂ := {w | w ≠ 0 ∧ w^6 ≠ 1 ∧ C.denom.eval w ≠ 0}
  have hU : U.Infinite := scalar_regular_locus_infinite C
  have hr (w : ℂ) (hw : w ∈ U) := both_standard_denominators_regular F q α w hα hw.1 hw.2.1
  have ha : ∀ w ∈ U, ∀ n ∈ p.support, (a n).denom.eval w ≠ 0 := by
    intro w hw n _
    obtain ⟨r₀,he,hp,hm⟩ := hr w hw
    exact (actual_rational_coefficient_numeric F q α w r₀ he .plus hp n).1
  have hb : ∀ w ∈ U, ∀ n ∈ pRev.support, (b n).denom.eval w ≠ 0 := by
    intro w hw n _
    obtain ⟨r₀,he,hp,hm⟩ := hr w hw
    exact (actual_rational_coefficient_numeric F q α w r₀ he .minus hm n).1
  cases ε with
  | plus =>
    have hn' : ∀ w : ℂ, w ≠ 0 → w^6 ≠ 1 → C.denom.eval w ≠ 0 →
        ∀ r₀ : ℂˣ, (r₀ : ℂ) = α*w →
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
          (additiveParameter F q r₀)).comp
          (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
            (additiveParameter F q r₀)) =
          RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id := by
      intro w hw hw6 hC r₀ hr₀
      simpa only [ite_true] using hn w hw hw6 hC r₀ hr₀
    have hspec : ∀ w ∈ U,
        (∑ j ∈ pRev.support, RatFunc.eval (RingHom.id ℂ) w (b j) • pRev j).comp
          (∑ i ∈ p.support, RatFunc.eval (RingHom.id ℂ) w (a i) • p i) =
        RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id := by
      intro w hw
      obtain ⟨r₀,he,hp,hm⟩ := hr w hw
      have ea (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (a n) =
          (denominator (KPExceptionalRaw.LocalField F q) .plus (additiveParameter F q r₀))⁻¹ *
            (evaluationUnit (KPExceptionalRaw.LocalField F q) .plus (additiveParameter F q r₀) : ℂ)^n :=
        (actual_rational_coefficient_numeric F q α w r₀ he .plus hp n).2
      have eb (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (b n) =
          (denominator (KPExceptionalRaw.LocalField F q) .minus (additiveParameter F q r₀))⁻¹ *
            (evaluationUnit (KPExceptionalRaw.LocalField F q) .minus (additiveParameter F q r₀) : ℂ)^n :=
        (actual_rational_coefficient_numeric F q α w r₀ he .minus hm n).2
      have ep : (∑ n ∈ p.support, RatFunc.eval (RingHom.id ℂ) w (a n) • p n) =
          continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
            (additiveParameter F q r₀) := by
        simp only [ea,continuedLevel,evaluate,Finsupp.sum,Finset.smul_sum,smul_smul]
      have em : (∑ n ∈ pRev.support, RatFunc.eval (RingHom.id ℂ) w (b n) • pRev n) =
          continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
            (additiveParameter F q r₀) := by
        simp only [eb,continuedLevel,evaluate,Finsupp.sum,Finset.smul_sum,smul_smul]
      rw [ep,em]
      exact hn' w hw.1 hw.2.1 hw.2.2 r₀ he
    have hh := rational_rectangular_composition p.support pRev.support a b p pRev
      C U hU ha hb (fun _ hw => hw.2.2) hspec
    simp only [ite_true]
    simpa only [rationalStandard,Finsupp.sum,Finset.smul_sum,smul_smul,
      ite_true,ite_eq_right (show Sign.minus ≠ Sign.plus from by decide)] using hh
  | minus =>
    have hn' : ∀ w : ℂ, w ≠ 0 → w^6 ≠ 1 → C.denom.eval w ≠ 0 →
        ∀ r₀ : ℂˣ, (r₀ : ℂ) = α*w →
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
          (additiveParameter F q r₀)).comp
          (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
            (additiveParameter F q r₀)) =
          RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id := by
      intro w hw hw6 hC r₀ hr₀
      simpa only [show Sign.minus ≠ Sign.plus from by decide, ite_false] using hn w hw hw6 hC r₀ hr₀
    have hspec : ∀ w ∈ U,
        (∑ j ∈ p.support, RatFunc.eval (RingHom.id ℂ) w (a j) • p j).comp
          (∑ i ∈ pRev.support, RatFunc.eval (RingHom.id ℂ) w (b i) • pRev i) =
        RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id := by
      intro w hw
      obtain ⟨r₀,he,hp,hm⟩ := hr w hw
      have ea (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (a n) =
          (denominator (KPExceptionalRaw.LocalField F q) .plus (additiveParameter F q r₀))⁻¹ *
            (evaluationUnit (KPExceptionalRaw.LocalField F q) .plus (additiveParameter F q r₀) : ℂ)^n :=
        (actual_rational_coefficient_numeric F q α w r₀ he .plus hp n).2
      have eb (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (b n) =
          (denominator (KPExceptionalRaw.LocalField F q) .minus (additiveParameter F q r₀))⁻¹ *
            (evaluationUnit (KPExceptionalRaw.LocalField F q) .minus (additiveParameter F q r₀) : ℂ)^n :=
        (actual_rational_coefficient_numeric F q α w r₀ he .minus hm n).2
      have ep : (∑ n ∈ p.support, RatFunc.eval (RingHom.id ℂ) w (a n) • p n) =
          continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .plus p
            (additiveParameter F q r₀) := by
        simp only [ea,continuedLevel,evaluate,Finsupp.sum,Finset.smul_sum,smul_smul]
      have em : (∑ n ∈ pRev.support, RatFunc.eval (RingHom.id ℂ) w (b n) • pRev n) =
          continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J .minus pRev
            (additiveParameter F q r₀) := by
        simp only [eb,continuedLevel,evaluate,Finsupp.sum,Finset.smul_sum,smul_smul]
      rw [ep,em]
      exact hn' w hw.1 hw.2.1 hw.2.2 r₀ he
    have hh := rational_rectangular_composition pRev.support p.support b a pRev p
      C U hU hb ha (fun _ hw => hw.2.2) hspec
    simp only [show Sign.minus ≠ Sign.plus from by decide, ite_false]
    simpa only [rationalStandard,Finsupp.sum,Finset.smul_sum,smul_smul,
      ite_true,ite_eq_right (show Sign.minus ≠ Sign.plus from by decide)] using hh

end
end DedekindZetaZeroFree.KPActualScalarBinding.ResidueSteps.Reverse

end
