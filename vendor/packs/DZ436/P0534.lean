-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0507
public import DZ436.P0488
public import DZ436.P0394
public import DZ436.P0362
public import DZ436.P0505
public import DZ436.P0327
public import DZ436.P0442
public import DZ436.P0270
public import DZ436.P0248
public import DZ436.P0455
public import DZ436.P0323
public import DZ436.P0395
public import DZ436.P0344
public import DZ436.P0484
public import DZ436.P0292
public import DZ436.P0388
public import DZ436.P0365
public import DZ436.P0381
public import DZ436.P0468
public import DZ436.P0492
public import DZ436.P0311

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.NormalSeries
section






noncomputable section
open scoped Classical NumberField NNReal BigOperators Manifold ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualChamberNormalSeries

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S)

def E (s : ℂ) (g : G F ζ hζ) : ℂ := ∑' q : Q F, term F ζ hζ U ι f q s g

set_option maxHeartbeats 1200000 in
private theorem scalar_normal_majorant
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V)
    (A : Set (G F ζ hζ)) (hA : IsCompact A) :
    ∃ b : Q F → ℝ≥0, Summable (fun q => (b q : ℝ)) ∧
      ∀ q s, s ∈ K → ∀ g ∈ A, ‖term F ζ hζ U ι f q s g‖ ≤ (b q : ℝ) := by
  let B := Module.finBasis ℂ S
  have hKΩ : K ⊆ KPContinuation.spectralDomain := by
    intro s hs
    have hh := hKV hs
    change (1 : ℝ) / 3 < s.re at hh
    change -(1 : ℝ) / 6 < s.re
    linarith
  have hcoef : ∀ i : Fin (Module.finrank ℂ S), ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ K, ‖B.repr (f s) i‖ ≤ C := by
    intro i
    have hcont : ContinuousOn (fun s => B.repr (f s) i) K :=
      (B.coord i).continuous_of_finiteDimensional.comp_continuousOn
        (hf.continuousOn.mono hKΩ)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨max 0 C, le_max_left _ _, fun s hs => (hC s hs).trans (le_max_right _ _)⟩
  choose C hC hCb using hcoef
  let K₀ := (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K
  have hK₀ : KPLiteralRaw.IwasawaCompact F ζ hζ K₀ :=
    ⟨(KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).compact,
      (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).decomposition,
      KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ⟩
  have hmajor : ∀ i : Fin (Module.finrank ℂ S), ∃ b : Q F → ℝ,
      Summable b ∧ ∀ q s, s ∈ K → ∀ g ∈ A,
        ‖KPContActualSphericalFlatStage.L F ζ hζ U ι s (B i) (lift F ζ hζ q * g)‖ ≤ b q := by
    intro i
    obtain ⟨φ, hφ⟩ := KPContinuation.ChamberFlatSource.actual_fixedVector_flat F ζ hζ U ι (B i)
    obtain ⟨b, hb, hbound⟩ := KPLiteralChamber.chamber_scalar_compact_majorants
      F ζ hζ K₀ hK₀ φ K hK hKV A hA
    refine ⟨b, hb, ?_⟩
    intro q s hs g hg
    have hl : lift F ζ hζ q = KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) := by
      unfold lift KPContFlatRationalCosetCovariance.matrixRationalHom
      change KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F
          (Quotient.out q)) = _
      rw [KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_lift]
      exact (KPLiteralExceptionalResidue.rationalLift_eq_constructed F ζ hζ (Quotient.out q)).symm
    rw [hl, ← hφ]
    exact hbound q s hs g hg
  choose b hb hbound using hmajor
  let major : Q F → ℝ≥0 := fun q => ⟨∑ i, C i * |b i q|,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hC i) (abs_nonneg _))⟩
  refine ⟨major, ?_, ?_⟩
  · change Summable (fun q => ∑ i : Fin (Module.finrank ℂ S), C i * |b i q|)
    exact summable_sum (fun i _ => (hb i).abs.mul_left (C i))
  · intro q s hs g hg
    have heq : term F ζ hζ U ι f q s g = ∑ i,
        B.repr (f s) i * KPContActualSphericalFlatStage.L F ζ hζ U ι s (B i) (lift F ζ hζ q * g) := by
      unfold term
      conv_lhs => rw [← B.sum_repr (f s)]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_mul (hCb i s hs) ((hbound i q s hs g hg).trans (le_abs_self _))
      (norm_nonneg _) (hC i)

private theorem term_holomorphic
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (g : G F ζ hζ) :
    DifferentiableOn ℂ (fun s => term F ζ hζ U ι f q s g) KPContinuation.spectralDomain := by
  let ev : S →ₗ[ℂ] ℂ :=
    (LinearMap.proj (lift F ζ hζ q * g)).comp
      (KPContActualSphericalFlatStage.L F ζ hζ U ι 0)
  have hev : DifferentiableOn ℂ (fun s => ev (f s)) KPContinuation.spectralDomain :=
    ((⟨ev, ev.continuous_of_finiteDimensional⟩ : S →L[ℂ] ℂ).differentiable.comp_differentiableOn hf)
  have heq : (fun s => term F ζ hζ U ι f q s g) = fun s =>
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ (lift F ζ hζ q * g) : ℂ)) *
        ev (f s) := by
    funext s
    simp only [term, ev, LinearMap.comp_apply, LinearMap.proj_apply,
      KPContFlatCommonLevelKernel.L_formula, zero_mul, Complex.exp_zero, one_mul]
  rw [heq]
  exact (Differentiable.differentiableOn (by fun_prop)).mul hev

private theorem term_continuous (q : Q F) (s : ℂ) :
    Continuous (term F ζ hζ U ι f q s) := by
  obtain ⟨φ, hφ⟩ := KPContinuation.ChamberFlatSource.actual_fixedVector_flat F ζ hζ U ι (f s)
  have hc : Continuous (fun g : G F ζ hζ => φ.val s (lift F ζ hζ q * g)) :=
    ((φ.property.1 s).1.1).comp (continuous_const.mul continuous_id)
  simp only [hφ] at hc
  exact hc

private theorem series_continuous
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (s : ℂ) (hs : s ∈ V) :
    Continuous (E F ζ hζ U ι f s) := by
  letI : LocallyCompactSpace (G F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨A, hA, hAg⟩ := exists_compact_mem_nhds g
  obtain ⟨b, hb, hbound⟩ := scalar_normal_majorant F ζ hζ U ι f hf
    {s} isCompact_singleton (by rintro z rfl; exact hs) A hA
  have hc := continuousOn_tsum (fun q => (term_continuous F ζ hζ U ι f q s).continuousOn)
    hb (fun q x hx => hbound q s rfl x hx)
  exact hc.continuousAt hAg

set_option maxHeartbeats 1200000 in
private theorem parameter_normal_majorant
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V)
    (A : Set (G F ζ hζ)) (hA : IsCompact A) :
    ∃ b : Q F → ℝ≥0, Summable (fun q => (b q : ℝ)) ∧
      ∀ q s, s ∈ K → ∀ g ∈ A,
        ‖mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s g‖ ≤ (b q : ℝ) := by
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open KPChamberL2Defect.chamber_isOpen hKV
  obtain ⟨b, hb, hbound⟩ := scalar_normal_majorant F ζ hζ U ι f hf
    (Metric.cthickening r K) hK.cthickening hrV A hA
  let d : ℝ≥0 := ⟨(k.factorial : ℝ) / r^k, div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _)⟩
  refine ⟨fun q => d * b q, hb.mul_left _, ?_⟩
  intro q s hs g hg
  have hball : Metric.closedBall s r ⊆ KPContinuation.spectralDomain := by
    intro z hz
    have hzV := hrV (Metric.closedBall_subset_cthickening hs r hz)
    change -(1 : ℝ)/6 < z.re
    change (1 : ℝ)/3 < z.re at hzV
    linarith
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    ((term_holomorphic F ζ hζ U ι f hf q g).diffContOnCl_ball hball)
    (fun z hz => hbound q z (Metric.closedBall_subset_cthickening hs r
      (Metric.sphere_subset_closedBall hz)) g hg)
  change ‖iteratedDerivWithin k (fun z => term F ζ hζ U ι f q z g) V s‖ ≤ _
  rw [iteratedDerivWithin_of_isOpen KPChamberL2Defect.chamber_isOpen (hKV hs)]
  change ‖iteratedDeriv k (fun z => term F ζ hζ U ι f q z g) s‖ ≤
    ((k.factorial : ℝ)/r^k) * (b q : ℝ)
  exact hc.trans_eq (by ring)

private theorem word_left_translate (w : Word F) (u : G F ζ hζ → ℂ) (a g : G F ζ hζ) :
    rightWord F ζ hζ w (fun x => u (a*x)) g = rightWord F ζ hζ w u (a*g) := by
  induction w generalizing u g with
  | nil => rfl
  | cons b w ih =>
    simp only [rightWord, List.foldr_cons, KPMsGreenFlux.rightDerivative]
    congr 1
    funext t
    change rightWord F ζ hζ w (fun x => u (a*x)) _ = rightWord F ζ hζ w u _
    rw [ih, mul_assoc]

set_option maxHeartbeats 1600000 in
private theorem spatial_normal_majorant
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (w : Word F) (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V)
    (A : Set (G F ζ hζ)) (hA : IsCompact A) :
    ∃ b : Q F → ℝ≥0, Summable (fun q => (b q : ℝ)) ∧
      ∀ q s, s ∈ K → ∀ g ∈ A, ‖mixedJet F ζ hζ (term F ζ hζ U ι f q) 0 w s g‖ ≤ (b q : ℝ) := by
  let B := Module.finBasis ℂ S
  have hKΩ : K ⊆ KPContinuation.spectralDomain := by
    intro s hs; have hh := hKV hs; change (1 : ℝ)/3 < s.re at hh
    change -(1 : ℝ)/6 < s.re; linarith
  have hcoef : ∀ i : Fin (Module.finrank ℂ S), ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ‖B.repr (f s) i‖ ≤ C := by
    intro i
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      ((B.coord i).continuous_of_finiteDimensional.comp_continuousOn (hf.continuousOn.mono hKΩ))
    exact ⟨max 0 C, le_max_left _ _, fun s hs => (hC s hs).trans (le_max_right _ _)⟩
  choose C hC hCb using hcoef
  obtain ⟨n,a,j,_,heq⟩ := KPContinuation.ChamberFlatSource.actual_rightWord_jet_expansion_uniform F ζ hζ w
  let K₀ := (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K
  have hK₀ : KPLiteralRaw.IwasawaCompact F ζ hζ K₀ :=
    ⟨(KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).compact,
      (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).decomposition,
      KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ⟩
  have hmajor : ∀ ij : Fin n × Fin (Module.finrank ℂ S), ∃ b : Q F → ℝ, Summable b ∧
      ∀ q s, s ∈ K → ∀ g ∈ A, ‖KPLiteralChamber.rightJet F ζ hζ (j ij.1)
        (KPContActualSphericalFlatStage.L F ζ hζ U ι s (B ij.2)) (lift F ζ hζ q*g)‖ ≤ b q := by
    intro ij
    obtain ⟨φ,hφ⟩ := KPContinuation.ChamberFlatSource.actual_fixedVector_flat F ζ hζ U ι (B ij.2)
    obtain ⟨b,hb,hh⟩ := KPLiteralChamber.chamber_jet_majorants F ζ hζ K₀ hK₀ φ K hK hKV A hA (j ij.1)
    refine ⟨b,hb,?_⟩
    intro q s hs g hg
    have hl : lift F ζ hζ q = KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) := by
      unfold lift KPContFlatRationalCosetCovariance.matrixRationalHom
      change KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F (Quotient.out q)) = _
      rw [KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_lift]
      exact (KPLiteralExceptionalResidue.rationalLift_eq_constructed F ζ hζ (Quotient.out q)).symm
    have h := hh q s hs g hg
    rw [KPLiteralChamber.rightJet_compactExtension_rational_eq] at h
    have hfun : φ.val s = KPContActualSphericalFlatStage.L F ζ hζ U ι s (B ij.2) := funext (hφ s)
    simpa only [← hl, hfun] using h
  choose b hb hbound using hmajor
  let major : Q F → ℝ≥0 := fun q => ⟨∑ ij : Fin n × Fin (Module.finrank ℂ S),
    ‖a ij.1‖ * C ij.2 * |b ij q|,
    Finset.sum_nonneg (fun ij _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hC _)) (abs_nonneg _))⟩
  refine ⟨major, ?_, ?_⟩
  · exact summable_sum (fun ij _ => (hb ij).abs.mul_left (‖a ij.1‖ * C ij.2))
  · intro q s hs g hg
    obtain ⟨φ,hφ⟩ := KPContinuation.ChamberFlatSource.actual_fixedVector_flat F ζ hζ U ι (f s)
    have hfun : φ.val s = KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s) := funext (hφ s)
    change ‖rightWord F ζ hζ w (fun x => KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s) (lift F ζ hζ q*x)) g‖ ≤ _
    rw [word_left_translate]
    change ‖w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v)
      (KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)) (lift F ζ hζ q*g)‖ ≤ _
    rw [← hfun, heq]
    have hj (i : Fin n) : KPLiteralChamber.rightJet F ζ hζ (j i) (φ.val s) (lift F ζ hζ q*g) =
        ∑ l, B.repr (f s) l * KPLiteralChamber.rightJet F ζ hζ (j i)
          (KPContActualSphericalFlatStage.L F ζ hζ U ι s (B l)) (lift F ζ hζ q*g) := by
      rw [hfun]
      have hsmooth (l : Fin (Module.finrank ℂ S)) : ContDiffAt ℝ ((j i).1 : WithTop ℕ∞)
          (fun x => KPContActualSphericalFlatStage.L F ζ hζ U ι s (B l)
            ((lift F ζ hζ q*g)*KPGlobalResidualConstruction.archChart F ζ hζ x))
            (KPGlobalResidualConstruction.archBase F) := by
        obtain ⟨ψ,hψ⟩ := KPContinuation.ChamberFlatSource.actual_fixedVector_flat F ζ hζ U ι (B l)
        have hbase : KPGlobalResidualConstruction.archBase F ∈ KPGlobalResidualConstruction.archDomain F := by
          intro w; simp [KPGlobalResidualConstruction.archBase]
        have hh : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
            (fun x => ψ.val s ((lift F ζ hζ q*g)*KPGlobalResidualConstruction.archChart F ζ hζ x))
            (KPGlobalResidualConstruction.archBase F) :=
          ((ψ.property.1 s).1.2.1 (lift F ζ hζ q*g)).contDiffAt
            ((KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).mem_nhds hbase)
        have hh' := hh.of_le (show ((j i).1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
        simpa only [hψ] using hh'
      unfold KPLiteralChamber.rightJet
      have hsum : (fun x => KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
          ((lift F ζ hζ q*g)*KPGlobalResidualConstruction.archChart F ζ hζ x)) =
          fun x => ∑ l, B.repr (f s) l * KPContActualSphericalFlatStage.L F ζ hζ U ι s (B l)
            ((lift F ζ hζ q*g)*KPGlobalResidualConstruction.archChart F ζ hζ x) := by
        funext x
        conv_lhs => rw [← B.sum_repr (f s)]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum]
      have hsm (l : Fin (Module.finrank ℂ S)) : ContDiffAt ℝ ((j i).1 : WithTop ℕ∞)
          (fun x => B.repr (f s) l * KPContActualSphericalFlatStage.L F ζ hζ U ι s (B l)
            ((lift F ζ hζ q*g)*KPGlobalResidualConstruction.archChart F ζ hζ x))
            (KPGlobalResidualConstruction.archBase F) := by
        simpa only [smul_eq_mul] using (hsmooth l).const_smul (B.repr (f s) l)
      rw [iteratedFDeriv_fun_sum_apply (fun l _ => hsm l)]
      simp only [ContinuousMultilinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      change (iteratedFDeriv ℝ (j i).1
        ((B.repr (f s) l) • (fun x => KPContActualSphericalFlatStage.L F ζ hζ U ι s (B l)
          ((lift F ζ hζ q*g)*KPGlobalResidualConstruction.archChart F ζ hζ x))) _ _) = _
      rw [iteratedFDeriv_const_smul_apply (hsmooth l)]
      rfl
    simp_rw [hj, Finset.mul_sum]
    rw [← Finset.sum_product']
    apply (norm_sum_le _ _).trans
    change ∑ ij : Fin n × Fin (Module.finrank ℂ S), ‖_‖ ≤ ∑ ij, ‖a ij.1‖ * C ij.2 * |b ij q|
    apply Finset.sum_le_sum
    intro ij _
    rw [norm_mul, norm_mul, Complex.norm_real]
    calc
      _ ≤ ‖a ij.1‖ * (C ij.2 * |b ij q|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hCb ij.2 s hs)
          ((hbound ij q s hs g hg).trans (le_abs_self _)) (norm_nonneg _) (hC _)) (norm_nonneg _)
      _ = _ := by ring

set_option maxHeartbeats 1200000 in

theorem normal_majorant (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V)
    (A : Set (G F ζ hζ)) (hA : IsCompact A) :
    ∃ b : Q F → ℝ≥0, Summable (fun q => (b q : ℝ)) ∧
      ∀ (q : Q F) (s : ℂ), s ∈ K → ∀ g ∈ A,
        ‖mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g‖ ≤ (b q : ℝ) := by
  by_cases hk : k = 0
  · subst k
    by_cases hw : w = []
    · subst w
      change ∃ b : Q F → ℝ≥0, Summable (fun q => (b q : ℝ)) ∧
        ∀ (q : Q F) (s : ℂ), s ∈ K → ∀ g ∈ A,
          ‖term F ζ hζ U ι f q s g‖ ≤ (b q : ℝ)
      exact scalar_normal_majorant F ζ hζ U ι f hf K hK hKV A hA
    · exact spatial_normal_majorant F ζ hζ U ι f hf w K hK hKV A hA
  · by_cases hw : w = []
    · subst w
      exact parameter_normal_majorant F ζ hζ U ι f hf k K hK hKV A hA
    · obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open KPChamberL2Defect.chamber_isOpen hKV
      obtain ⟨b, hb, hbound⟩ := spatial_normal_majorant F ζ hζ U ι f hf w
        (Metric.cthickening r K) hK.cthickening hrV A hA
      let d : ℝ≥0 := ⟨(k.factorial : ℝ) / r^k, div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _)⟩
      refine ⟨fun q => d * b q, hb.mul_left _, ?_⟩
      intro q s hs g hg
      have hd : DifferentiableOn ℂ (fun z => rightWord F ζ hζ w (term F ζ hζ U ι f q z) g) V := by
        intro z hz
        have hh := (KPContinuation.ChamberNormalTerm.actual_term_word_parameter F ζ hζ U ι f hι hf q 0 w z hz g).2
        simpa only [mixedJet, iteratedDerivWithin_zero] using hh.differentiableAt.differentiableWithinAt
      have hball : Metric.closedBall s r ⊆ V := fun z hz => hrV (Metric.closedBall_subset_cthickening hs r hz)
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
        (hd.diffContOnCl_ball hball)
        (fun z hz => hbound q z (Metric.closedBall_subset_cthickening hs r
          (Metric.sphere_subset_closedBall hz)) g hg)
      rw [← (KPContinuation.ChamberNormalTerm.actual_term_word_parameter F ζ hζ U ι f hι hf q k w s (hKV hs) g).1,
        iteratedDerivWithin_of_isOpen KPChamberL2Defect.chamber_isOpen (hKV hs)]
      exact hc.trans_eq (by change _ = ((k.factorial : ℝ)/r^k) * (b q : ℝ); ring)

theorem mixed_summable (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    Summable (fun q : Q F => ‖mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g‖) := by
  obtain ⟨b, hb, hbound⟩ :=
    normal_majorant F ζ hζ U ι f hι hf k w {s} isCompact_singleton
      (by rintro x rfl; exact hs) {g} isCompact_singleton
  exact Summable.of_nonneg_of_le (fun q => norm_nonneg _)
    (fun q => hbound q s rfl g rfl) hb

private theorem parameterJet_eq_tsum
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    mixedJet F ζ hζ (E F ζ hζ U ι f) k [] s g =
      ∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s g := by
  change iteratedDerivWithin k (fun z => ∑' q : Q F, term F ζ hζ U ι f q z g) V s = _
  apply iteratedDerivWithin_tsum k KPChamberL2Defect.chamber_isOpen hs
  · intro z hz
    obtain ⟨b, hb, hbound⟩ := scalar_normal_majorant F ζ hζ U ι f hf
      {z} isCompact_singleton (by rintro x rfl; exact hz) {g} isCompact_singleton
    exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun q => hbound q z rfl g rfl) hb).of_norm
  · intro j _ _
    apply SummableLocallyUniformlyOn_of_locally_bounded KPChamberL2Defect.chamber_isOpen
    intro K hKV hK
    obtain ⟨b, hb, hbound⟩ := parameter_normal_majorant F ζ hζ U ι f hf j K hK hKV
      {g} isCompact_singleton
    exact ⟨fun q => (b q : ℝ), hb, fun q z hz => hbound q z hz g rfl⟩
  · intro q j z _ hz
    have hd := ((term_holomorphic F ζ hζ U ι f hf q g).mono (show V ⊆ KPContinuation.spectralDomain from by
      intro x hx; change -(1 : ℝ)/6 < x.re; change (1 : ℝ)/3 < x.re at hx; linarith))
    exact ((hd.contDiffOn (n := ⊤) KPChamberL2Defect.chamber_isOpen).differentiableOn_iteratedDerivWithin
      (by simp) KPChamberL2Defect.chamber_isOpen.uniqueDiffOn).differentiableAt
        (KPChamberL2Defect.chamber_isOpen.mem_nhds hz)

private theorem term_flow_deriv
    (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V)
    (b : KPSmoothActualFlowData.B F) (g : G F ζ hζ) (t : ℝ) :
    HasDerivAt (fun r => mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b r)))
      (mixedJet F ζ hζ (term F ζ hζ U ι f q) k (b :: w) s
        (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t))) t := by
  let a := fun r => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b r)
  have hadd (x y : ℝ) : a (x+y) = a x*a y := by
    dsimp only [a]
    rw [(KPSmoothActualFlowData.flow_properties F b).2.1,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  have hh := (KPContinuation.ChamberNormalTerm.actual_term_mixed_flow F ζ hζ U ι f hι hf q k w s hs).2 b (g*a t)
  have hh' : HasDerivAt (fun r => mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s ((g*a t)*a r))
    (mixedJet F ζ hζ (term F ζ hζ U ι f q) k (b :: w) s (g*a t)) (t-t) := by
    simpa only [sub_self] using hh
  have hc := hh'.comp_sub_const t t
  simpa only [Function.comp_def, sub_self, mul_assoc, ← hadd, add_sub_cancel] using hc

private theorem flow_tsum_hasDeriv
    (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V)
    (b : KPSmoothActualFlowData.B F) (g : G F ζ hζ) :
    HasDerivAt (fun t => ∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)))
      (∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) k (b :: w) s g) 0 := by
  let a := fun t : ℝ => g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)
  have ha : Continuous a := continuous_const.mul
    ((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
      (KPSmoothActualFlowData.flow_properties F b).2.2)
  obtain ⟨c, hc, hbound⟩ := normal_majorant F ζ hζ U ι f hι hf k (b :: w)
    {s} isCompact_singleton (by rintro z rfl; exact hs)
    (a '' Metric.closedBall 0 1) ((isCompact_closedBall (0 : ℝ) 1).image ha)
  have h0 : a 0 = g := by
    simp only [a, (KPSmoothActualFlowData.flow_properties F b).1,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, mul_one]
  have H := hasDerivAt_tsum_of_isPreconnected hc Metric.isOpen_ball (convex_ball (0 : ℝ) 1).isPreconnected
    (fun q t ht => term_flow_deriv F ζ hζ U ι f hι hf q k w s hs b g t)
    (fun q t ht => hbound q s rfl (a t) ⟨t, Metric.ball_subset_closedBall ht, rfl⟩)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    (show Summable (fun q : Q F => mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s (a 0)) from
      h0.symm ▸ (mixed_summable F ζ hζ U ι f hι hf k w s hs g).of_norm)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  simpa only [(KPSmoothActualFlowData.flow_properties F b).1,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, mul_one] using H

theorem mixedJet_eq_tsum (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    mixedJet F ζ hζ (E F ζ hζ U ι f) k w s g =
      ∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g := by
  induction w generalizing g with
  | nil => exact parameterJet_eq_tsum F ζ hζ U ι f hf k s hs g
  | cons b w ih =>
    change deriv (fun t : ℝ => mixedJet F ζ hζ (E F ζ hζ U ι f) k w s
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t))) 0 = _
    simp_rw [ih]
    exact (flow_tsum_hasDeriv F ζ hζ U ι f hι hf k w s hs b g).deriv

private theorem parameter_tsum_hasDeriv
    (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    HasDerivAt (fun z => ∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) k w z g)
      (∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) (k+1) w s g) s := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp KPChamberL2Defect.chamber_isOpen s hs
  obtain ⟨c, hc, hbound⟩ := normal_majorant F ζ hζ U ι f hι hf (k+1) w
    (Metric.closedBall s (r/2)) (isCompact_closedBall s (r/2))
    (fun z hz => hrV (Metric.mem_ball.mpr (lt_of_le_of_lt hz (by linarith))))
    {g} isCompact_singleton
  exact hasDerivAt_tsum_of_isPreconnected hc Metric.isOpen_ball (convex_ball s (r/2)).isPreconnected
    (fun q z hz => KPContinuation.ChamberNormalTerm.actual_mixedTerm_hasDeriv F ζ hζ U ι f hf q k w z
      (hrV (Metric.mem_ball.mpr (lt_trans hz (by linarith)))) g)
    (fun q z hz => hbound q z (Metric.ball_subset_closedBall hz) g rfl)
    (Metric.mem_ball_self (by linarith : (0 : ℝ) < r/2))
    (mixed_summable F ζ hζ U ι f hι hf k w s hs g).of_norm
    (Metric.mem_ball_self (by linarith : (0 : ℝ) < r/2))

private theorem mixedSeries_hasDeriv
    (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    HasDerivAt (fun z => mixedJet F ζ hζ (E F ζ hζ U ι f) k w z g)
      (mixedJet F ζ hζ (E F ζ hζ U ι f) (k+1) w s g) s := by
  have hh := parameter_tsum_hasDeriv F ζ hζ U ι f hι hf k w s hs g
  rw [← mixedJet_eq_tsum F ζ hζ U ι f hι hf (k+1) w s hs g] at hh
  exact hh.congr_of_eventuallyEq (Filter.Eventually.mono (KPChamberL2Defect.chamber_isOpen.mem_nhds hs)
    (fun z hz => mixedJet_eq_tsum F ζ hζ U ι f hι hf k w z hz g))

theorem mixedJet_commute (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    iteratedDerivWithin k (fun z => rightWord F ζ hζ w (E F ζ hζ U ι f z) g) V s =
      mixedJet F ζ hζ (E F ζ hζ U ι f) k w s g := by
  induction k generalizing s with
  | zero => simp only [iteratedDerivWithin_zero, mixedJet]
  | succ k ih =>
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun z hz => ih z hz) (ih s hs)]
    exact (mixedSeries_hasDeriv F ζ hζ U ι f hι hf k w s hs g).hasDerivWithinAt.derivWithin
      (KPChamberL2Defect.chamber_isOpen.uniqueDiffWithinAt hs)

theorem mixed_uniform (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V)
    (A : Set (G F ζ hζ)) (hA : IsCompact A) :
    TendstoUniformlyOn
      (fun J : Finset (Q F) => fun p : ℂ × G F ζ hζ =>
        ∑ q ∈ J, mixedJet F ζ hζ (term F ζ hζ U ι f q) k w p.1 p.2)
      (fun p => mixedJet F ζ hζ (E F ζ hζ U ι f) k w p.1 p.2)
      Filter.atTop (K ×ˢ A) := by
  obtain ⟨b, hb, hbound⟩ :=
    normal_majorant F ζ hζ U ι f hι hf k w K hK hKV A hA
  have h := tendstoUniformlyOn_tsum
    (f := fun q (p : ℂ × G F ζ hζ) =>
      mixedJet F ζ hζ (term F ζ hζ U ι f q) k w p.1 p.2)
    (u := fun q : Q F => (b q : ℝ)) hb (s := K ×ˢ A)
    (fun q p hp => hbound q p.1 hp.1 p.2 hp.2)
  refine h.congr_right ?_
  intro p hp
  exact (mixedJet_eq_tsum F ζ hζ U ι f hι hf k w p.1 (hKV hp.1) p.2).symm

theorem mixedJet_continuous (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) :
    Continuous (mixedJet F ζ hζ (E F ζ hζ U ι f) k w s) := by
  letI : LocallyCompactSpace (G F ζ hζ) := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  have heq : mixedJet F ζ hζ (E F ζ hζ U ι f) k w s = fun g =>
      ∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g :=
    funext (mixedJet_eq_tsum F ζ hζ U ι f hι hf k w s hs)
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨A, hA, hAg⟩ := exists_compact_mem_nhds g
  obtain ⟨b, hb, hbound⟩ := normal_majorant F ζ hζ U ι f hι hf k w
    {s} isCompact_singleton (by rintro z rfl; exact hs) A hA
  exact (continuousOn_tsum
    (fun q => (KPContinuation.ChamberNormalTerm.actual_term_mixed_flow F ζ hζ U ι f hι hf q k w s hs).1.continuousOn)
    hb (fun q x hx => hbound q s rfl x hx)).continuousAt hAg

theorem smooth (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (s : ℂ) (hs : s ∈ V) :
    KPMsGreenFlux.Smooth F ζ hζ (E F ζ hζ U ι f s) := by
  refine ⟨series_continuous F ζ hζ U ι f hf s hs, ?_⟩
  intro g
  obtain ⟨C, hC⟩ := KPSmoothActualFlowData.actual_archimedean_lie_data F
  letI := C
  obtain ⟨L, D, hD, hbasis, _⟩ := hC
  letI := L
  let q := fun (w : Word F) (a : KPSmoothActualFlowData.GInfinity F) =>
    mixedJet F ζ hζ (E F ζ hζ U ι f) 0 w s
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)
  have hflow (b : KPSmoothActualFlowData.B F) (t : ℝ) :
      D.exponential (t • D.basis b) = KPSmoothActualFlowData.flow F b t := by
    rw [hD]
    congr 1
    funext c
    simp only [Pi.smul_apply, hbasis, smul_eq_mul]
    split_ifs <;> simp
  have hder (w : Word F) (b : KPSmoothActualFlowData.B F) (a : KPSmoothActualFlowData.GInfinity F) :
      HasDerivAt (fun t : ℝ => q w (a * D.exponential (t • D.basis b))) (q (b :: w) a) 0 := by
    have hh := flow_tsum_hasDeriv F ζ hζ U ι f hι hf 0 w s hs b
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)
    have heq (t : ℝ) : q w (a * D.exponential (t • D.basis b)) =
        ∑' r : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f r) 0 w s
          ((g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) *
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)) := by
      dsimp [q]
      rw [hflow, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1, ← mul_assoc,
        mixedJet_eq_tsum F ζ hζ U ι f hι hf 0 w s hs]
    rw [← mixedJet_eq_tsum F ζ hζ U ι f hι hf 0 (b :: w) s hs] at hh
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have hq (n : ℕ) : ∀ w, ContMDiff 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) 𝓘(ℝ, ℂ) n (q w) := by
    induction n with
    | zero =>
      intro w
      apply contMDiff_zero_iff.mpr
      exact (mixedJet_continuous F ζ hζ U ι f hι hf 0 w s hs).comp
        (show Continuous (fun a : KPSmoothActualFlowData.GInfinity F =>
          g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) from
          continuous_const.mul (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1)
    | succ n ih =>
      intro w
      exact SmoothWordOrbit.DomainToSmooth.contMDiff_succ_of_translated_basis_derivatives
        D.basis D.exponential D.exponential_zero D.exponential_add_ray D.exponential_smooth
        D.exponentialChart D.zero_mem_source D.chart_eq_exponential n (q w) (fun b => q (b::w))
        ((mixedJet_continuous F ζ hζ U ι f hι hf 0 w s hs).comp
          (continuous_const.mul (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1))
        (fun b => ih (b::w)) (hder w)
  have htop : ContMDiff 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (q []) :=
    contMDiff_infty.mpr (fun n => hq n [])
  have he : ContMDiff 𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F)
      𝓘(ℝ, KPSmoothActualFlowData.LieCoordinates F) (⊤ : ℕ∞) (KPSmoothActualFlowData.exponential F) :=
    hD ▸ D.exponential_smooth
  exact (htop.comp he).contDiff

def compactMixedJet (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (A : Set (G F ζ hζ)) (s : ℂ) : C(A, ℂ) :=
  if hs : s ∈ V then
    ⟨fun g => mixedJet F ζ hζ (E F ζ hζ U ι f) k w s g.val,
      (mixedJet_continuous F ζ hζ U ι f hι hf k w s hs).comp continuous_subtype_val⟩
  else 0

private theorem mixedSeries_bound
    (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V)
    (A : Set (G F ζ hζ)) (hA : IsCompact A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ g ∈ A,
      ‖mixedJet F ζ hζ (E F ζ hζ U ι f) k w z g‖ ≤ B := by
  obtain ⟨b, hb, hbound⟩ := normal_majorant F ζ hζ U ι f hι hf k w K hK hKV A hA
  refine ⟨∑' q, (b q : ℝ), tsum_nonneg (fun q => (b q).property), ?_⟩
  intro z hz g hg
  rw [mixedJet_eq_tsum F ζ hζ U ι f hι hf k w z (hKV hz) g]
  exact (norm_tsum_le_tsum_norm (mixed_summable F ζ hζ U ι f hι hf k w z (hKV hz) g)).trans
    (Summable.tsum_le_tsum (fun q => hbound q z hz g hg)
      (mixed_summable F ζ hζ U ι f hι hf k w z (hKV hz) g) hb)

private theorem complex_taylor_bound
    (H H₁ H₂ : ℂ → ℂ) (s : ℂ) (r : ℝ) (hr : 0 < r) (B : ℝ)
    (hd : ∀ z ∈ Metric.closedBall s r, HasDerivAt H (H₁ z) z)
    (hd₁ : ∀ z ∈ Metric.closedBall s r, HasDerivAt H₁ (H₂ z) z)
    (hB : ∀ z ∈ Metric.closedBall s r, ‖H₂ z‖ ≤ B)
    (t : ℂ) (ht : t ∈ Metric.closedBall s r) :
    ‖H t - H s - (t-s) * H₁ s‖ ≤ B * ‖t-s‖ * ‖t-s‖ := by
  have hs : s ∈ Metric.closedBall s r := Metric.mem_closedBall_self hr.le
  have hseg : segment ℝ s t ⊆ Metric.closedBall s r := (convex_closedBall s r).segment_subset hs ht
  have hdiff (z : ℂ) (hz : z ∈ segment ℝ s t) : ‖H₁ z - H₁ s‖ ≤ B * ‖t-s‖ := by
    have hh := (convex_closedBall s r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := H₁) (f' := fun z => ContinuousLinearMap.toSpanSingleton ℂ (H₂ z))
      (fun z hz => (hd₁ z hz).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => by simpa only [ContinuousLinearMap.norm_toSpanSingleton] using hB z hz)
      hs (hseg hz)
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz)
      ((norm_nonneg (H₂ s)).trans (hB s hs)))
  have hh := (convex_segment s t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := H) (f' := fun z => ContinuousLinearMap.toSpanSingleton ℂ (H₁ z))
    (φ := ContinuousLinearMap.toSpanSingleton ℂ (H₁ s))
    (fun z hz => (hd z (hseg hz)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => by
      have he : ContinuousLinearMap.toSpanSingleton ℂ (H₁ z) - ContinuousLinearMap.toSpanSingleton ℂ (H₁ s) =
          ContinuousLinearMap.toSpanSingleton ℂ (H₁ z - H₁ s) := by ext c; simp [smul_sub]
      rw [he, ContinuousLinearMap.norm_toSpanSingleton]
      exact hdiff z hz)
    (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hh

theorem compactMixedJet_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (w : Word F) (A : Set (G F ζ hζ)) (hA : IsCompact A) :
    letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
    DifferentiableOn ℂ (compactMixedJet F ζ hζ U ι f hι hf k w A) V := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  intro s hs
  have hd : HasDerivAt (compactMixedJet F ζ hζ U ι f hι hf k w A)
      (compactMixedJet F ζ hζ U ι f hι hf (k+1) w A s) s := by
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp KPChamberL2Defect.chamber_isOpen s hs
    have hball : Metric.closedBall s (r/2) ⊆ V :=
      fun z hz => hrV (Metric.mem_ball.mpr (lt_of_le_of_lt hz (by linarith)))
    obtain ⟨B, hB, hb⟩ := mixedSeries_bound F ζ hζ U ι f hι hf (k+1+1) w
      (Metric.closedBall s (r/2)) (isCompact_closedBall s (r/2)) hball A hA
    apply HasDerivAt.of_isLittleO
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (r/2) (c / (B+1)) := lt_min (by linarith)
      (div_pos hc (by linarith))
    filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
    have htr : ‖t-s‖ < r/2 := lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_eq_norm] using ht) (min_le_left _ _)
    have htc : ‖t-s‖ < c/(B+1) := lt_of_lt_of_le
      (by simpa only [Metric.mem_ball, dist_eq_norm] using ht) (min_le_right _ _)
    have htV := hball (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using htr.le))
    apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg (t-s)))).mpr
    intro g
    have he (j : ℕ) (z : ℂ) (hz : z ∈ V) :
        compactMixedJet F ζ hζ U ι f hι hf j w A z g =
          mixedJet F ζ hζ (E F ζ hζ U ι f) j w z g.val := by
      simp only [compactMixedJet, dif_pos hz]
      rfl
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      he k t htV, he k s hs, he (k+1) s hs]
    have hh := complex_taylor_bound
      (fun z => mixedJet F ζ hζ (E F ζ hζ U ι f) k w z g.val)
      (fun z => mixedJet F ζ hζ (E F ζ hζ U ι f) (k+1) w z g.val)
      (fun z => mixedJet F ζ hζ (E F ζ hζ U ι f) (k+1+1) w z g.val)
      s (r/2) (by linarith) B
      (fun z hz => mixedSeries_hasDeriv F ζ hζ U ι f hι hf k w z (hball hz) g.val)
      (fun z hz => mixedSeries_hasDeriv F ζ hζ U ι f hι hf (k+1) w z (hball hz) g.val)
      (fun z hz => hb z hz g.val g.property) t
      (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using htr.le))
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hh' : (B+1)*‖t-s‖ < c := by
      simpa only [mul_comm] using (lt_div_iff₀ (by linarith : 0 < B+1)).mp htc
    nlinarith [norm_nonneg (t-s)]
  exact hd.differentiableAt.differentiableWithinAt

 def cosetRight (γ : Matrix.ProjGenLinGroup (Fin 2) F) : Q F ≃ Q F :=
  Quotient.congr (Equiv.mulRight γ) (by
    intro a b
    simp only [QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ KPChamberBruhatTwoCells.rationalBorel F ↔
      (b * γ) * (a * γ)⁻¹ ∈ KPChamberBruhatTwoCells.rationalBorel F
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left])

private theorem term_coset (s : ℂ) (g : G F ζ hζ)
    (γ : Matrix.ProjGenLinGroup (Fin 2) F) :
    term F ζ hζ U ι f (KPChamberBruhatTwoCells.rationalCoset F γ) s g =
      KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
        (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ γ * g) := by
  have h := KPContFlatRationalCosetCovariance.rationalTerm_transport_mk F ζ hζ s
    (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι (f s)) g γ
  rw [KPContFlatRationalCosetCovariance.rationalTerm_transport] at h
  exact h

theorem covariance (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (s : ℂ) (hs : s ∈ V) :
    (∀ (γ : Matrix.ProjGenLinGroup (Fin 2) F) (g : G F ζ hζ),
      E F ζ hζ U ι f s (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ γ * g) =
        E F ζ hζ U ι f s g) ∧
    (∀ (ε : rootsOfUnity 3 F) (g : G F ζ hζ),
      E F ζ hζ U ι f s (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * E F ζ hζ U ι f s g) ∧
    (∀ (g : G F ζ hζ) (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      E F ζ hζ U ι f s (g * u.val) = E F ζ hζ U ι f s g) ∧
    (∀ (g : G F ζ hζ) (k : KPContSectorArchSphericalFibers.KInfinity F),
      E F ζ hζ U ι f s (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) =
        E F ζ hζ U ι f s g) := by
  have hsΩ : s ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ) / 6 < s.re
    change (1 : ℝ) / 3 < s.re at hs
    linarith
  obtain ⟨hU, hK, hχ, hB, hInd⟩ :=
    KPContActualSphericalFlatStage.covariance F ζ hζ U ι s hsΩ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ g
    let e := cosetRight F γ
    unfold E
    rw [← e.tsum_eq (fun q => term F ζ hζ U ι f q s g)]
    apply tsum_congr
    intro q
    have he : e q = KPChamberBruhatTwoCells.rationalCoset F (Quotient.out q * γ) := by
      change cosetRight F γ q = _
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    rw [he, term_coset F ζ hζ U ι f, map_mul, mul_assoc]
    rfl
  · intro ε g
    have hc : ∀ x : G F ζ hζ,
        x * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε =
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * x := by
      intro x
      exact Subgroup.mem_center_iff.mp
        (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
          (show KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε ∈
            (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range from ⟨ε, rfl⟩)) x
    unfold E
    rw [← tsum_mul_left]
    apply tsum_congr
    intro q
    unfold term
    rw [← mul_assoc, hc, mul_assoc, hχ]
  · intro g u
    unfold E
    apply tsum_congr
    intro q
    unfold term
    rw [← mul_assoc, hU]
  · intro g k
    unfold E
    apply tsum_congr
    intro q
    unfold term
    rw [← mul_assoc, hK]

abbrev atlasLevel :=
  let _ := C; let _ := R; let _ := P; let _ := H
  EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U

def coveredRepresentative
    (x : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ
      (atlasLevel F ζ hζ C R P H U)) : G F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (Quotient.out x).1) *
      ((Quotient.out x).2 : G F ζ hζ)

theorem coveredRepresentative_projection
    (x : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ
      (atlasLevel F ζ hζ C R P H U)) :
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
      (atlasLevel F ζ hζ C R P H U)
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (coveredRepresentative F ζ hζ C R P H U x)) = x := by
  unfold coveredRepresentative
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap]
  rw [KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  exact Quotient.out_eq x

def componentRepresentative (i : Fin (H.atlas (atlasLevel F ζ hζ C R P H U)).componentCount)
    (x : KPContSectorCoveredQuotientVocabulary.SymmetricSpace F) : G F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x) *
      ((H.atlas (atlasLevel F ζ hζ C R P H U)).representative i : G F ζ hζ)

set_option maxHeartbeats 800000 in

theorem descent_series (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) :
    ∃ e : ℂ → KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
      (∀ (s : ℂ), s ∈ V → ∀ (g : G F ζ hζ),
        (e s).val (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
          (atlasLevel F ζ hζ C R P H U)
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = E F ζ hζ U ι f s g) ∧
      (∀ (s : ℂ), s ∈ V → ∀ x,
        (e s).val x = KPChamberL2Defect.series (lift F ζ hζ)
          (coveredRepresentative F ζ hζ C R P H U)
          (KPContActualSphericalFlatStage.L F ζ hζ U ι) f s x) ∧
      (∀ (s : ℂ), s ∈ V → ∀ i x,
        (KPContSectorScalarLineAlgebra.S F ζ hζ
          (atlasLevel F ζ hζ C R P H U) R P H (e s) i).val x =
            KPChamberL2Defect.series (lift F ζ hζ)
              (componentRepresentative F ζ hζ C R P H U i)
              (KPContActualSphericalFlatStage.L F ζ hζ U ι) f s x) := by
  let U₀ := atlasLevel F ζ hζ C R P H U
  have hex : ∀ s ∈ V, ∃ e : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ U₀,
      ∀ g, e.val (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U₀
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = E F ζ hζ U ι f s g := by
    intro s hs
    obtain ⟨hr, hc, hu, hk⟩ := covariance F ζ hζ U ι f hι hf s hs
    have hΓ : ∀ a ∈ KPContSectorCoveredQuotientVocabulary.Gamma F ζ hζ, ∀ g,
        E F ζ hζ U ι f s (a * g) = E F ζ hζ U ι f s g := by
      intro a ha g
      obtain ⟨γ, rfl⟩ := ha
      let γ₀ := (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F).symm γ
      have hh := hr γ₀ g
      simpa [γ₀, KPContFlatRationalCosetCovariance.matrixRationalHom] using hh
    have hKU : ∀ a ∈ KPContSectorCoveredQuotientVocabulary.K_U F ζ hζ U₀, ∀ g,
        E F ζ hζ U ι f s (g * a) = E F ζ hζ U ι f s g := by
      intro a ha
      induction ha using Subgroup.closure_induction with
      | mem x hx =>
          rcases hx with hx | hx
          · obtain ⟨k, hkmem, rfl⟩ := hx
            exact fun g => hk g ⟨k, hkmem⟩
          · obtain ⟨u, humem, rfl⟩ := hx
            have huval : (u : G F ζ hζ) ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U := by
              rw [EisensteinSmoothGerms.ScalarSource.level_matching F ζ hζ U]
              exact ⟨u, humem, rfl⟩
            exact fun g => hu g ⟨u, huval⟩
      | one => intro g; simp
      | mul x y hx hy ihx ihy => intro g; rw [← mul_assoc, ihy, ihx]
      | inv x hx ih =>
          intro g
          have hh := ih (g * x⁻¹)
          simpa only [inv_mul_cancel_right] using hh.symm
    let d : KPContSectorCoveredQuotientVocabulary.CoveredActual F ζ hζ U₀ → ℂ :=
      Quotient.lift (E F ζ hζ U ι f s) (by
        intro a b hab
        obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.rel_iff.mp hab
        rw [hKU y hy, hΓ x hx])
    let v : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U₀ → ℂ :=
      d ∘ (KPContSectorQuotientRelationsComparison.e F ζ hζ U₀).symm
    have hv : ∀ g, v (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U₀
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = E F ζ hζ U ι f s g := by
      intro g
      dsimp [v, KPContSectorQuotientRelationsComparison.piTilde]
      rw [Homeomorph.symm_apply_apply]
      rfl
    refine ⟨⟨v, ?_⟩, hv⟩
    intro ε x
    obtain ⟨y, rfl⟩ := KPContSectorQuotientRelationsComparison.piTilde_surjective F ζ hζ U₀ x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    have hp := congrFun (KPContSectorCentralHaarInvariance.piTilde_t F ζ hζ U₀ ε)
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)
    dsimp [Function.comp_def] at hp
    change v (KPContSectorCoveredQuotientVocabulary.z F ζ hζ U₀ ε
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U₀
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) *
        v (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U₀
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))
    rw [← hp, KPContSectorCentralHaarInvariance.t_quotientMap, hv, hv]
    have hcomm : g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε =
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g :=
      Subgroup.mem_center_iff.mp
        (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) g
    rw [hcomm, hc]
  let e := fun s => if hs : s ∈ V then (hex s hs).choose else 0
  have he : ∀ s ∈ V, ∀ g, (e s).val
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U₀
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = E F ζ hζ U ι f s g := by
    intro s hs g
    dsimp [e]
    rw [dif_pos hs]
    exact (hex s hs).choose_spec g
  refine ⟨e, he, ?_, ?_⟩
  · intro s hs x
    calc
      (e s).val x = (e s).val
          (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U₀
            (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (coveredRepresentative F ζ hζ C R P H U x))) :=
        congrArg (e s).val (coveredRepresentative_projection F ζ hζ C R P H U x).symm
      _ = E F ζ hζ U ι f s (coveredRepresentative F ζ hζ C R P H U x) := he s hs _
      _ = _ := rfl
  · intro s hs i x
    rw [KPContSectorScalarLineAlgebra.S_apply]
    have hp : KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U₀
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (componentRepresentative F ζ hζ C R P H U i x)) =
        Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ U₀)
          (x, (H.atlas U₀).representative i) := by
      unfold componentRepresentative
      rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
        KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
    rw [← hp, he s hs]
    rfl

structure ChamberConclusions (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) : Prop where
  majorant : ∀ (k : ℕ) (w : Word F) (K : Set ℂ), IsCompact K → K ⊆ V →
    ∀ (A : Set (G F ζ hζ)), IsCompact A →
    ∃ b : Q F → ℝ≥0, Summable (fun q => (b q : ℝ)) ∧
      ∀ (q : Q F) (s : ℂ), s ∈ K → ∀ g ∈ A,
        ‖mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g‖ ≤ (b q : ℝ)
  absolute : ∀ (k : ℕ) (w : Word F) (s : ℂ), s ∈ V → ∀ (g : G F ζ hζ),
    Summable (fun q : Q F => ‖mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g‖)
  termwise : ∀ (k : ℕ) (w : Word F) (s : ℂ), s ∈ V → ∀ (g : G F ζ hζ),
    mixedJet F ζ hζ (E F ζ hζ U ι f) k w s g =
      ∑' q : Q F, mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g
  commute : ∀ (k : ℕ) (w : Word F) (s : ℂ), s ∈ V → ∀ (g : G F ζ hζ),
    iteratedDerivWithin k (fun z => rightWord F ζ hζ w (E F ζ hζ U ι f z) g) V s =
      mixedJet F ζ hζ (E F ζ hζ U ι f) k w s g
  uniform : ∀ (k : ℕ) (w : Word F) (K : Set ℂ), IsCompact K → K ⊆ V →
    ∀ (A : Set (G F ζ hζ)), IsCompact A →
    TendstoUniformlyOn
      (fun J : Finset (Q F) => fun p : ℂ × G F ζ hζ =>
        ∑ q ∈ J, mixedJet F ζ hζ (term F ζ hζ U ι f q) k w p.1 p.2)
      (fun p => mixedJet F ζ hζ (E F ζ hζ U ι f) k w p.1 p.2)
      Filter.atTop (K ×ˢ A)
  smooth : ∀ (s : ℂ), s ∈ V → KPMsGreenFlux.Smooth F ζ hζ (E F ζ hζ U ι f s)
  compact_holomorphic : ∀ (k : ℕ) (w : Word F) (A : Set (G F ζ hζ)) (hA : IsCompact A),
    letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
    DifferentiableOn ℂ (compactMixedJet F ζ hζ U ι f hι hf k w A) V
  rational : ∀ (s : ℂ), s ∈ V →
    ∀ (γ : Matrix.ProjGenLinGroup (Fin 2) F) (g : G F ζ hζ),
    E F ζ hζ U ι f s (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ γ * g) =
      E F ζ hζ U ι f s g
  genuine : ∀ (s : ℂ), s ∈ V → ∀ (ε : rootsOfUnity 3 F) (g : G F ζ hζ),
    E F ζ hζ U ι f s (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * E F ζ hζ U ι f s g
  right_level : ∀ (s : ℂ), s ∈ V →
    ∀ (g : G F ζ hζ) (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
    E F ζ hζ U ι f s (g * u.val) = E F ζ hζ U ι f s g
  right_spherical : ∀ (s : ℂ), s ∈ V →
    ∀ (g : G F ζ hζ) (k : KPContSectorArchSphericalFibers.KInfinity F),
    E F ζ hζ U ι f s (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) =
      E F ζ hζ U ι f s g
  descent : ∃ e : ℂ → KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ
        (atlasLevel F ζ hζ C R P H U),
      (∀ (s : ℂ), s ∈ V → ∀ (g : G F ζ hζ),
        (e s).val (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
          (atlasLevel F ζ hζ C R P H U)
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = E F ζ hζ U ι f s g) ∧
      (∀ (s : ℂ), s ∈ V → ∀ x,
        (e s).val x = KPChamberL2Defect.series (lift F ζ hζ)
          (coveredRepresentative F ζ hζ C R P H U)
          (KPContActualSphericalFlatStage.L F ζ hζ U ι) f s x) ∧
      (∀ (s : ℂ), s ∈ V → ∀ i x,
        (KPContSectorScalarLineAlgebra.S F ζ hζ
          (atlasLevel F ζ hζ C R P H U) R P H (e s) i).val x =
            KPChamberL2Defect.series (lift F ζ hζ)
              (componentRepresentative F ζ hζ C R P H U i)
              (KPContActualSphericalFlatStage.L F ζ hζ U ι) f s x)

end DedekindZetaZeroFree.KPContActualChamberNormalSeries

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_normal_series
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) :
    KPContActualChamberNormalSeries.ChamberConclusions F ζ hζ C R P H U ι f hι hf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k w K hK hKV A hA
    exact KPContActualChamberNormalSeries.normal_majorant F ζ hζ U ι f hι hf
      k w K hK hKV A hA
  · intro k w s hs g
    exact KPContActualChamberNormalSeries.mixed_summable F ζ hζ U ι f hι hf k w s hs g
  · intro k w s hs g
    exact KPContActualChamberNormalSeries.mixedJet_eq_tsum F ζ hζ U ι f hι hf k w s hs g
  · intro k w s hs g
    exact KPContActualChamberNormalSeries.mixedJet_commute F ζ hζ U ι f hι hf k w s hs g
  · intro k w K hK hKV A hA
    exact KPContActualChamberNormalSeries.mixed_uniform F ζ hζ U ι f hι hf
      k w K hK hKV A hA
  · intro s hs
    exact KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf s hs
  · intro k w A hA
    exact KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf
      k w A hA
  · intro s hs γ g
    exact (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).1 γ g
  · intro s hs ε g
    exact (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).2.1 ε g
  · intro s hs g u
    exact (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).2.2.1 g u
  · intro s hs g k
    exact (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).2.2.2 g k
  · exact KPContActualChamberNormalSeries.descent_series F ζ hζ C R P H U ι f hι hf

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspGrowth.RationalSeriesExponentialBound
section







noncomputable section
open scoped Classical NumberField NNReal BigOperators
set_option maxHeartbeats 1600000

namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

private theorem norm_flat_between
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K₀ : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK₀ : KPLiteralRaw.IwasawaCompact F ζ hζ K₀)
    (φ : KPLiteralRaw.Flat F ζ hζ K₀) (s s₀ s₁ : ℂ)
    (hlo : s₀.re ≤ s.re) (hhi : s.re ≤ s₁.re) (g : KPLiteralRaw.G F ζ hζ) :
    ‖φ.val s g‖ ≤ ‖φ.val s₀ g‖ + ‖φ.val s₁ g‖ := by
  obtain ⟨t, x, k, rfl⟩ := hK₀.2.1 g
  simp only [KPLiteralExceptionalResidue.val_torus_root_compact, KPLiteralExceptionalResidue.norm_val_torus_compact]
  let δ : ℝ := ((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)
  have hδ : 0 < δ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hp : 0 ≤ KPLiteralExceptionalResidue.normalizedTorusProfile F ζ hζ K₀ φ t k :=
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg hδ.le _)
  by_cases hδ1 : 1 ≤ δ
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hδ1 (by linarith : 2/3+s.re ≤ 2/3+s₁.re)) hp).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hδ.le _) hp))
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ (le_of_not_ge hδ1)
        (by linarith : 2/3+s₀.re ≤ 2/3+s.re)) hp).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hδ.le _) hp))

private theorem fixed_parameter_majorant
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K₀ : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK₀ : KPLiteralRaw.IwasawaCompact F ζ hζ K₀)
    (φ : KPLiteralRaw.Flat F ζ hζ K₀) (z : ℂ) (hz : (1 : ℝ)/3 < z.re)
    (B : Set (KPCuspCharts.Cross F)) (hB : IsCompact B)
    (D : Set (KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)) (hD : IsCompact D) :
    ∃ b : KPChamberBruhatTwoCells.RationalQuotient F → ℝ,
      Summable b ∧ (∀ q, 0 ≤ b q) ∧ ∀ q xb, xb ∈ B → ∀ c ∈ D, ∀ t : ℝ, 0 ≤ t →
        ‖φ.val z (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) *
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
            (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,t))) * c.val))‖ ≤
        b q * Real.exp ((2 * (KPCuspLogShape.dimension F : ℝ) * (2/3 + z.re)) * t) := by
  obtain ⟨m, hm, hlow⟩ := movingRowHeight_lower F ζ hζ B hB D hD
  obtain ⟨C, hC, hdec⟩ := KPLiteralExceptionalResidue.actualScalarHeightDecay F ζ hζ K₀ hK₀ φ z hz
  let a : ℝ := 2/3 + z.re
  have ha : 1 < a := by dsimp [a]; linarith
  let b := fun q => (C * m ^ (-2*a)) *
    KPHeightSeries.term Projectivization.mulHeight a (KPLiteralExceptionalResidue.chamberCosetIndex F q)
  have hb : Summable b :=
    ((KPHeightSeries.relativeHeight_summable_tail F a ha).1.comp_injective
      (KPLiteralExceptionalResidue.chamberCosetIndex_injective F)).mul_left (C * m ^ (-2*a))
  refine ⟨b, hb, ?_, ?_⟩
  · intro q
    dsimp [b, KPHeightSeries.term]
    positivity
  · intro q xb hxb c hc t ht
    let g := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,t))) * c.val
    have h := hdec (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) * g)
    rw [KPLiteralExceptionalResidue.actualBaseRowHeight_rational_mul] at h
    have hl := hlow (KPChamberHeight.bottomRow F (Quotient.out q)) xb hxb c hc t ht
    rw [← KPLiteralExceptionalResidue.chamberCosetIndex_mulHeight_out] at hl
    have hp := Real.rpow_le_rpow_of_nonpos
      (mul_pos (mul_pos hm (Real.exp_pos _)) (Projectivization.mulHeight_pos _)) hl
      (by dsimp [a]; linarith : -2*a ≤ 0)
    refine h.trans ((mul_le_mul_of_nonneg_left hp hC).trans_eq ?_)
    rw [Real.mul_rpow (mul_nonneg hm.le (Real.exp_pos _).le) (Projectivization.mulHeight_pos _).le,
      Real.mul_rpow hm.le (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    dsimp [b, KPHeightSeries.term, a]
    rw [show (-↑(KPCuspLogShape.dimension F) * t) * (-2 * (2/3+z.re)) =
      (2 * ↑(KPCuspLogShape.dimension F) * (2/3+z.re)) * t by ring]
    ring

private theorem compact_parameter_majorant
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K₀ : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK₀ : KPLiteralRaw.IwasawaCompact F ζ hζ K₀)
    (φ : KPLiteralRaw.Flat F ζ hζ K₀)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ KPContActualChamberNormalSeries.V)
    (B : Set (KPCuspCharts.Cross F)) (hB : IsCompact B)
    (D : Set (KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)) (hD : IsCompact D) :
    ∃ (M : ℝ) (b : KPChamberBruhatTwoCells.RationalQuotient F → ℝ),
      0 ≤ M ∧ Summable b ∧ (∀ q, 0 ≤ b q) ∧
      ∀ s ∈ K, ∀ q xb, xb ∈ B → ∀ c ∈ D, ∀ t : ℝ, 0 ≤ t →
        ‖φ.val s (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) *
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
            (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,t))) * c.val))‖ ≤
        b q * Real.exp (M * t) := by
  by_cases hne : K.Nonempty
  · obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    obtain ⟨s₁, hs₁, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
    obtain ⟨b₀, hb₀, hb₀pos, hbound₀⟩ := fixed_parameter_majorant F ζ hζ K₀ hK₀ φ s₀ (hKV hs₀) B hB D hD
    obtain ⟨b₁, hb₁, hb₁pos, hbound₁⟩ := fixed_parameter_majorant F ζ hζ K₀ hK₀ φ s₁ (hKV hs₁) B hB D hD
    let M := 2 * (KPCuspLogShape.dimension F : ℝ) * (2/3+s₁.re)
    have hM : 0 ≤ M := by
      have hh : (1:ℝ)/3 < s₁.re := hKV hs₁
      dsimp [M]; positivity
    refine ⟨M, b₀+b₁, hM, hb₀.add hb₁, fun q => add_nonneg (hb₀pos q) (hb₁pos q), ?_⟩
    intro s hs q xb hxb c hc t ht
    have he : Real.exp ((2 * (KPCuspLogShape.dimension F : ℝ) * (2/3+s₀.re)) * t) ≤
        Real.exp (M*t) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ ht
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * (KPCuspLogShape.dimension F : ℝ))
      have hh : s₀.re ≤ s₁.re := hmin hs₁
      linarith
    calc
      _ ≤ ‖φ.val s₀ _‖ + ‖φ.val s₁ _‖ := norm_flat_between F ζ hζ K₀ hK₀ φ s s₀ s₁ (hmin hs) (hmax hs) _
      _ ≤ b₀ q * Real.exp (M*t) + b₁ q * Real.exp (M*t) :=
        add_le_add ((hbound₀ q xb hxb c hc t ht).trans (mul_le_mul_of_nonneg_left he (hb₀pos q)))
          (hbound₁ q xb hxb c hc t ht)
      _ = _ := by simp only [Pi.add_apply]; ring
  · refine ⟨0, 0, le_rfl, summable_zero, fun _ => le_rfl, ?_⟩
    intro s hs
    exact (hne ⟨s, hs⟩).elim

theorem actualSeries_exponential_bound
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ KPContActualChamberNormalSeries.V)
    (B : Set (KPCuspCharts.Cross F)) (hB : IsCompact B)
    (D : Set (KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ))
    (hD : IsCompact D) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ (s : ℂ), s ∈ K → ∀ (xb : KPCuspCharts.Cross F), xb ∈ B →
        ∀ c ∈ D, ∀ (t : ℝ), 0 ≤ t →
          ‖KPContActualChamberNormalSeries.E F ζ hζ U ι f s
              (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
                (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ
                  (KPCuspCharts.toArch F (xb, t))) * c.val)‖ ≤
            C * Real.exp (M * t) := by
  let B₀ := Module.finBasis ℂ S
  have hKΩ : K ⊆ KPContinuation.spectralDomain := by
    intro s hs
    have hh : (1:ℝ)/3 < s.re := hKV hs
    change -(1:ℝ)/6 < s.re
    linarith
  have hcoef : ∀ i : Fin (Module.finrank ℂ S), ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ K, ‖B₀.repr (f s) i‖ ≤ C := by
    intro i
    have hcont : ContinuousOn (fun s => B₀.repr (f s) i) K :=
      (B₀.coord i).continuous_of_finiteDimensional.comp_continuousOn
        (hf.continuousOn.mono hKΩ)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨max 0 C, le_max_left _ _, fun s hs => (hC s hs).trans (le_max_right _ _)⟩
  choose C hC hCb using hcoef
  let K₀ := (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K
  have hK₀ : KPLiteralRaw.IwasawaCompact F ζ hζ K₀ :=
    ⟨(KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).compact,
      (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).decomposition,
      KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ⟩
  have hmajor : ∀ i : Fin (Module.finrank ℂ S),
      ∃ (M : ℝ) (b : KPContActualChamberNormalSeries.Q F → ℝ),
      0 ≤ M ∧ Summable b ∧ (∀ q, 0 ≤ b q) ∧
      ∀ s ∈ K, ∀ q xb, xb ∈ B → ∀ c ∈ D, ∀ t : ℝ, 0 ≤ t →
        ‖KPContActualSphericalFlatStage.L F ζ hζ U ι s (B₀ i)
          (KPContActualChamberNormalSeries.lift F ζ hζ q *
            (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
              (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,t))) * c.val))‖ ≤
        b q * Real.exp (M*t) := by
    intro i
    obtain ⟨φ, hφ⟩ := ChamberFlatSource.actual_fixedVector_flat F ζ hζ U ι (B₀ i)
    obtain ⟨M, b, hM, hb, hbpos, hbound⟩ := compact_parameter_majorant F ζ hζ K₀ hK₀ φ K hK hKV B hB D hD
    refine ⟨M, b, hM, hb, hbpos, ?_⟩
    intro s hs q xb hxb c hc t ht
    have hl : KPContActualChamberNormalSeries.lift F ζ hζ q =
        KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) := by
      unfold KPContActualChamberNormalSeries.lift KPContFlatRationalCosetCovariance.matrixRationalHom
      change KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F
          (Quotient.out q)) = _
      rw [KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_lift]
      exact (KPLiteralExceptionalResidue.rationalLift_eq_constructed F ζ hζ (Quotient.out q)).symm
    rw [hl, ← hφ]
    exact hbound s hs q xb hxb c hc t ht
  choose M b hM hb hbpos hbound using hmajor
  let M₀ := ∑ i, M i
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg (fun i _ => hM i)
  have hMle : ∀ i, M i ≤ M₀ := fun i =>
    Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)
  let b₀ := fun q => ∑ i, C i * b i q
  have hb₀ : Summable b₀ := summable_sum (fun i _ => (hb i).mul_left (C i))
  have hb₀pos : ∀ q, 0 ≤ b₀ q := fun q => Finset.sum_nonneg (fun i _ => mul_nonneg (hC i) (hbpos i q))
  refine ⟨∑' q, b₀ q, M₀, tsum_nonneg hb₀pos, hM₀, ?_⟩
  intro s hs xb hxb c hc t ht
  let g := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (xb,t))) * c.val
  have hterm : ∀ q, ‖KPContActualChamberNormalSeries.term F ζ hζ U ι f q s g‖ ≤
      b₀ q * Real.exp (M₀*t) := by
    intro q
    have heq : KPContActualChamberNormalSeries.term F ζ hζ U ι f q s g = ∑ i,
        B₀.repr (f s) i * KPContActualSphericalFlatStage.L F ζ hζ U ι s (B₀ i)
          (KPContActualChamberNormalSeries.lift F ζ hζ q * g) := by
      unfold KPContActualChamberNormalSeries.term
      conv_lhs => rw [← B₀.sum_repr (f s)]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    calc
      _ ≤ ∑ i, ‖B₀.repr (f s) i * KPContActualSphericalFlatStage.L F ζ hζ U ι s (B₀ i)
          (KPContActualChamberNormalSeries.lift F ζ hζ q * g)‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * (b i q * Real.exp (M₀*t)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        have he : Real.exp (M i*t) ≤ Real.exp (M₀*t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hMle i) ht)
        exact mul_le_mul (hCb i s hs)
          ((hbound i s hs q xb hxb c hc t ht).trans (mul_le_mul_of_nonneg_left he (hbpos i q)))
          (norm_nonneg _) (hC i)
      _ = _ := by simp only [b₀, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i hi; ring
  have hsum : Summable (fun q => ‖KPContActualChamberNormalSeries.term F ζ hζ U ι f q s g‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hb₀.mul_right _)
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hterm (hb₀.mul_right _)).trans_eq (hb₀.tsum_mul_right _))

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Bruhat.OpenCellSummand
section







noncomputable section
open scoped NumberField Classical
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
abbrev Cover := KPGlobalTorusFunctionData.G F ζ hζ
abbrev ForwardWeyl := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPCubicCoverConstruction.adelicW F ζ hζ)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)

theorem scalar_continuous (s : ℂ) (v : S) :
    Continuous (KPContActualSphericalFlatStage.L F ζ hζ U ι s v) := by
  obtain ⟨φ, hφ⟩ := ChamberFlatSource.actual_fixedVector_flat F ζ hζ U ι v
  exact (show Continuous (φ.val s) from (φ.property.1 s).1.1).congr (fun g => hφ s g)

theorem chamber_lift_eq_rational (q : KPChamberBruhatTwoCells.RationalQuotient F) :
    KPContActualChamberNormalSeries.lift F ζ hζ q =
      KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.rational F ζ hζ
        (Quotient.out q) := by
  unfold KPContActualChamberNormalSeries.lift KPContFlatRationalCosetCovariance.matrixRationalHom
  change KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F
      (Quotient.out q)) = _
  rw [KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_lift]

theorem standard_measurable (s : ℂ) (v : S) (g : Cover F ζ hζ) :
    Measurable (fun x : Adeles F => KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)) := by
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hN := KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ
  exact ((scalar_continuous F ζ hζ U ι s v).comp
    ((continuous_const.mul hN).mul continuous_const)).measurable

theorem open_cell_term (s : ℂ) (v : S) (g : Cover F ζ hζ)
    (t : F) (x : Adeles F) :
    KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (KPContActualChamberNormalSeries.lift F ζ hζ (KPChamberBruhatTwoCells.cellIndex F (some t)) *
        (KPGlobalTorusFunctionData.N F ζ hζ x * g)) =
    KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
        (algebraMap F (Adeles F) t + x) * g) := by
  let v' := KPContFlatSourceRecipe.flatR F ζ hζ s
    (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v)
  change v'.val _ = v'.val _
  rw [chamber_lift_eq_rational]
  change KPChamberBruhatTwoCells.rationalTerm F
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.rational F ζ hζ)
    v'.val (KPGlobalTorusFunctionData.N F ζ hζ x * g)
    (KPChamberBruhatTwoCells.cellIndex F (some t)) = _
  simp only [KPChamberBruhatTwoCells.cellIndex]
  rw [KPChamberBruhatTwoCells.rationalTerm_eq F _ _
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.scalar_rational_borel_invariant
      F ζ hζ s v')]
  have h := KPChamberBruhatTwoCells.open_cell_translate F
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.rational F ζ hζ)
    (KPGlobalTorusFunctionData.Nhom F ζ hζ)
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.compatible_unipotent F ζ hζ)
    v'.val t x g
  change v'.val (_ * (KPGlobalTorusFunctionData.N F ζ hζ x * g)) = _
  dsimp only [KPGlobalTorusFunctionData.Nhom, MonoidHom.coe_mk, OneHom.coe_mk] at h
  simp only [toAdd_ofAdd] at h
  rw [← mul_assoc, h]
  simpa only [mul_assoc] using
    KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.section_signed_weyl
      F ζ hζ s v' (KPGlobalTorusFunctionData.N F ζ hζ
        (algebraMap F (Adeles F) t + x) * g)

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RaisingOperators.ChamberWordSums
section








noncomputable section
open scoped Classical NumberField Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualWordChamber
open KPContActualSphericalRightFieldIdentification
open KPContActualChamberNormalSeries
open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def wordReindex (w : List (Fin (groupDimension F))) : Word F :=
  w.map (fun b => actualBasisReindex F (lieEnumeration F b))

theorem actualRightWord_eq_rightWord (w : List (Fin (groupDimension F)))
    (u : KPGlobalTorusFunctionData.G F ζ hζ → ℂ) :
    actualRightWord F ζ hζ w u = rightWord F ζ hζ (wordReindex F w) u := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change actualRight F ζ hζ b (actualRightWord F ζ hζ w u) = _
    rw [ih]
    funext g
    change deriv (fun t : ℝ => _) 0 = deriv (fun t : ℝ => _) 0
    congr 1
    funext t
    rw [actual_frame_ray_eq_flow F]
    rfl

variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S)

theorem actualRightWord_eq_tsum (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (w : List (Fin (groupDimension F))) (s : ℂ) (hs : s ∈ V)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    actualRightWord F ζ hζ w (E F ζ hζ U ι f s) g =
      ∑' q : Q F, actualRightWord F ζ hζ w (term F ζ hζ U ι f q s) g := by
  simp_rw [actualRightWord_eq_rightWord]
  simpa only [mixedJet, iteratedDerivWithin_zero] using
    mixedJet_eq_tsum F ζ hζ U ι f hι hf 0 (wordReindex F w) s hs g

theorem actualRightWord_summable (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (w : List (Fin (groupDimension F))) (s : ℂ) (hs : s ∈ V)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    Summable (fun q : Q F => actualRightWord F ζ hζ w (term F ζ hζ U ι f q s) g) := by
  simp_rw [actualRightWord_eq_rightWord]
  simpa only [mixedJet, iteratedDerivWithin_zero] using
    (mixed_summable F ζ hζ U ι f hι hf 0 (wordReindex F w) s hs g).of_norm

theorem actualRightWord_left_translate (w : List (Fin (groupDimension F)))
    (u : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (a g : KPGlobalTorusFunctionData.G F ζ hζ) :
    actualRightWord F ζ hζ w (fun h => u (a * h)) g =
      actualRightWord F ζ hζ w u (a * g) := by
  induction w generalizing g with
  | nil => rfl
  | cons b w ih =>
    simp only [actualRightWord, actualRight]
    congr 1
    funext t
    rw [ih, mul_assoc]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualWordChamber

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ArchimedeanRootTransport
section






noncomputable section
open scoped Classical NumberField
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archDiagonalIdele_lift (u : InfinitePlace F → ℝ) :
    KPRationalAdelicSplitting.pglA F ζ hζ (archDiagonalIdele F ζ hζ u) =
      (KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val := by
  unfold KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A
    KPContFlatArchDiagonalMultiplier.aInfinity KPGlobalTorusFunctionData.torusArchChart
    KPGlobalTorusFunctionData.archDiagonalLift
  apply congrArg
  apply congrArg
  ext v
  change KPStandardLocalRootLifts.A F ζ hζ v
    (Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v)
      (archDiagonalIdele F ζ hζ u)) = KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ
        (fun w => (Real.exp (u w) : ℂ)) v
  cases v with
  | inr q =>
    simp only [KPRationalAdelicSplitting.ATuple, KPRationalAdelicSplitting.ACoordinates,
      archDiagonalIdele, KPAdelicCoverRestrictedProduct.adeleEval,
      KPGlobalTorusFunctionData.archDiagonalTuple]
    exact KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inr q)
  | inl w =>
    simp only [KPRationalAdelicSplitting.ATuple, KPRationalAdelicSplitting.ACoordinates,
      archDiagonalIdele, KPAdelicCoverRestrictedProduct.adeleEval,
      KPGlobalTorusFunctionData.archDiagonalTuple]
    congr 1
    apply Units.ext
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w) : ℂ) = _
    simp

theorem forward_root_arch_transport (u : InfinitePlace F → ℝ) (x : Adeles F) :
    ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
      (KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val =
    (KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ (fun w => -u w)).val *
      (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
        (x * ((archDiagonalIdele F ζ hζ u)⁻¹).val)) := by
  have hN : ∀ x, KPGlobalTorusFunctionData.N F ζ hζ x =
      KPRationalAdelicSplitting.pglN F ζ hζ x := by
    intro x
    rfl
  rw [← archDiagonalIdele_lift, hN, mul_assoc,
    KPRationalAdelicSplitting.quotient_upper_diagonal, ← mul_assoc]
  change KPRationalAdelicSplitting.pglW F ζ hζ *
    KPRationalAdelicSplitting.pglA F ζ hζ (archDiagonalIdele F ζ hζ u) * _ = _
  rw [KPRationalAdelicSplitting.quotient_weyl_diagonal,
    ← archDiagonalIdele_neg, archDiagonalIdele_lift, mul_assoc]
  rfl

theorem forward_integrand_arch_transport
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (s : ℂ) (v : S) (u : InfinitePlace F → ℝ) (x : Adeles F) (g : Cover F ζ hζ) :
    KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val * g)) =
    Complex.exp (-(((4 : ℂ) / 3 + 2 * s) * ((∑ w, u w : ℝ) : ℂ))) *
      KPContActualSphericalFlatStage.L F ζ hζ U ι s v
        (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
          (x * ((archDiagonalIdele F ζ hζ u)⁻¹).val) * g) := by
  rw [← mul_assoc, forward_root_arch_transport, mul_assoc]
  have h := KPContFlatArchDiagonalMultiplier.flatR_covariance F ζ hζ s
    (fun w => -u w) (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v)
    (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
      (x * ((archDiagonalIdele F ζ hζ u)⁻¹).val) * g)
  change (KPContFlatSourceRecipe.flatR F ζ hζ s
    (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v)).val _ =
    Complex.exp _ * (KPContFlatSourceRecipe.flatR F ζ hζ s
      (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v)).val _
  simpa only [Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg] using h

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.TestFriedrichsRealization
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorTestFriedrichs

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

structure Properties : Prop where

  smooth_tests : KPContActualSectorSmoothTestModules.Properties
    (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H)

  embeddings : KPContActualSectorTestEmbeddings.Properties
    (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H)
  scalar_dense : DenseRange
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
  cotangent_dense : DenseRange
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))

  differential : KPContActualSectorTestDifferentialDescent.Properties
    (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H)

  global_green : KPContActualSectorGlobalGreen.Properties
    (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H)

  friedrichs : KPContActualSectorFriedrichsSynthesis.Properties
    F ζ hζ U R P H μG hμG hR realization

  weak_localization : KPContActualSectorFormWeakLocalization.Properties
    F ζ hζ U R P H μG hμG hR realization

  compact_weak_converse : KPContActualSectorCompactWeakFormConverse.Properties
    F ζ hζ U R P H μG hμG hR realization

end DedekindZetaZeroFree.KPContActualSectorTestFriedrichs

namespace DedekindZetaZeroFree

theorem kp_cont_actual_sector_test_friedrichs
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorTestFriedrichs.Properties F ζ hζ U R P H μG hμG hR realization :=
  { smooth_tests :=
      kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization
    embeddings :=
      kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
    scalar_dense :=
      KPContActualSectorFriedrichsSynthesis.scalarDense F ζ hζ U R P H μG hμG hR realization
    cotangent_dense :=
      KPContActualSectorFriedrichsSynthesis.cotangentDense F ζ hζ U R P H μG hμG hR realization
    differential :=
      kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H realization
    global_green :=
      kp_cont_actual_sector_global_green F ζ hζ μG hμG U R hR P H realization
    friedrichs :=
      kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization
    weak_localization :=
      kp_cont_actual_sector_form_weak_localization F ζ hζ μG hμG U R hR P H realization
    compact_weak_converse :=
      kp_cont_actual_sector_compact_weak_form_converse F ζ hζ μG hμG U R hR P H realization }

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJets.Defs
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def ChartHolomorphicOn (a : ActualChart (U := U) (H := H))
    (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ) : Prop :=
  ∀ (C : Set (KPContCotangentActualOverlap.M F)) (hC : IsCompact C), C ⊆ omega a →
    ∀ (n : ℕ) (v : Fin n → KPContCotangentActualOverlap.M F),
      letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
      ∃ j : ℂ → ContinuousMap C ℂ, DifferentiableOn ℂ j O ∧
        ∀ s ∈ O, ∀ x : C, j s x =
          iteratedFDerivWithin ℝ n ((isotropyChart a).coefficient (w s))
            (omega a) x.val v

def Represents (V : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (w : Sections F ζ hζ U R P H) : Prop :=
  (V : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =ᵐ[coveredMeasure F ζ hζ R U]
    (scalarRepresentative F ζ hζ U R P H w).val ∧
  ∃ b : BorelL2Sections F ζ hζ U R P H,
    b.val = w ∧ toSector F ζ hζ U R P H b = V

def Conclusions (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) : Prop :=
  ∃ wk : ℕ → ℂ → Sections F ζ hζ U R P H,
  ∃ W : ℕ → ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U,
    (∀ s ∈ O, wk 0 s = w s) ∧
    (∀ k s, s ∈ O → IsSmoothSections F ζ hζ U R P H (wk k s) ∧
      tsupport (sectionNorm F ζ hζ U R P H (wk k s)) ⊆ K) ∧
    (∀ k s, s ∈ O → ∀ i x,
      (wk k s i).val x = iteratedDerivWithin k (fun z => (w z i).val x) O s) ∧
    (∀ k s, s ∈ O → Represents (W k s) (wk k s) ∧
      ∀ V : KPContSectorClosedLpSubspace.H F ζ hζ R U,
        Represents V (wk k s) → V = W k s) ∧
    (∀ k, DifferentiableOn ℂ (W k) O) ∧
    (∀ k s, s ∈ O → iteratedDerivWithin k (W 0) O s = W k s) ∧
    (∀ k (L : Set ℂ), IsCompact L → L ⊆ O →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ L, ‖W k s‖ ≤ B) ∧
    (∀ k s, s ∈ O → ∀ a : ActualChart (U := U) (H := H),
      (fun y : a.domain => (isotropyChart a).coefficient (wk k s)
        (KPContActualCotangentPieceHilbertSum.coordinates a y).val) =ᵐ[a.liftedMeasure]
      (fun y : a.domain => iteratedDerivWithin k
        (fun z => (isotropyChart a).coefficient (w z)
          (KPContActualCotangentPieceHilbertSum.coordinates a y).val) O s)) ∧
    (∀ k s, s ∈ O →
      (W k s : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =ᵐ[coveredMeasure F ζ hζ R U]
      (fun x => iteratedDerivWithin k
        (fun z => (scalarRepresentative F ζ hζ U R P H (w z)).val x) O s))

def IsLocalLaplacianFamily (w v : ℂ → Sections F ζ hζ U R P H)
    (O : Set ℂ) : Prop :=
  ∀ s ∈ O, ∀ a : ActualChart (U := U) (H := H), ∀ x : omega a,
    (isotropyChart a).coefficient (v s) x.val =
      HyperbolicChart.laplacian (d F)
        (liftExtension a (sectionFields (w s) a)) x.val

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJets.CubicRootChartGeometry
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private lemma central_comm (e : rootsOfUnity 3 F) (c : FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ e * c = c * KPCuspGenuineMonodromy.central F ζ hζ e := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨e,rfl⟩) c).symm

private lemma comparison_member (a : ActualChart (U := U) (H := H))
    (g : KPCuspArithmetic.PGL2 F) (e : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (he : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ g * (H.atlas U).representative a.component =
      KPCuspGenuineMonodromy.central F ζ hζ e * (H.atlas U).representative a.component * u.val) :
    g ∈ KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component := by
  have hz : KPCuspGenuineMonodromy.finiteBase F ζ hζ (KPCuspGenuineMonodromy.central F ζ hζ e) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1]
    exact ⟨e, rfl⟩
  have hp := congrArg (KPCuspGenuineMonodromy.finiteBase F ζ hζ) he
  simp only [map_mul, hz, one_mul] at hp
  rw [← MonoidHom.comp_apply, (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1] at hp
  change KPFiniteComponents.diagonal F g ∈
    (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
      (MulAut.conj (KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative a.component))).toMonoidHom
  refine ⟨KPCuspGenuineMonodromy.finiteBase F ζ hζ u.val, ⟨u.val, u.property, rfl⟩, ?_⟩
  change KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative a.component) *
    KPCuspGenuineMonodromy.finiteBase F ζ hζ u.val *
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative a.component))⁻¹ = _
  have ht := congrArg (fun z => z *
    (KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative a.component))⁻¹) hp.symm
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using ht

private lemma separated_member (a : ActualChart (U := U) (H := H))
    (g : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
    (x : KPCuspGenuineMonodromy.SymmetricSpace F) (hx : x ∈ a.domain)
    (hg : (g.val : KPCuspArithmetic.PGL2 F) • x ∈ a.domain) : g ∈ a.Isotropy := by
  let ga : KPContSectorPhaseComponentCharts.ArchComponent F ζ hζ U R P H a.component :=
    ⟨KPContSectorPhaseComponentCharts.complexProjectiveEmbedding F g.val,
      Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩⟩
  have hh : ga ∈ MulAction.stabilizer _ a.center := a.larger.separated ga
    ⟨g.val • x, ⟨x,a.closure_subset (subset_closure hx),
      KPContSectorPhaseComponentCharts.complexProjectiveEmbedding_smul F g.val x⟩,
      a.closure_subset (subset_closure hg)⟩
  change ga • a.center = a.center at hh
  change g.val • a.center = a.center
  exact (KPContSectorPhaseComponentCharts.complexProjectiveEmbedding_smul F g.val a.center).symm.trans hh

private lemma la_al (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) x) = x := by
  funext k; simp [labeledA, labeledAInv]
private lemma al_la (x : KPContCotangentActualOverlap.M F) :
    labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) x) = x := by
  simp [labeledA, labeledAInv]

private lemma root_fibers (a : ActualChart (U := U) (H := H))
    (C : Set (KPContCotangentActualOverlap.M F)) (hD : C ⊆ omega a) (p r : rootsOfUnity 3 F × C) :
    (Quotient.mk (coveredRelation F ζ hζ U)
      (labeledA (placeEquiv F ζ hζ) p.2.val,
        KPCuspGenuineMonodromy.central F ζ hζ p.1 * (H.atlas U).representative a.component) : CoveredSpherical F ζ hζ U) =
    Quotient.mk (coveredRelation F ζ hζ U)
      (labeledA (placeEquiv F ζ hζ) r.2.val,
        KPCuspGenuineMonodromy.central F ζ hζ r.1 * (H.atlas U).representative a.component) ↔
    ∃ g : Gamma a, r.1 = p.1 * (isotropyArrow a g).root⁻¹ ∧
      r.2.val = (isotropyArrow a g).psi p.2.val := by
  constructor
  · intro he
    obtain ⟨g,u,hx,hc⟩ := Quotient.exact he
    have hcomp : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ g * (H.atlas U).representative a.component =
        KPCuspGenuineMonodromy.central F ζ hζ (p.1⁻¹ * r.1) * (H.atlas U).representative a.component * u.val⁻¹ := by
      rw [← mul_assoc, ← central_comm p.1] at hc
      have ht := congrArg (fun z : FiniteCover F ζ hζ =>
        (KPCuspGenuineMonodromy.central F ζ hζ p.1)⁻¹ * z * u.val⁻¹) hc
      simp only [map_mul, map_inv]
      simpa only [Prod.snd, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using ht.symm
    let gg : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component :=
      ⟨g, comparison_member a g (p.1⁻¹*r.1) u⁻¹ hcomp⟩
    have hfix : gg ∈ a.Isotropy := separated_member a gg _ (hD p.2.property) (by
      change g • labeledA (placeEquiv F ζ hζ) p.2.val ∈ a.domain
      rw [← hx]; exact hD r.2.property)
    let sigma : a.Isotropy := ⟨gg,hfix⟩
    let gamma : Gamma a := ⟨(sigma, r.1⁻¹*p.1), u⁻¹, by
      change _ = KPCuspGenuineMonodromy.central F ζ hζ (r.1⁻¹*p.1)⁻¹ * _ * u.val⁻¹
      simpa only [mul_inv_rev, inv_inv] using hcomp⟩
    refine ⟨gamma, ?_, ?_⟩
    · change r.1 = p.1 * (r.1⁻¹*p.1)⁻¹
      group
    · change r.2.val = labeledAInv (placeEquiv F ζ hζ)
        ((1⁻¹ * g * 1) • labeledA (placeEquiv F ζ hζ) p.2.val)
      simp only [inv_one, one_mul, mul_one, ← hx, al_la]
  · rintro ⟨g,hr,hx⟩
    apply Quotient.sound
    refine ⟨g.val.1.val.val, (isotropyArrow a g).levelLift⁻¹, ?_, ?_⟩
    · have hx' := congrArg (labeledA (placeEquiv F ζ hζ)) hx
      simpa [Arrow.psi, coordinateMap, isotropyArrow, isotropyChart, ChartKind.representative, la_al] using hx'
    · have hc := (isotropyArrow a g).finite_comparison
      change KPCuspGenuineMonodromy.central F ζ hζ r.1 * (H.atlas U).representative a.component =
        KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (isotropyArrow a g).gamma *
          (KPCuspGenuineMonodromy.central F ζ hζ p.1 * (H.atlas U).representative a.component) *
            ((isotropyArrow a g).levelLift.val)⁻¹
      rw [hr, map_mul]
      rw [← mul_assoc (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ _), ← central_comm p.1]
      conv_rhs => rw [mul_assoc _ _ ((H.atlas U).representative a.component)]
      rw [hc]
      simp [mul_assoc]

private lemma base_raw_root (a : ActualChart (U := U) (H := H))
    (e : rootsOfUnity 3 F) (x : KPContCotangentActualOverlap.M F) :
    KPContSectorCoveredQuotientVocabulary.q F ζ hζ U
      (Quotient.mk (coveredRelation F ζ hζ U)
        (labeledA (placeEquiv F ζ hζ) x,
         KPCuspGenuineMonodromy.central F ζ hζ e * (H.atlas U).representative a.component)) = q a x := by
  have he := q_z F ζ hζ U e (Quotient.mk (coveredRelation F ζ hζ U)
    (labeledA (placeEquiv F ζ hζ) x, (H.atlas U).representative a.component))
  rw [z_mk] at he
  exact he

theorem compact_root_chart_geometry_source (a : ActualChart (U := U) (H := H))
    (C : Set (KPContCotangentActualOverlap.M F)) (hC : IsCompact C) (hD : C ⊆ omega a)
    (hI : ∀ g : Gamma a, (isotropyArrow a g).psi '' C = C) :
    let Q : rootsOfUnity 3 F × C → CoveredSpherical F ζ hζ U := fun p =>
      Quotient.mk (coveredRelation F ζ hζ U)
        (labeledA (placeEquiv F ζ hζ) p.2.val,
         KPCuspGenuineMonodromy.central F ζ hζ p.1 * (H.atlas U).representative a.component)
    Set.range Q = KPContSectorCoveredQuotientVocabulary.q F ζ hζ U ⁻¹' (q a '' C) ∧
      ∀ p r, Q p = Q r ↔ ∃ g : Gamma a,
        r.1 = p.1 * (isotropyArrow a g).root⁻¹ ∧
        r.2.val = (isotropyArrow a g).psi p.2.val := by
  dsimp only
  refine ⟨Set.Subset.antisymm ?_ ?_, root_fibers a C hD⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.2.val, p.2.property, (base_raw_root a p.1 p.2.val).symm⟩
  · rintro z ⟨x, hx, he⟩
    let v : CoveredSpherical F ζ hζ U := Quotient.mk (coveredRelation F ζ hζ U)
      (labeledA (placeEquiv F ζ hζ) x, (H.atlas U).representative a.component)
    have hv : KPContSectorCoveredQuotientVocabulary.q F ζ hζ U v = q a x := by
      have ht := base_raw_root a (1 : rootsOfUnity 3 F) x
      simpa [v] using ht
    obtain ⟨e, he⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ U v z).mp (hv.trans he)
    refine ⟨(e, ⟨x,hx⟩), ?_⟩
    rw [he, z_mk]

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.FiniteAdditiveLevelsAndAnnihilators
section









section

namespace DedekindZetaZeroFree.ThetaFiniteCutoff.PhaseSublevels

open NumberField IsDedekindDomain

theorem exists_additive_dual_level
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : ContinuousAddChar (v.adicCompletion F))
    (he : ∃ x, e.toAddChar x ≠ 1)
    (H : AddSubgroup (v.adicCompletion F))
    (hHcompact : IsCompact (H : Set (v.adicCompletion F)))
    (hHopen : IsOpen (H : Set (v.adicCompletion F))) :
    ∃ B : AddSubgroup (v.adicCompletion F),
      IsCompact (B : Set (v.adicCompletion F)) ∧
      IsOpen (B : Set (v.adicCompletion F)) ∧
      ∀ z : v.adicCompletion F,
        (∀ t ∈ B, e.toAddChar (z * t) = 1) ↔ z ∈ H := by
  let χ : AddChar (v.adicCompletion F) Circle :=
    { toFun := fun x => ⟨e.toAddChar x, mem_sphere_zero_iff_norm.mpr (e.unitary x)⟩
      map_zero_eq_one' := by
        apply Subtype.ext
        exact e.toAddChar.map_zero_eq_one
      map_add_eq_mul' := by
        intro x y
        apply Subtype.ext
        exact e.toAddChar.map_add_eq_mul x y }
  have hχ : Continuous χ := e.continuous_toFun.subtype_mk _
  obtain ⟨a, ha⟩ :=
    KPExceptionalRaw.FiniteSource.TameWhittakerSteps.RawTransport.scalar_global F v χ hχ
  have heq (x : v.adicCompletion F) :
      e.toAddChar x = (localFiniteCharacter F v (x * a) : ℂ) :=
    congrArg (fun c : Circle => (c : ℂ)) (ha x)
  have hane : a ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := he
    apply hx
    rw [heq, hz, mul_zero]
    simp
  let A := localFiniteAnnihilator F v H
  let f : v.adicCompletion F →+ v.adicCompletion F :=
    { toFun := fun t => a * t
      map_zero' := mul_zero a
      map_add' := mul_add a }
  let B := A.comap f
  have hAc : IsCompact (A : Set (v.adicCompletion F)) :=
    isCompact_localFiniteAnnihilator F v H hHcompact hHopen
  have hAo : IsOpen (A : Set (v.adicCompletion F)) :=
    isOpen_localFiniteAnnihilator F v H hHcompact hHopen
  refine ⟨B, (Homeomorph.mulLeft₀ a hane).isCompact_preimage.mpr hAc,
    hAo.preimage (continuous_const.mul continuous_id), ?_⟩
  intro z
  have hd : (∀ u ∈ A, localFiniteCharacter F v (u * z) = 1) ↔ z ∈ H := by
    change z ∈ localFiniteAnnihilator F v (localFiniteAnnihilator F v H) ↔ z ∈ H
    rw [localFiniteAnnihilator_localFiniteAnnihilator F v H hHcompact hHopen]
  rw [← hd]
  constructor
  · intro hz u hu
    have ht : a⁻¹ * u ∈ B := by
      change a * (a⁻¹ * u) ∈ A
      simpa [← mul_assoc, hane] using hu
    have h := hz (a⁻¹ * u) ht
    rw [heq] at h
    have hm : z * (a⁻¹ * u) * a = u * z := by
      field_simp
    rw [hm] at h
    exact Subtype.ext (by simpa using h)
  · intro hz t ht
    change a * t ∈ A at ht
    rw [heq]
    have h := hz (a * t) ht
    have hm : z * t * a = a * t * z := by ring
    rw [hm, h]
    rfl

end DedekindZetaZeroFree.ThetaFiniteCutoff.PhaseSublevels

end

section

namespace DedekindZetaZeroFree.ThetaFiniteCutoff.PhaseSublevels

open NumberField IsDedekindDomain

theorem exists_uniform_phase_sublevel
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : ContinuousAddChar (v.adicCompletion F))
    (B : AddSubgroup (v.adicCompletion F))
    (hBopen : IsOpen (B : Set (v.adicCompletion F)))
    (M : ℝ) :
    ∃ J : AddSubgroup (v.adicCompletion F), J ≤ B ∧
      IsOpen (J : Set (v.adicCompletion F)) ∧
      ∀ z : v.adicCompletion F, ‖z‖ ≤ M →
        ∀ j ∈ J, e.toAddChar (z * j) = 1 := by
  let ψ : AddChar (v.adicCompletion F) Circle :=
    { toFun := fun x => ⟨e.toAddChar x, mem_sphere_zero_iff_norm.mpr (e.unitary x)⟩
      map_zero_eq_one' := by
        apply Circle.ext
        exact e.toAddChar.map_zero_eq_one
      map_add_eq_mul' := by
        intro x y
        apply Circle.ext
        exact e.toAddChar.map_add_eq_mul x y }
  have hψ : Continuous ψ := e.continuous_toFun.subtype_mk _
  obtain ⟨r, hr, hkill⟩ := KPFiniteLocal.character_trivial_near_zero ψ hψ
  let D : ℝ := max M 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let L : AddSubgroup (v.adicCompletion F) :=
    { carrier := {x | ‖x‖ < r / D}
      zero_mem' := by simpa using div_pos hr hD
      add_mem' := by
        intro x y hx hy
        exact (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
      neg_mem' := by intro x hx; simpa using hx }
  refine ⟨B ⊓ L, inf_le_left, ?_, ?_⟩
  · exact hBopen.inter (by
      change IsOpen {x : v.adicCompletion F | ‖x‖ < r / D}
      simpa only [Metric.ball, dist_zero_right] using
        (Metric.isOpen_ball : IsOpen (Metric.ball (0 : v.adicCompletion F) (r / D))))
  · intro z hz j hj
    have hj' : ‖j‖ < r / D := hj.2
    have hz' : ‖z‖ ≤ D := hz.trans (by dsimp [D]; linarith [le_max_left M 0])
    have hprod : ‖z * j‖ < r := by
      rw [norm_mul]
      calc
        ‖z‖ * ‖j‖ ≤ D * ‖j‖ := mul_le_mul_of_nonneg_right hz' (norm_nonneg j)
        _ < D * (r / D) := mul_lt_mul_of_pos_left hj' hD
        _ = r := mul_div_cancel₀ r (ne_of_gt hD)
    exact congrArg (fun c : Circle => (c : ℂ)) (hkill (z * j) hprod)

end DedekindZetaZeroFree.ThetaFiniteCutoff.PhaseSublevels

end

section

namespace DedekindZetaZeroFree
namespace ThetaFiniteCutoff

noncomputable section
open scoped Classical
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

abbrev LocalUnits (A : SArithmeticData F) (v : A.Sf) :=
  (v.val.adicCompletion F)ˣ

theorem additive_quotient_character_sum
    {k : Type*} [CommRing k] [TopologicalSpace k] [IsTopologicalAddGroup k]
    (e : AddChar k ℂ) (B J : AddSubgroup k) (hJB : J ≤ B)
    (hB : IsCompact (B : Set k)) (hJ : IsOpen (J : Set k))
    (z : k) (hzJ : ∀ j ∈ J, e (z * j) = 1) :
    letI := KPRootAverage.finite_levelQuotient B J hJB hB hJ
    letI := Fintype.ofFinite (KPRootAverage.LevelQuotient B J)
    (Fintype.card (KPRootAverage.LevelQuotient B J) : ℂ)⁻¹ *
      ∑ q : KPRootAverage.LevelQuotient B J,
        e (z * (KPRootAverage.representative B J q : k)) =
      if ∀ t ∈ B, e (z * t) = 1 then 1 else 0 := by
  letI := KPRootAverage.finite_levelQuotient B J hJB hB hJ
  letI := Fintype.ofFinite (KPRootAverage.LevelQuotient B J)
  let χ := (e.mulShift z).toMonoidHom.toHomUnits
  have hχJ : ∀ j ∈ J, χ (Multiplicative.ofAdd j) = 1 := by
    intro j hj
    apply Units.ext
    simpa [χ, AddChar.mulShift_apply, mul_comm] using hzJ j hj
  let χq := KPRootAverage.quotientCharacter χ B J hχJ
  let f : Multiplicative (KPRootAverage.LevelQuotient B J) →* ℂ :=
    (Units.coeHom ℂ).comp χq
  have hf (q : KPRootAverage.LevelQuotient B J) :
      f (Multiplicative.ofAdd q) =
        e (z * (KPRootAverage.representative B J q : k)) := by
    simp [f, χq, KPRootAverage.quotientCharacter, χ, mul_comm]
  have hiff : f = 1 ↔ ∀ t ∈ B, e (z * t) = 1 := by
    constructor
    · intro h t ht
      have hm := KPRootAverage.quotientCharacter_mk χ B J hχJ (⟨t, ht⟩ : B)
      have hu := congrArg (fun w : ℂˣ => (w : ℂ)) hm
      have hv : f (Multiplicative.ofAdd
          (QuotientAddGroup.mk' (J.addSubgroupOf B) (⟨t, ht⟩ : B))) = 1 := by
        rw [h]; rfl
      rw [show f (Multiplicative.ofAdd
          (QuotientAddGroup.mk' (J.addSubgroupOf B) (⟨t, ht⟩ : B))) =
          e (z * t) by
            change (χq _ : ℂ) = _
            rw [hu]
            simp [χ, mul_comm]] at hv
      exact hv
    · intro h
      apply MonoidHom.ext
      intro q
      exact (hf (Multiplicative.toAdd q)).trans
        (h _ (KPRootAverage.representative B J _).property)
  have hsum : (∑ q : KPRootAverage.LevelQuotient B J,
      e (z * (KPRootAverage.representative B J q : k))) =
      ∑ q : Multiplicative (KPRootAverage.LevelQuotient B J), f q := by
    change (∑ q : KPRootAverage.LevelQuotient B J, _) = _
    simp_rw [← hf]
    exact Fintype.sum_equiv (Multiplicative.ofAdd : _ ≃ _) _ _ (fun _ => rfl)
  rw [hsum]
  by_cases h : ∀ t ∈ B, e (z * t) = 1
  · rw [if_pos h, hiff.mpr h]
    simp only [MonoidHom.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    rw [Fintype.card_congr (Multiplicative.ofAdd :
      KPRootAverage.LevelQuotient B J ≃ Multiplicative (KPRootAverage.LevelQuotient B J)).symm]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
      (Fintype.card_ne_zero : Fintype.card (KPRootAverage.LevelQuotient B J) ≠ 0))
  · rw [if_neg h, sum_hom_units_eq_zero f (fun he => h (hiff.mp he)), mul_zero]

end
end ThetaFiniteCutoff
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Haar.PolarProduct
section







namespace DedekindZetaZeroFree.ThetaPositiveSheetMellin
noncomputable section
open MeasureTheory NumberField
open scoped Classical ENNReal
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

instance archMeasurableSpace (w : InfinitePlace F) : MeasurableSpace w.Completionˣ :=
  borel _

instance finiteMeasurableSpace (A : SArithmeticData F) (v : A.Sf) :
    MeasurableSpace (ThetaFiniteCutoff.LocalUnits A v) := borel _

instance archBorelSpace (w : InfinitePlace F) : BorelSpace w.Completionˣ := ⟨rfl⟩

instance finiteBorelSpace (A : SArithmeticData F) (v : A.Sf) :
    BorelSpace (ThetaFiniteCutoff.LocalUnits A v) := ⟨rfl⟩

def polarUnit (A : SArithmeticData F) (w : InfinitePlace F)
    (p : ThetaProfileHaarSheets.PositiveAxis × Circle) : w.Completionˣ :=
  ThetaProfileHaarSheets.sqrtUnit A w p.1 *
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (A.complex_place w)).symm.toMonoidHom p.2.toUnits

def archHaar (A : SArithmeticData F) (w : InfinitePlace F)
    (ν : Measure Circle) : Measure w.Completionˣ :=
  Measure.map (polarUnit A w) (ThetaProfileHaarSheets.positiveHaar.prod ν)

def productHaar (A : SArithmeticData F)
    (μ : ∀ v : A.Sf, Measure (ThetaFiniteCutoff.LocalUnits A v))
    (ν : InfinitePlace F → Measure Circle) : Measure A.G :=
  @Measure.map _ A.G
    (Prod.instMeasurableSpace) (ThetaProfileHaarSheets.groupMeasurableSpace A)
    (fun p => p)
    ((Measure.pi (fun w => archHaar A w (ν w))).prod (Measure.pi μ))

abbrev PA := ThetaProfileHaarSheets.PositiveAxis
 instance instLocallyCompactSpacePolarHaarPositiveAxis : LocallyCompactSpace PA := isOpen_Ioi.locallyCompactSpace
 instance instIsTopologicalGroupPolarHaarPositiveAxis : IsTopologicalGroup PA where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.inv₀ (fun x => x.property.ne')
 def complexPolar (p : PA × Circle) : ℂˣ :=
  Units.mk0 ((Real.sqrt (p.1 : ℝ) : ℂ) * p.2) (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p.1.property).ne') p.2.coe_ne_zero)
 def polarInverse (z : ℂˣ) : PA × Circle :=
  (⟨‖(z : ℂ)‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr z.ne_zero)⟩,
    ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      simp [norm_div, norm_pos_iff.mpr z.ne_zero, z.ne_zero]⟩)
 theorem complexPolar_left_inv (p : PA × Circle) :
    polarInverse (complexPolar p) = p := by
  rcases p with ⟨⟨t, ht⟩, w⟩
  have hs := Real.sqrt_pos.mpr ht
  apply Prod.ext
  · apply Subtype.ext
    simp [polarInverse, complexPolar, norm_mul, abs_of_pos hs, Real.sq_sqrt ht.le]
  · apply Circle.ext
    simp [polarInverse, complexPolar, norm_mul, abs_of_pos hs]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
 theorem complexPolar_right_inv (z : ℂˣ) :
    complexPolar (polarInverse z) = z := by
  apply Units.ext
  simp [complexPolar, polarInverse, Real.sqrt_sq (norm_nonneg _)]
  field_simp
 theorem complexPolar_mul (p q : PA × Circle) :
    complexPolar (p * q) = complexPolar p * complexPolar q := by
  apply Units.ext
  have h : ((p.1 * q.1 : PA) : ℝ) = (p.1 : ℝ) * (q.1 : ℝ) := rfl
  simp only [complexPolar, Units.val_mk0, Units.val_mul, Prod.fst_mul, Prod.snd_mul,
    h, Circle.coe_mul, Real.sqrt_mul p.1.property.le, Complex.ofReal_mul]
  ring
 theorem complexPolar_continuous : Continuous complexPolar := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)
 theorem polarInverse_continuous : Continuous polarInverse := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact Units.continuous_val.norm.pow 2
  · apply Continuous.subtype_mk
    exact Units.continuous_val.div
      (Complex.continuous_ofReal.comp Units.continuous_val.norm)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
 def complexPolarEquiv : (PA × Circle) ≃ₜ* ℂˣ where
  toFun := complexPolar
  invFun := polarInverse
  left_inv := complexPolar_left_inv
  right_inv := complexPolar_right_inv
  map_mul' := complexPolar_mul
  continuous_toFun := complexPolar_continuous
  continuous_invFun := polarInverse_continuous
 def completionUnitsEquiv (A : SArithmeticData F) (w : InfinitePlace F) :
    ℂˣ ≃ₜ* w.Completionˣ where
  toMulEquiv := Units.mapEquiv
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm.toMulEquiv
  continuous_toFun := Units.continuous_map
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).symm.continuous
  continuous_invFun := Units.continuous_map
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).continuous
def polarEquiv (A : SArithmeticData F) (w : InfinitePlace F) :
    (PA × Circle) ≃ₜ* w.Completionˣ :=
  complexPolarEquiv.trans (completionUnitsEquiv A w)
theorem polarEquiv_eq (A : SArithmeticData F) (w : InfinitePlace F)
    (p : PA × Circle) : polarEquiv A w p = polarUnit A w p := by
  apply Units.ext
  simp [polarEquiv, completionUnitsEquiv, complexPolarEquiv, complexPolar,
    polarUnit, ThetaProfileHaarSheets.sqrtUnit, Units.mapEquiv, Units.map,
    map_mul]

instance archHaar_isHaarMeasure (A : SArithmeticData F) (w : InfinitePlace F)
    (ν : Measure Circle) [ν.IsHaarMeasure] : (archHaar A w ν).IsHaarMeasure := by
  have h : polarUnit A w = polarEquiv A w := funext (fun p => (polarEquiv_eq A w p).symm)
  unfold archHaar
  rw [h]
  exact (polarEquiv A w).isHaarMeasure_map _

theorem groupMeasurableSpace_eq_prod (A : SArithmeticData F) :
    ThetaProfileHaarSheets.groupMeasurableSpace A = Prod.instMeasurableSpace := by
  haveI hc : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w => by
    rcases InfinitePlace.isReal_or_isComplex w with h | h
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal h).toHomeomorph.isInducing
        |>.secondCountableTopology
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex h).toHomeomorph.isInducing
        |>.secondCountableTopology
  haveI hu : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ := fun w => by
    haveI := hc w
    exact (unitsHomeomorphNeZero (G₀ := w.Completion)).isInducing.secondCountableTopology
  haveI hf : ∀ v : A.Sf, SecondCountableTopology (ThetaFiniteCutoff.LocalUnits A v) := fun v => by
    exact (unitsHomeomorphNeZero (G₀ := v.val.adicCompletion F)).isInducing.secondCountableTopology
  letI : MeasurableSpace A.G := Prod.instMeasurableSpace
  exact (Prod.borelSpace (α := (w : InfinitePlace F) → w.Completionˣ)
    (β := (v : A.Sf) → ThetaFiniteCutoff.LocalUnits A v)).measurable_eq.symm

instance productHaar_isHaarMeasure (A : SArithmeticData F)
    (μ : ∀ v : A.Sf, Measure (ThetaFiniteCutoff.LocalUnits A v))
    (ν : InfinitePlace F → Measure Circle)
    [∀ v, (μ v).IsHaarMeasure] [∀ w, (ν w).IsHaarMeasure] :
    (productHaar A μ ν).IsHaarMeasure := by
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ :=
    fun w => Units.isEmbedding_val₀.secondCountableTopology
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : ∀ v : A.Sf, TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    fun v => TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  letI : ∀ v : A.Sf, SecondCountableTopology (ThetaFiniteCutoff.LocalUnits A v) :=
    fun v => Units.isEmbedding_val₀.secondCountableTopology
  letI : ∀ w : InfinitePlace F, LocallyCompactSpace w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  haveI : ∀ w : InfinitePlace F, SigmaFinite (archHaar A w (ν w)) := fun w => inferInstance
  haveI : ∀ v : A.Sf, SigmaFinite (μ v) := fun v => inferInstance
  have hm : (Prod.instMeasurableSpace : MeasurableSpace A.G) =
      ThetaProfileHaarSheets.groupMeasurableSpace A := by
    exact BorelSpace.measurable_eq
  unfold productHaar
  rw [← hm, Measure.map_id']
  infer_instance

end
end DedekindZetaZeroFree.ThetaPositiveSheetMellin

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.FiniteWhittakerProjectors
section






noncomputable section
open scoped Classical Topology NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors

section Algebra
variable {k G V : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (n : Multiplicative k →* G)
  (a : kˣ → G) (e : AddChar k ℂ) (ell : V →ₗ[ℂ] ℂ)

def translateSum {I : Type*} (s : Finset I) (c : I → ℂ) (t : I → k) : V →ₗ[ℂ] V :=
  ∑ i ∈ s, c i • ρ (n (Multiplicative.ofAdd (t i)))

theorem translateSum_apply {I : Type*} (s : Finset I) (c : I → ℂ) (t : I → k)
    (v : V) :
    translateSum ρ n s c t v =
      ∑ i ∈ s, c i • ρ (n (Multiplicative.ofAdd (t i))) v := by
  simp [translateSum]

end Algebra

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Haar.LocalFactorization
section







noncomputable section
namespace DedekindZetaZeroFree.ProbeHaarFactorization
open MeasureTheory NumberField
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

lemma Measure.pi_update_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i₀ : ι) (c : ℝ≥0∞)
    [∀ i, SigmaFinite (Function.update μ i₀ (c • μ i₀) i)] :
    Measure.pi (Function.update μ i₀ (c • μ i₀)) = c • Measure.pi μ := by
  refine Measure.pi_eq (fun s _hs => ?_)
  have hbox : ∏ i, Function.update μ i₀ (c • μ i₀) i (s i) = c * ∏ i, μ i (s i) := by
    have hstep : ∀ i, Function.update μ i₀ (c • μ i₀) i (s i) =
        (if i = i₀ then c else 1) * μ i (s i) := by
      intro i
      by_cases h : i = i₀
      · subst h; rw [Function.update_self, Measure.smul_apply, smul_eq_mul]; simp
      · rw [Function.update_of_ne h]; simp [h]
    have h1 : (∏ i, (if i = i₀ then c else 1)) = c := by
      rw [Finset.prod_eq_single (s := Finset.univ)
        (f := fun i => (if i = i₀ then c else 1)) (a := i₀)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [Finset.prod_congr rfl (fun i _ => hstep i), Finset.prod_mul_distrib, h1]
  rw [Measure.smul_apply, Measure.pi_pi, hbox, smul_eq_mul]

private lemma polarUnit_continuous (A : SArithmeticData F) (w : InfinitePlace F) :
    Continuous (ThetaPositiveSheetMellin.polarUnit A w) := by
  unfold ThetaPositiveSheetMellin.polarUnit ThetaProfileHaarSheets.sqrtUnit
  apply Continuous.mul
  · apply (Units.continuous_map
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).symm.continuous).comp
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_subtype_val.comp continuous_fst))
  · exact (Units.continuous_map
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).symm.continuous).comp
      (show Continuous (fun p : ThetaProfileHaarSheets.PositiveAxis × Circle => p.2.toUnits) from
        Units.isEmbedding_val₀.continuous_iff.mpr
          (continuous_subtype_val.comp continuous_snd))

lemma productHaar_update_smul (A : SArithmeticData F)
    (μ : ∀ v : A.Sf, Measure (ThetaFiniteCutoff.LocalUnits A v))
    (ν : InfinitePlace F → Measure Circle)
    [∀ v, (μ v).IsHaarMeasure] [∀ w, (ν w).IsHaarMeasure]
    (w₀ : InfinitePlace F) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    ThetaPositiveSheetMellin.productHaar A μ (Function.update ν w₀ (c • ν w₀))
      = c • ThetaPositiveSheetMellin.productHaar A μ ν := by
  haveI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  haveI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ :=
    fun w => Units.isEmbedding_val₀.secondCountableTopology
  haveI : ∀ w : InfinitePlace F, LocallyCompactSpace w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  haveI : ∀ v : A.Sf, LocallyCompactSpace (v.val.adicCompletion F) :=
    (PoissonS.finite_components_locallyCompact F A.Sf).1
  haveI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : ∀ v : A.Sf, TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    fun v => TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  haveI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  haveI : ∀ v : A.Sf, SecondCountableTopology (ThetaFiniteCutoff.LocalUnits A v) :=
    fun v => Units.isEmbedding_val₀.secondCountableTopology
  haveI : ∀ v : A.Sf, SigmaFinite (μ v) := fun v => inferInstance
  haveI : (c • ν w₀).IsHaarMeasure := by
    rw [← ENNReal.coe_toNNReal hct, ← ENNReal.smul_def]
    exact Measure.IsHaarMeasure.nnreal_smul _ (by
      intro h
      apply hc0
      rw [← ENNReal.coe_toNNReal hct, h]
      rfl)
  haveI : ∀ w, (Function.update ν w₀ (c • ν w₀) w).IsHaarMeasure := fun w => by
    by_cases h : w = w₀
    · subst w; simpa only [Function.update_self] using (inferInstance : (c • ν w₀).IsHaarMeasure)
    · simpa only [Function.update_of_ne h] using (inferInstance : (ν w).IsHaarMeasure)
  have hs (w : InfinitePlace F) :
      ThetaPositiveSheetMellin.archHaar A w (c • ν w) =
        c • ThetaPositiveSheetMellin.archHaar A w (ν w) := by
    unfold ThetaPositiveSheetMellin.archHaar
    rw [Measure.prod_smul_right, Measure.map_smul c (polarUnit_continuous A w).measurable.aemeasurable]
  have he : (fun w => ThetaPositiveSheetMellin.archHaar A w (Function.update ν w₀ (c • ν w₀) w)) =
      Function.update (fun w => ThetaPositiveSheetMellin.archHaar A w (ν w)) w₀
        (c • ThetaPositiveSheetMellin.archHaar A w₀ (ν w₀)) := by
    funext w
    by_cases h : w = w₀
    · subst w; simp only [Function.update_self, hs]
    · simp only [Function.update_of_ne h]
  haveI : ∀ w, SigmaFinite (ThetaPositiveSheetMellin.archHaar A w (ν w)) := fun w => inferInstance
  haveI : ∀ w, SigmaFinite (Function.update
      (fun w => ThetaPositiveSheetMellin.archHaar A w (ν w)) w₀
        (c • ThetaPositiveSheetMellin.archHaar A w₀ (ν w₀)) w) := by
    rw [← he]; infer_instance
  have hm : (Prod.instMeasurableSpace : MeasurableSpace A.G) =
      ThetaProfileHaarSheets.groupMeasurableSpace A :=
    (ThetaPositiveSheetMellin.groupMeasurableSpace_eq_prod A).symm
  unfold ThetaPositiveSheetMellin.productHaar
  rw [← hm, Measure.map_id', Measure.map_id', he, Measure.pi_update_smul,
    Measure.prod_smul_left]

theorem exists_productHaar_localUnits_eq (A : SArithmeticData F)
    (M : Measure (SLocalProduct F A.Sf)ˣ) [M.IsHaarMeasure] :
    ∃ (μ : ∀ v : A.Sf, Measure (ThetaFiniteCutoff.LocalUnits A v))
      (ν : InfinitePlace F → Measure Circle),
      (∀ v, (μ v).IsHaarMeasure) ∧ (∀ w, (ν w).IsHaarMeasure) ∧
      Measure.map (ProbeSheet.localUnits A)
        (ThetaPositiveSheetMellin.productHaar A μ ν) = M := by
  letI := ProbeSheet.locallyCompact_G A
  letI := ProbeSheet.secondCountable_G A
  letI : BorelSpace (SLocalProduct F A.Sf)ˣ := by
    constructor
    change (borel (SLocalProduct F A.Sf)).comap Units.val = borel _
    rw [← borel_comap, ← (ProbeSheet.units_val_isEmbedding A).isInducing.eq_induced]
  letI : LocallyCompactSpace (SLocalProduct F A.Sf)ˣ :=
    (ProbeSheet.localUnitsContinuous A).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  letI : SecondCountableTopology (SLocalProduct F A.Sf)ˣ :=
    (ProbeSheet.localUnitsContinuous A).symm.toHomeomorph.secondCountableTopology
  letI : ∀ v : A.Sf, LocallyCompactSpace (v.val.adicCompletion F) :=
    (PoissonS.finite_components_locallyCompact F A.Sf).1
  let μ : ∀ v : A.Sf, Measure (ThetaFiniteCutoff.LocalUnits A v) := fun _ => Measure.haar
  let ν : InfinitePlace F → Measure Circle := fun _ => Measure.haar
  haveI : ∀ v, (μ v).IsHaarMeasure := fun v => by dsimp [μ]; infer_instance
  haveI : ∀ w, (ν w).IsHaarMeasure := fun w => by dsimp [ν]; infer_instance
  let M₀ := Measure.map (ProbeSheet.localUnits A) (ThetaPositiveSheetMellin.productHaar A μ ν)
  haveI : M₀.IsHaarMeasure :=
    (ProbeSheet.localUnitsContinuous A).isHaarMeasure_map _
  let c : NNReal := Measure.haarScalarFactor M M₀
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure M M₀).ne'
  let w₀ : InfinitePlace F := Classical.arbitrary _
  let ν' := Function.update ν w₀ (c • ν w₀)
  have hn : ∀ w, (ν' w).IsHaarMeasure := fun w => by
    by_cases h : w = w₀
    · subst w; dsimp [ν']; rw [Function.update_self]
      exact Measure.IsHaarMeasure.nnreal_smul _ hc
    · dsimp [ν']; rw [Function.update_of_ne h]; infer_instance
  refine ⟨μ, ν', fun _ => inferInstance, hn, ?_⟩
  have he : ThetaPositiveSheetMellin.productHaar A μ ν' =
      c • ThetaPositiveSheetMellin.productHaar A μ ν := by
    simpa only [ν', ENNReal.smul_def] using
      productHaar_update_smul A μ ν w₀ (c : ℝ≥0∞) (by exact_mod_cast hc) (by simp)
  have hm : Measurable (ProbeSheet.localUnits A) :=
    (ProbeSheet.localUnitsContinuous A).continuous.measurable
  rw [he, Measure.map_smul c hm.aemeasurable]
  exact (Measure.isMulLeftInvariant_eq_smul M M₀).symm

end DedekindZetaZeroFree.ProbeHaarFactorization

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ScalarQuotientsAndFourierDescent
section










section

noncomputable section

set_option maxHeartbeats 1600000

set_option maxRecDepth 4096

namespace DedekindZetaZeroFree.KPWildNormalizedCoefficientInsertion

open scoped NumberField TensorProduct Classical

open NumberField IsDedekindDomain KPKirillovGenuineSectionCharts KPKirillovFiniteTensor

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

noncomputable instance scalarSectionAddCommGroup
    (w : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (ψ : Multiplicative (K F w) →* ℂˣ) :
    AddCommGroup (Sections F ζ hζ w m ψ ℂ) := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ w m
  letI : AddCommGroup (EqSections (H F ζ hζ w)
      (coefficientRepresentation F ζ hζ w ψ ℂ) 1) := Submodule.addCommGroup _
  letI : AddCommGroup (SmoothInd (H F ζ hζ w)
      (coefficientRepresentation F ζ hζ w ψ ℂ) 1) := Submodule.addCommGroup _
  exact Submodule.addCommGroup (CompactSmoothInd (H F ζ hζ w)
    (coefficientRepresentation F ζ hζ w ψ ℂ) 1)

end DedekindZetaZeroFree.KPWildNormalizedCoefficientInsertion

end

end

section

noncomputable section

open scoped NumberField TensorProduct Classical

open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPWildActualScalarPeriodSource

open KPLocalExceptionalConstruction KPWildPartialPeriodFactorization KPGlobalResidualConstruction

set_option maxHeartbeats 16000000

set_option maxRecDepth 4096

set_option synthInstance.maxHeartbeats 8000000

set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev scalarSection (v : WildPlace F) :=
  KPKirillovGenuineSectionCharts.Sections F ζ hζ v.val
    (KPAdelicCoverCertificatesRaw.depth F ζ hζ v.val)
    (KPWildCompactProjectorKirillov.standardCharacter F v.val) ℂ

noncomputable instance scalarSectionAdd (v : WildPlace F) :
    AddCommGroup (scalarSection F ζ hζ v) := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v.val
    (KPAdelicCoverCertificatesRaw.depth F ζ hζ v.val)
  letI : AddCommGroup (EqSections (KPKirillovGenuineSectionCharts.H F ζ hζ v.val)
      (KPKirillovGenuineSectionCharts.coefficientRepresentation F ζ hζ v.val
        (KPWildCompactProjectorKirillov.standardCharacter F v.val) ℂ) 1) :=
    Submodule.addCommGroup _
  letI : AddCommGroup (SmoothInd (KPKirillovGenuineSectionCharts.H F ζ hζ v.val)
      (KPKirillovGenuineSectionCharts.coefficientRepresentation F ζ hζ v.val
        (KPWildCompactProjectorKirillov.standardCharacter F v.val) ℂ) 1) :=
    Submodule.addCommGroup _
  exact Submodule.addCommGroup _

abbrev scalarTensor := PiTensorProduct ℂ (fun v : WildPlace F => ↥(scalarSection F ζ hζ v))

end DedekindZetaZeroFree.KPWildActualScalarPeriodSource

end

end

section

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DedekindZetaZeroFree.KPWildNormalizedCoefficientInsertion
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain KPKirillovGenuineSectionCharts KPKirillovFiniteTensor

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem exists_normalized_scalar_section
    (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F v m)
    (ψ : Multiplicative (K F v) →* ℂˣ) (hψ : IsLocallyConstant ψ) :
    letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v m
    ∃ f : Sections F ζ hζ v m ψ ℂ,
      sectionValue F ζ hζ v m ψ f 1 = 1 := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v m
  obtain ⟨c, hc, _⟩ := exists_localChart F ζ hζ v m hm
    (1 : (K F v)ˣ) Set.univ isOpen_univ (Set.mem_univ _)
  let t : c.ball.domain := ⟨1, hc⟩
  let a : CompactFunctions c.ball.domain ℂ := ⟨fun _ => 1,
    IsLocallyConstant.const 1, by
      letI : CompactSpace c.ball.domain :=
        isCompact_iff_compactSpace.mp c.ball.compact_domain
      exact HasCompactSupport.of_compactSpace _⟩
  let s := (patchEquiv F ζ hζ v m hm ψ hψ c ℂ).symm a
  have hs : sectionValue F ζ hζ v m ψ s.val (c.lift t) = 1 := by
    have he := congrArg (fun a => a.val t)
      ((patchEquiv F ζ hζ v m hm ψ hψ c ℂ).apply_symm_apply a)
    rw [patchEquiv_value] at he
    exact he
  refine ⟨rightAction F ζ hζ v m hm ψ ℂ (c.lift t) s.val, ?_⟩
  rw [rightAction_apply, one_mul]
  exact hs

variable (W : Finset (HeightOneSpectrum (𝓞 F)))
  (m : W → ℕ) (hm : ∀ v, KPLocalChartTopology.MatrixChartDepth F v.val (m v))
  (ψ : ∀ v : W, Multiplicative (K F v.val) →* ℂˣ)
  (V : W → Type*) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  (ρ : ∀ v : W, Representation ℂ (G F ζ hζ v.val) (V v))
  (D : LocalEmbeddingData F ζ hζ W m hm ψ V ρ)

theorem tensorEvaluation_normalized
    (f : ∀ v, ScalarSections F ζ hζ W m ψ v)
    (hf : ∀ v, sectionValue F ζ hζ v.val (m v) (ψ v) (f v) 1 = 1)
    (e : JacquetTensor F ζ hζ W ψ V ρ) :
    tensorEvaluation F ζ hζ W m ψ V ρ
      (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e) = e := by
  induction e using PiTensorProduct.induction_on with
  | add e d he hd =>
    simp only [TensorProduct.tmul_add, map_add, he, hd]
  | smul_tprod c e =>
    simp only [TensorProduct.tmul_smul, map_smul]
    congr 1
    change PiTensorProduct.map (localEvaluation F ζ hζ W m ψ V ρ)
      (tensorShuffle F ζ hζ W m ψ V ρ
        (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ e)) = _
    calc
      _ = PiTensorProduct.map (localEvaluation F ζ hζ W m ψ V ρ)
          (PiTensorProduct.tprod ℂ (fun v => f v ⊗ₜ[ℂ] e v)) :=
        congrArg (PiTensorProduct.map (localEvaluation F ζ hζ W m ψ V ρ))
          (tensorShuffle_tmul F ζ hζ W m ψ V ρ f e)
      _ = _ := by
        rw [PiTensorProduct.map_tprod]
        simp only [localEvaluation_tmul, hf, one_smul]

def fixedCoefficientMap (f : ∀ v, ScalarSections F ζ hζ W m ψ v) :
    JacquetTensor F ζ hζ W ψ V ρ →ₗ[ℂ] AmbientTensor F W V :=
  (tensorEmbedding F ζ hζ W m hm ψ V ρ D).comp
    (TensorProduct.mk ℂ (SectionTensor F ζ hζ W m ψ)
      (JacquetTensor F ζ hζ W ψ V ρ) (PiTensorProduct.tprod ℂ f))

theorem quotient_fixedCoefficientMap
    (f : ∀ v, ScalarSections F ζ hζ W m ψ v)
    (hf : ∀ v, sectionValue F ζ hζ v.val (m v) (ψ v) (f v) 1 = 1) :
    (tensorQuotient F ζ hζ W ψ V ρ).comp
      (fixedCoefficientMap F ζ hζ W m hm ψ V ρ D f) = LinearMap.id := by
  apply LinearMap.ext
  intro e
  change tensorQuotient F ζ hζ W ψ V ρ
    (tensorEmbedding F ζ hζ W m hm ψ V ρ D
      (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e)) = e
  calc
    _ = tensorEvaluation F ζ hζ W m ψ V ρ
        (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e) :=
      LinearMap.congr_fun (tensor_evaluation_square F ζ hζ W m hm ψ V ρ D) _
    _ = e := tensorEvaluation_normalized F ζ hζ W m ψ V ρ f hf e

theorem fixedCoefficientMap_injective
    (f : ∀ v, ScalarSections F ζ hζ W m ψ v)
    (hf : ∀ v, sectionValue F ζ hζ v.val (m v) (ψ v) (f v) 1 = 1) :
    Function.Injective (fixedCoefficientMap F ζ hζ W m hm ψ V ρ D f) := by
  apply Function.LeftInverse.injective (g := tensorQuotient F ζ hζ W ψ V ρ)
  intro e
  exact LinearMap.congr_fun
    (quotient_fixedCoefficientMap F ζ hζ W m hm ψ V ρ D f hf) e

end DedekindZetaZeroFree.KPWildNormalizedCoefficientInsertion

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.PartialPeriodSourcesAndRootCoinvariants
section








section

noncomputable section

open scoped NumberField TensorProduct Classical

open NumberField IsDedekindDomain

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000

set_option maxRecDepth 4096

set_option synthInstance.maxHeartbeats 1000000

namespace DedekindZetaZeroFree.KPWildActualSectionAction

open KPGlobalResidualConstruction KPWildPartialPeriodFactorization

open KPLocalExceptionalConstruction

open KPKirillovGenuineSectionCharts

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarSection → scalarSection

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarSectionAdd → scalarSectionAdd

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarTensor → scalarTensor

attribute [local instance] scalarSectionAdd

end DedekindZetaZeroFree.KPWildActualSectionAction

end

end

section

noncomputable section

open scoped NumberField TensorProduct Classical

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPWildActualFullImageAction

open KPGlobalResidualConstruction KPWildPartialPeriodFactorization KPLocalExceptionalConstruction

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarSection → scalarSection

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarTensor → scalarTensor

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarSectionAdd → scalarSectionAdd

attribute [local instance] scalarSectionAdd

end DedekindZetaZeroFree.KPWildActualFullImageAction

end

end

section

noncomputable section

open scoped NumberField TensorProduct Classical

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPWildActualFullImageAction

open KPGlobalResidualConstruction KPWildPartialPeriodFactorization KPLocalExceptionalConstruction

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarSection → scalarSection

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarTensor → scalarTensor

open _root_.DedekindZetaZeroFree.KPWildActualScalarPeriodSource renaming scalarSectionAdd → scalarSectionAdd

attribute [local instance] scalarSectionAdd

end DedekindZetaZeroFree.KPWildActualFullImageAction

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.KernelPeriodRealizationAndCoinvariants
section








section

noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPWildKernelUpperBound

open KPLocalExceptionalConstruction KPWildPartialPeriodFactorization

def quotientHaar (F : Type) [Field F] [NumberField F] :
    Measure (KPCompactFourier.AdditiveQuotient F) :=
  Measure.addHaarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (KPCompactFourier.AdditiveQuotient F))

instance quotientHaar_isAddHaarMeasure (F : Type) [Field F] [NumberField F] :
    (quotientHaar F).IsAddHaarMeasure := by
  unfold quotientHaar
  infer_instance

instance quotientHaar_isProbabilityMeasure (F : Type) [Field F] [NumberField F] :
    IsProbabilityMeasure (quotientHaar F) :=
  ⟨by exact Measure.addHaarMeasure_self⟩

end DedekindZetaZeroFree.KPWildKernelUpperBound

end

end

section

noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPWildKernelUpperBound

open KPLocalExceptionalConstruction KPWildPartialPeriodFactorization

def borelRootFiber (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (θ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (b : KPGlobalTorusFunctionData.borel F ζ hζ)
    (x : KPCompactFourier.AdditiveQuotient F) : ℂ :=
  θ (KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F x) * b.val)

structure SourceKernelPeriodRealization
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (V : Type*) [AddCommGroup V] [Module ℂ V] where
  period : V →ₗ[ℂ] ℂ
  kernelFunction : period.ker →ₗ[ℂ] (KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
  faithful : Function.Injective kernelFunction
  continuous : ∀ e, Continuous (kernelFunction e)
  rational_invariant : ∀ e (γ : KPRationalAdelicSplitting.RationalPGL2 F) g,
    kernelFunction e (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) =
      kernelFunction e g
  fiber_continuous : ∀ e b,
    Continuous (borelRootFiber F ζ hζ (kernelFunction e) b)
  fourier_zero : ∀ e b (χ : AddChar (KPCompactFourier.AdditiveQuotient F) Circle),
    Continuous χ →
    (∫ x, borelRootFiber F ζ hζ (kernelFunction e) b x * (χ x : ℂ)
      ∂quotientHaar F) = 0

end DedekindZetaZeroFree.KPWildKernelUpperBound

end
end

section

namespace DedekindZetaZeroFree.KPWildKernelSource

theorem invariant_linearMap_zero_of_coinvariants_subsingleton
    {H U E : Type*} [Monoid H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ H U)
    (hcoinvariants : Subsingleton (Representation.Coinvariants ρ))
    (L : U →ₗ[ℂ] E) (hL : ∀ a, L.comp (ρ a) = L) :
    L = 0 := by
  have hker : Representation.Coinvariants.ker ρ = ⊤ :=
    Submodule.Quotient.subsingleton_iff.1 hcoinvariants
  have hle : Representation.Coinvariants.ker ρ ≤ LinearMap.ker L := by
    rw [Representation.Coinvariants.ker]
    apply Submodule.span_le.2
    rintro _ ⟨⟨a, x⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simpa using LinearMap.congr_fun (hL a) x
  have htop : LinearMap.ker L = ⊤ := le_top.antisymm (hker ▸ hle)
  ext u
  have : u ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  simpa using this

end DedekindZetaZeroFree.KPWildKernelSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Borel.ConstantIntegralInvariance
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPWildActualConstantIntegral
open KPGlobalTorusFunctionData
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem rational_root_invariant
    (θ : G F ζ hζ → ℂ)
    (hθ : ∀ γ g, θ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) = θ g)
    (t : F) (g : G F ζ hζ) :
    θ (N F ζ hζ (algebraMap F (Adeles F) t) * g) = θ g := by
  have he : N F ζ hζ (algebraMap F (Adeles F) t) =
      KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
        (KPRationalAdelicSplitting.rationalPGLQuotient F (KubotaRankTwo.n F t)) := by
    change KPRationalAdelicSplitting.pglN F ζ hζ _ = _
    rw [KPRationalAdelicSplitting.rationalPGLHom_mk]
    unfold KPRationalAdelicSplitting.pglN
    rw [KPRationalAdelicSplitting.N_rational]
  rw [he]
  exact hθ _ g

private theorem fiber_mk
    (θ : G F ζ hζ → ℂ)
    (hθ : ∀ γ g, θ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) = θ g)
    (b : borel F ζ hζ) (z : Adeles F) :
    KPWildRawSourceConstruction.sourceFiber F ζ hζ b θ (QuotientAddGroup.mk z) =
      θ (N F ζ hζ z * b.val) := by
  let R := AdeleRing.principalSubgroup (𝓞 F) F
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_out_eq_add R z
  obtain ⟨s, hs⟩ := r.property
  change θ (N F ζ hζ (Quotient.out (QuotientAddGroup.mk z)) * b.val) = _
  rw [hr, ← hs, add_comm, N_add, mul_assoc, rational_root_invariant F ζ hζ θ hθ]

private theorem borel_root_commutes (b : borel F ζ hζ) (y : Adeles F) :
    ∃ z : Adeles F, b.val * N F ζ hζ y = N F ζ hζ z * b.val := by
  obtain ⟨t, a, hb⟩ := KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization F ζ hζ b
  refine ⟨(p F ζ hζ t : Adeles F) * y, ?_⟩
  have hconj := ActualBorelRetraction.torus_conjugates_root F ζ hζ t y
  have hn : N F ζ hζ a * N F ζ hζ y = N F ζ hζ y * N F ζ hζ a := by
    rw [← N_add, ← N_add, add_comm]
  rw [hb]
  calc
    (t.val * N F ζ hζ a) * N F ζ hζ y = t.val * N F ζ hζ y * N F ζ hζ a := by
      rw [mul_assoc, hn, ← mul_assoc]
    _ = N F ζ hζ ((p F ζ hζ t : Adeles F) * y) * (t.val * N F ζ hζ a) := by
      rw [← hconj]
      group

theorem integral_right_root_eq
    (μ : Measure (KPCompactFourier.AdditiveQuotient F)) [μ.IsAddHaarMeasure]
    (θ : G F ζ hζ → ℂ)
    (hθ : ∀ γ g, θ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) = θ g)
    (b : borel F ζ hζ) (y : Adeles F) :
    (∫ x, KPWildRawSourceConstruction.sourceFiber F ζ hζ b
      (fun g => θ (g * N F ζ hζ y)) x ∂μ) =
      ∫ x, KPWildRawSourceConstruction.sourceFiber F ζ hζ b θ x ∂μ := by
  obtain ⟨z, hz⟩ := borel_root_commutes F ζ hζ b y
  have hshift (x : KPCompactFourier.AdditiveQuotient F) :
      KPWildRawSourceConstruction.sourceFiber F ζ hζ b
          (fun g => θ (g * N F ζ hζ y)) x =
        KPWildRawSourceConstruction.sourceFiber F ζ hζ b θ
          (x + QuotientAddGroup.mk z) := by
    have hx : (QuotientAddGroup.mk (KPCompactFourier.representative F x) :
        KPCompactFourier.AdditiveQuotient F) = x := Quotient.out_eq' x
    have hadd : (QuotientAddGroup.mk (KPCompactFourier.representative F x + z) :
        KPCompactFourier.AdditiveQuotient F) = x + QuotientAddGroup.mk z := by
      rw [QuotientAddGroup.mk_add, hx]
    rw [← hadd, fiber_mk F ζ hζ θ hθ]
    change θ ((N F ζ hζ (KPCompactFourier.representative F x) * b.val) * N F ζ hζ y) = _
    rw [mul_assoc, hz, ← mul_assoc, ← N_add]
  simp_rw [hshift]
  exact integral_add_right_eq_self _ _

end DedekindZetaZeroFree.KPWildActualConstantIntegral

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.OrdinaryImageVanishing
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildOrdinaryImageFunctional
open KPKirillovFiniteTensor KPKirillovGenuineSectionCharts
open _root_.DedekindZetaZeroFree.KPKirillovFiniteTensor renaming scalarSectionAddCommGroup → scalarSectionAddCommGroup
open _root_.DedekindZetaZeroFree.KPKirillovFiniteTensor renaming tensorSectionAddCommGroup → tensorSectionAddCommGroup
attribute [local instance] scalarSectionAddCommGroup tensorSectionAddCommGroup
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (W : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (m : W → ℕ)
  (hm : ∀ v, KPLocalChartTopology.MatrixChartDepth F v.val (m v))
  (ψ : ∀ v : W, Multiplicative (K F v.val) →* ℂˣ)
  (V : W → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  (ρ : ∀ v : W, Representation ℂ (G F ζ hζ v.val) (V v))
  (D : LocalEmbeddingData F ζ hζ W m hm ψ V ρ)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem vanishes (q : W) (E : Submodule ℂ (JacquetTensor F ζ hζ W ψ V ρ))
    (L : AmbientTensor F W V →ₗ[ℂ] ℂ)
    (hL : ∀ (t : K F q.val) z,
      L (ambientAction F ζ hζ W V ρ
        (Function.update (1 : ProductAffine F ζ hζ W) q (n F ζ hζ q.val t)) z) = L z)
    (z : InducedTensor F ζ hζ W m ψ V ρ E) :
    L (subspaceEmbedding F ζ hζ W m hm ψ V ρ D E z) = 0 := by
  let J := LinearMap.range (subspaceEmbedding F ζ hζ W m hm ψ V ρ D E)
  let A := imageSlotRootAction F ζ hζ W m hm ψ V ρ D q E
  let l : J →ₗ[ℂ] ℂ := L.comp J.subtype
  have hi (t : Multiplicative (K F q.val)) : l.comp (A t) = l := by
    ext u
    change L ((A t u).val) = L u.val
    exact (congrArg L (imageSlotRootAction_apply F ζ hζ W m hm ψ V ρ D q E t.toAdd u)).trans
      (hL t.toAdd u.val)
  have hz : l = 0 := KPWildKernelSource.invariant_linearMap_zero_of_coinvariants_subsingleton
    A (image_slot_coinvariants_vanish F ζ hζ W m hm ψ V ρ D q E) l hi
  exact LinearMap.congr_fun hz ((subspaceEmbedding F ζ hζ W m hm ψ V ρ D E).rangeRestrict z)
end DedekindZetaZeroFree.FourierContinuation.WildOrdinaryImageFunctional

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Uniqueness.FourierDensity
section






noncomputable section
open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPWildKernelUpperBound

theorem uniqueFourierDensity
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (θ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hcont : Continuous θ)
    (hrational : ∀ (γ : KPRationalAdelicSplitting.RationalPGL2 F) g,
      θ (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ γ * g) = θ g)
    (hfiber : ∀ b, Continuous (borelRootFiber F ζ hζ θ b))
    (hfourier : ∀ b (χ : AddChar (KPCompactFourier.AdditiveQuotient F) Circle),
      Continuous χ →
      (∫ x, borelRootFiber F ζ hζ θ b x * (χ x : ℂ) ∂quotientHaar F) = 0) :
    θ = 0 := by
  classical
  letI := (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.1
  have hroot (x : KPGlobalTorusFunctionData.Adeles F) :
      KPGlobalTorusFunctionData.N F ζ hζ x ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
    change ∃ A : KPGlobalTorusFunctionData.AdelicMatrixGroup F,
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
        KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
          (KPGlobalTorusFunctionData.N F ζ hζ x) ∧ A 1 0 = 0
    refine ⟨KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalTorusFunctionData.rootTuple F ζ hζ x), rfl, ?_⟩
    apply Prod.ext
    · funext w
      simp [KPAdelicCoverRestrictedProduct.restrictedProjection,
        KPAdelicCoverRestrictedProduct.matrixValue, KPAdelicCoverRestrictedProduct.matrixEntry,
        KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N]
      rfl
    · apply RestrictedProduct.ext
      intro q
      simp [KPAdelicCoverRestrictedProduct.restrictedProjection,
        KPAdelicCoverRestrictedProduct.matrixValue, KPAdelicCoverRestrictedProduct.matrixEntry,
        KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N]
      rfl
  have hB (b : KPGlobalTorusFunctionData.borel F ζ hζ) : θ b.val = 0 := by
    let n := KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F 0)
    let b' : KPGlobalTorusFunctionData.borel F ζ hζ :=
      ⟨n⁻¹ * b.val, (KPGlobalTorusFunctionData.borel F ζ hζ).mul_mem
        ((KPGlobalTorusFunctionData.borel F ζ hζ).inv_mem (hroot _)) b.property⟩
    have havg : (∫ x, borelRootFiber F ζ hζ θ b' x ∂quotientHaar F) = 0 := by
      simpa using hfourier b' 1 continuous_const
    have heq := kp_additive_adelic_fourier_uniqueness F (quotientHaar F)
      (borelRootFiber F ζ hζ θ b') (hfiber b') (fun χ hχ _ => hfourier b' χ hχ) 0
    rw [havg] at heq
    simpa [borelRootFiber, b', n] using heq
  have hθ : (fun g : KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ =>
      θ (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ g)) = 0 := by
    apply kp_rational_adelic_cover_borel_vanishing F
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ)
      (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.2.continuous
      (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.2.isOpenMap
      (KPAdelicCoverRestrictedProduct.projection_surjective F ζ hζ)
      (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ)
      (KPRationalAdelicSplitting.rational_splitting F ζ hζ).2
    · exact hcont.comp QuotientGroup.continuous_mk
    · intro γ g
      have h := hrational (KPRationalAdelicSplitting.rationalPGLQuotient F γ)
        (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ g)
      rw [KPRationalAdelicSplitting.rationalPGLHom_mk] at h
      rw [map_mul]
      exact h
    · intro g hg
      apply hB ⟨KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ g, ?_⟩
      exact ⟨KPAdelicCoverRestrictedProduct.projection F ζ hζ g, rfl, hg⟩
  funext g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  exact congrFun hθ g

end DedekindZetaZeroFree.KPWildKernelUpperBound

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicTraceQuotientCompatibility
section








noncomputable section
open scoped NumberField Classical ENNReal
open MeasureTheory NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
variable (F : Type) [Field F] [NumberField F]

private theorem archMeasure_eq : KPAdditiveHaar.archMeasure F =
    Measure.map (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      (QuotientProbability.finiteLevelInfiniteHaar F) := by
  have hcoord : (fun x : PoissonArch.Space F =>
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
        (mixedEmbedding.euclidean.toMixed F x)) = (PoissonArch.infiniteAdeleToSpace F).symm := by
    funext x
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
    simp only [RingEquiv.apply_symm_apply]
    rw [← PoissonArch.infiniteAdeleToSpace_coordinates,
      ContinuousLinearEquiv.apply_symm_apply]
  have hm : Measurable (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm := by
    have he := (PoissonArch.infiniteAdeleToSpace F).symm.continuous.measurable
    have he2 := (mixedEmbedding.euclidean.toMixed F).symm.continuous.measurable
    have heq : (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm =
        (PoissonArch.infiniteAdeleToSpace F).symm ∘ (mixedEmbedding.euclidean.toMixed F).symm := by
      funext x
      have hh := congrFun hcoord ((mixedEmbedding.euclidean.toMixed F).symm x)
      simpa only [ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] using hh
    rw [heq]
    exact he.comp he2
  rw [show QuotientProbability.finiteLevelInfiniteHaar F =
    Measure.map (mixedEmbedding.euclidean.toMixed F) (PoissonArch.traceMeasure F) from
    (PoissonArch.traceMeasure_map_toMixed F).symm]
  rw [Measure.map_map hm (mixedEmbedding.euclidean.toMixed F).continuous.measurable]
  change Measure.map _ _ = Measure.map _ _
  rw [show (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm ∘
      (mixedEmbedding.euclidean.toMixed F) = (PoissonArch.infiniteAdeleToSpace F).symm from hcoord]

private theorem archInverse_measurable : Measurable (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm := by
  have heq : (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm =
      (PoissonArch.infiniteAdeleToSpace F).symm ∘ (mixedEmbedding.euclidean.toMixed F).symm := by
    funext x
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
    rw [RingEquiv.apply_symm_apply, Function.comp_apply,
      ← PoissonArch.infiniteAdeleToSpace_coordinates,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact (PoissonArch.infiniteAdeleToSpace F).symm.continuous.measurable.comp
    (mixedEmbedding.euclidean.toMixed F).symm.continuous.measurable

theorem adelicMeasure_eq_product : KPAdditiveHaar.adelicMeasure F =
    additiveProductHaar F (KPAdditiveHaar.finiteMeasure F) := by
  letI := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  letI : (QuotientProbability.finiteLevelInfiniteHaar F).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_pos.mpr (PoissonArch.haarScalar_pos F)).ne' ENNReal.ofReal_ne_top
  unfold KPAdditiveHaar.adelicMeasure
  rw [archMeasure_eq F]
  have hid : KPAdditiveHaar.finiteMeasure F = Measure.map id (KPAdditiveHaar.finiteMeasure F) :=
    Measure.map_id.symm
  conv_lhs => arg 2; arg 2; rw [hid]
  rw [Measure.map_prod_map]
  · have hm := (archInverse_measurable F).prodMap (measurable_id : Measurable
      (id : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → _))
    have heq : (MeasurableSpace.prod inferInstance inferInstance :
        MeasurableSpace (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) =
        borel (AdeleRing (𝓞 F) F) := BorelSpace.measurable_eq
    have hc : @Measurable (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
        (AdeleRing (𝓞 F) F) (MeasurableSpace.prod inferInstance inferInstance) (borel _)
        (fun x => x) := by
      rw [heq]
      exact measurable_id
    exact Measure.map_map hc hm
  · exact archInverse_measurable F
  · exact measurable_id

private theorem fundamentalDomain_of_op {A : Type*} [AddCommGroup A] [MeasurableSpace A]
    (L : AddSubgroup A) (D : Set A) (μ : Measure A)
    (h : IsAddFundamentalDomain L.op D μ) : IsAddFundamentalDomain L D μ := by
  have hv (g : L) (x : A) : (L.equivOp g) +ᵥ x = g +ᵥ x := by
    change x + g.val = g.val + x
    exact add_comm _ _
  refine ⟨h.nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [h.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    refine ⟨L.equivOp.symm g, ?_⟩
    simpa only [← hv, Equiv.apply_symm_apply] using hg
  · intro a b hab
    have hh := h.aedisjoint (show L.equivOp a ≠ L.equivOp b from
      fun he => hab (L.equivOp.injective he))
    simpa only [Function.onFun, ← Set.image_vadd, hv] using hh

theorem actual_quotientHaar_compatible : KPChamberAdditivePeriodization.CompatibleHaar F
    (KPAdditiveHaar.adelicMeasure F) (KPWildKernelUpperBound.quotientHaar F) := by
  letI := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  obtain ⟨D, hD, hfd⟩ := additiveProductHaar_exists_fundamentalDomain F
    (KPAdditiveHaar.finiteMeasure F)
  have hnorm : KPAdditiveHaar.finiteMeasure F (integralFiniteAdeles F : Set _) =
      ENNReal.ofReal (1 / Real.sqrt |(NumberField.discr F : ℝ)|) :=
    (KPAdditiveHaar.finiteMeasure_integral_mass F).trans (KPAdditiveHaar.finiteMass_eq_discriminant F).1
  obtain ⟨hhaar, hprob, hmass⟩ := additiveQuotientMeasureFromDomain_haar_probability F
    (KPAdditiveHaar.finiteMeasure F) hnorm D hD hfd
  let dq := additiveQuotientMeasureFromDomain F (KPAdditiveHaar.finiteMeasure F) D
  letI : dq.IsAddHaarMeasure := hhaar
  letI : IsProbabilityMeasure dq := hprob
  have heq : dq = KPWildKernelUpperBound.quotientHaar F :=
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hup : additiveProductHaar F (KPAdditiveHaar.finiteMeasure F) =
      KPAdditiveHaar.adelicMeasure F := (adelicMeasure_eq_product F).symm
  refine ⟨D, hD, hup ▸ fundamentalDomain_of_op _ _ _ hfd, ?_, ?_⟩
  · have h := hmass
    unfold additiveQuotientMeasureFromDomain at h
    rw [Measure.map_apply (f := QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F))
      QuotientAddGroup.continuous_mk.measurable MeasurableSet.univ] at h
    simpa only [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hup] using h
  · apply heq.symm.trans
    change dq = _
    unfold dq additiveQuotientMeasureFromDomain
    rw [hup]

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.StandardIntegral.AbsoluteIntegrability
section







noncomputable section
open scoped Classical NumberField ENNReal DedekindZetaZeroFree.KPAdditiveFundamentalDomain
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

theorem actual_standard_integrable
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    KPGlobalEisensteinData.IntertwinerIntegrable (KPAdditiveHaar.adelicMeasure F)
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ))
      (KPGlobalTorusFunctionData.N F ζ hζ)
      (KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)) g := by
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let D := KPAdditiveFundamentalDomain.domain F
  let K : Set (Adeles F) := closure (KPAdditiveFundamentalDomain.archParallelepiped F) ×ˢ
    (KPAdelicTopology.integralAdeles F : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
  have hK : IsCompact K := KPAdditiveFundamentalDomain.compact_closed_cover F
  have hDK : D ⊆ K := by
    intro x hx
    exact ⟨subset_closure hx.1, hx.2⟩
  let A := (fun x : Adeles F => KPGlobalTorusFunctionData.N F ζ hζ x * g) '' K
  have hN := KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ
  have hA : IsCompact A := hK.image (hN.mul continuous_const)
  obtain ⟨b, hb, hbound⟩ := KPContActualChamberNormalSeries.normal_majorant F ζ hζ U ι f
    hι hf 0 [] {s} isCompact_singleton (by rintro z rfl; exact hs) A hA
  let h : Adeles F → ℂ := fun x => KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
    (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
  have hh : Measurable h := standard_measurable F ζ hζ U ι s (f s) g
  have hsum_bound : ∀ x ∈ D,
      (∑' t : F, ENNReal.ofReal ‖h (algebraMap F (Adeles F) t + x)‖) ≤
        ENNReal.ofReal (∑' q, (b q : ℝ)) := by
    intro x hx
    let e : F → KPChamberBruhatTwoCells.RationalQuotient F :=
      fun t => KPChamberBruhatTwoCells.cellIndex F (some t)
    have he : Function.Injective e :=
      (KPChamberBruhatTwoCells.cellIndex_bijective F).1.comp (Option.some_injective F)
    have ht : ∀ t, ‖h (algebraMap F (Adeles F) t + x)‖ ≤ (b (e t) : ℝ) := by
      intro t
      have hq := hbound (e t) s rfl (KPGlobalTorusFunctionData.N F ζ hζ x * g)
        ⟨x, hDK hx, rfl⟩
      simpa only [KPContActualChamberNormalSeries.mixedJet,
        KPContActualChamberNormalSeries.rightWord, List.foldr_nil, iteratedDerivWithin_zero,
        KPContActualChamberNormalSeries.term, e, open_cell_term, h] using hq
    calc
      _ ≤ ∑' t : F, ENNReal.ofReal (b (e t) : ℝ) := ENNReal.tsum_le_tsum (fun t => ENNReal.ofReal_le_ofReal (ht t))
      _ ≤ ∑' q, ENNReal.ofReal (b q : ℝ) := ENNReal.tsum_comp_le_tsum_of_injective he (fun q => ENNReal.ofReal (b q : ℝ))
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun q => (b q).coe_nonneg) hb).symm
  letI : MeasurableConstVAdd F (Adeles F) := ⟨fun t =>
    (measurable_const.add measurable_id : Measurable
      (fun x : Adeles F => algebraMap F (Adeles F) t + x))⟩
  letI : VAddInvariantMeasure F (Adeles F) (KPAdditiveHaar.adelicMeasure F) := ⟨fun t s hs => by
    have hp := measurePreserving_add_left (KPAdditiveHaar.adelicMeasure F)
      (algebraMap F (Adeles F) t)
    exact hp.measure_preimage hs.nullMeasurableSet⟩
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hfd := KPAdditiveFundamentalDomain.isAddFundamentalDomain F
    (KPAdditiveHaar.adelicMeasure F)
  have hfinite : (∫⁻ x : Adeles F, ENNReal.ofReal ‖h x‖ ∂KPAdditiveHaar.adelicMeasure F) < ⊤ := by
    rw [hfd.lintegral_eq_tsum'']
    rw [← lintegral_tsum]
    · have hle : (∫⁻ x in D, ∑' t : F, ENNReal.ofReal ‖h (algebraMap F (Adeles F) t + x)‖
          ∂KPAdditiveHaar.adelicMeasure F) ≤
          ∫⁻ x in D, ENNReal.ofReal (∑' q, (b q : ℝ)) ∂KPAdditiveHaar.adelicMeasure F := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (KPAdditiveFundamentalDomain.domain_measurableSet F)] with x hx
        exact hsum_bound x hx
      apply lt_of_le_of_lt hle
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
        (KPAdditiveFundamentalDomain.domain_mass F (KPAdditiveHaar.adelicMeasure F)).2
    · intro t
      exact (hh.comp (measurable_const.add measurable_id)).norm.ennreal_ofReal.aemeasurable
  exact ⟨hh.aestronglyMeasurable, by simpa only [HasFiniteIntegral, ofReal_norm_eq_enorm] using hfinite⟩

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.ChamberWeightUnfolding
section








noncomputable section
open scoped Classical NumberField ENNReal DedekindZetaZeroFree.KPAdditiveFundamentalDomain
open MeasureTheory NumberField
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace DedekindZetaZeroFree.KPLiteralChamberWeight
open KPLiteralRaw KPLiteralChamber
open KPGlobalResidualKernel.RawStageL2.Outgoing
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem standard_measurable (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (g : G F ζ hζ) :
    Measurable (fun x : KPAdeles F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)) := by
  exact ((f.property.1 s).1.1.comp
    ((continuous_const.mul (KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F ζ hζ)).mul continuous_const)).measurable

private theorem open_cell_term (K : Subgroup (G F ζ hζ))
    (f : Flat F ζ hζ K) (s : ℂ) (t : F) (x : KPAdeles F) (g : G F ζ hζ) :
    f.val s (rationalLift F ζ hζ
      (Quotient.out (KPChamberBruhatTwoCells.cellIndex F (some t))) *
        (KPGlobalTorusFunctionData.N F ζ hζ x * g)) =
    f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
      KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F (KPAdeles F) t + x) * g) := by
  change f.val s (rationalLift F ζ hζ
    (Quotient.out (KPChamberBruhatTwoCells.rationalCoset F
      (KPChamberBruhatTwoCells.rationalWeyl F * KPChamberBruhatTwoCells.rationalUnipotent F t))) * _) = _
  rw [KPLiteralExceptionalResidue.val_rationalCoset_out_eq, KPLiteralExceptionalResidue.rationalLift_eq_constructed]
  have h := KPChamberBruhatTwoCells.open_cell_translate F (ActualBruhat.rational F ζ hζ)
    (KPGlobalTorusFunctionData.Nhom F ζ hζ) (ActualBruhat.compatible_unipotent F ζ hζ)
    (f.val s) t x g
  have hw := ActualBruhat.section_signed_weyl F ζ hζ s
    (literalSource F ζ hζ K f s)
    (KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F (KPAdeles F) t + x) * g)
  change f.val s (ActualBruhat.rational F ζ hζ
    (KPChamberBruhatTwoCells.rationalWeyl F * KPChamberBruhatTwoCells.rationalUnipotent F t) *
    (KPGlobalTorusFunctionData.N F ζ hζ x * g)) = _
  dsimp only [KPGlobalTorusFunctionData.Nhom, MonoidHom.coe_mk, OneHom.coe_mk] at h
  simp only [toAdd_ofAdd] at h
  rw [← mul_assoc, h]
  simpa only [literalSource, KPRationalAdelicSplitting.pglW, mul_assoc] using hw

theorem standard_integrable (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    Integrable (fun x : KPAdeles F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g))
      (KPAdditiveHaar.adelicMeasure F) := by
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let D := KPAdditiveFundamentalDomain.domain F
  let C : Set (KPAdeles F) := closure (KPAdditiveFundamentalDomain.archParallelepiped F) ×ˢ
    (KPAdelicTopology.integralAdeles F : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
  have hC : IsCompact C := KPAdditiveFundamentalDomain.compact_closed_cover F
  have hDC : D ⊆ C := fun x hx => ⟨subset_closure hx.1, hx.2⟩
  let A := (fun x : KPAdeles F => KPGlobalTorusFunctionData.N F ζ hζ x * g) '' C
  have hA : IsCompact A := hC.image
    ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ).mul
      continuous_const)
  obtain ⟨b, hb, hbound⟩ := chamber_scalar_compact_majorants F ζ hζ K hK f {s}
    isCompact_singleton (by rintro z rfl; exact hs) A hA
  let h : KPAdeles F → ℂ := fun x => f.val s
    (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
  have hh : Measurable h := standard_measurable F ζ hζ K f s g
  have hsum_bound : ∀ x ∈ D,
      (∑' t : F, ENNReal.ofReal ‖h (algebraMap F (KPAdeles F) t + x)‖) ≤
        ENNReal.ofReal (∑' q, |b q|) := by
    intro x hx
    let e : F → KPChamberBruhatTwoCells.RationalQuotient F :=
      fun t => KPChamberBruhatTwoCells.cellIndex F (some t)
    have he : Function.Injective e :=
      (KPChamberBruhatTwoCells.cellIndex_bijective F).1.comp (Option.some_injective F)
    have ht : ∀ t, ‖h (algebraMap F (KPAdeles F) t + x)‖ ≤ |b (e t)| := by
      intro t
      have hq := hbound (e t) s rfl (KPGlobalTorusFunctionData.N F ζ hζ x * g)
        ⟨x, hDC hx, rfl⟩
      rw [open_cell_term] at hq
      exact hq.trans (le_abs_self _)
    calc
      _ ≤ ∑' t : F, ENNReal.ofReal |b (e t)| :=
        ENNReal.tsum_le_tsum (fun t => ENNReal.ofReal_le_ofReal (ht t))
      _ ≤ ∑' q, ENNReal.ofReal |b q| := ENNReal.tsum_comp_le_tsum_of_injective he (fun q => ENNReal.ofReal |b q|)
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun q => abs_nonneg _) hb.abs).symm
  letI : MeasurableConstVAdd F (KPAdeles F) := ⟨fun t =>
    (measurable_const.add measurable_id : Measurable
      (fun x : KPAdeles F => algebraMap F (KPAdeles F) t + x))⟩
  letI : VAddInvariantMeasure F (KPAdeles F) (KPAdditiveHaar.adelicMeasure F) := ⟨fun t a ha => by
    have hp := measurePreserving_add_left (KPAdditiveHaar.adelicMeasure F)
      (algebraMap F (KPAdeles F) t)
    exact hp.measure_preimage ha.nullMeasurableSet⟩
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hfd := KPAdditiveFundamentalDomain.isAddFundamentalDomain F (KPAdditiveHaar.adelicMeasure F)
  have hfinite : (∫⁻ x : KPAdeles F, ENNReal.ofReal ‖h x‖ ∂KPAdditiveHaar.adelicMeasure F) < ⊤ := by
    rw [hfd.lintegral_eq_tsum'']
    rw [← lintegral_tsum]
    · have hle : (∫⁻ x in D, ∑' t : F, ENNReal.ofReal ‖h (algebraMap F (KPAdeles F) t + x)‖
          ∂KPAdditiveHaar.adelicMeasure F) ≤
          ∫⁻ x in D, ENNReal.ofReal (∑' q, |b q|) ∂KPAdditiveHaar.adelicMeasure F := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (KPAdditiveFundamentalDomain.domain_measurableSet F)] with x hx
        exact hsum_bound x hx
      apply lt_of_le_of_lt hle
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
        (KPAdditiveFundamentalDomain.domain_mass F (KPAdditiveHaar.adelicMeasure F)).2
    · intro t
      exact (hh.comp (measurable_const.add measurable_id)).norm.ennreal_ofReal.aemeasurable
  exact ⟨hh.aestronglyMeasurable,
    by simpa only [HasFiniteIntegral, ofReal_norm] using hfinite⟩

private theorem literal_two_cells_probability (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    (∫ q : KPAdditiveQuotient F,
      eisenstein F ζ hζ K f s
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
      ∂KPWildKernelUpperBound.quotientHaar F) =
    f.val s g + ∫ x : KPAdeles F, f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
      ∂KPAdditiveHaar.adelicMeasure F := by
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  have hsum : ∀ q : KPAdditiveQuotient F,
      KPGlobalEisensteinData.EisensteinSummable
        (fun c : KPChamberBruhatTwoCells.RationalQuotient F => ActualBruhat.rational F ζ hζ (Quotient.out c))
        (f.val s) (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) := by
    intro q
    obtain ⟨b, hb, hbound⟩ := chamber_scalar_compact_majorants F ζ hζ K hK f {s}
      isCompact_singleton (by rintro z rfl; exact hs)
      {KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g} isCompact_singleton
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
    intro c
    simpa only [KPLiteralExceptionalResidue.rationalLift_eq_constructed] using hbound c s rfl _ rfl
  have h := ActualBruhat.integral_two_cells F ζ hζ s (literalSource F ζ hζ K f s)
    (KPAdditiveHaar.adelicMeasure F) (KPWildKernelUpperBound.quotientHaar F)
    (KPContinuation.ChamberOutgoingSource.actual_quotientHaar_compatible F) g hsum
    (standard_measurable F ζ hζ K f s g) (standard_integrable F ζ hζ K hK f s hs g)
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with q
    unfold eisenstein KPGlobalEisensteinData.eisenstein
    apply tsum_congr
    intro c
    rw [KPLiteralExceptionalResidue.rationalLift_eq_constructed]
    rfl
  · rfl

theorem literal_two_cells (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (μ : Measure (KPAdditiveQuotient F))
    (hμ : μ.IsAddHaarMeasure) (f : Flat F ζ hζ K)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    (∫ q : KPAdditiveQuotient F,
      eisenstein F ζ hζ K f s
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ) =
    (μ.real Set.univ : ℂ) * (f.val s g + ∫ x : KPAdeles F, f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
      ∂KPAdditiveHaar.adelicMeasure F) := by
  letI := hμ
  letI : CompactSpace (KPAdditiveQuotient F) :=
    (additiveAdeleQuotient_compactHausdorff F).1
  let dq := KPWildKernelUpperBound.quotientHaar F
  have hscale := Measure.isAddInvariant_eq_smul_of_compactSpace μ dq
  have hm : μ.real Set.univ = (μ.addHaarScalarFactor dq : ℝ) := by
    conv_lhs => rw [hscale]
    simp [Measure.real, dq]
  rw [hm]
  conv_lhs => rw [hscale]
  rw [integral_smul_nnreal_measure]
  rw [literal_two_cells_probability F ζ hζ K hK f s hs g]
  rfl

end DedekindZetaZeroFree.KPLiteralChamberWeight

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Bruhat.TwoCellUnfolding
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

theorem actual_upper_constantTerm_eq
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (∫ q : KPCompactFourier.AdditiveQuotient F,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
      ∂KPWildKernelUpperBound.quotientHaar F) =
    KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s) g +
      ∫ x : KPGlobalTorusFunctionData.Adeles F,
        KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
          (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
            (KPCubicCoverConstruction.adelicW F ζ hζ) *
            KPGlobalTorusFunctionData.N F ζ hζ x * g)
        ∂KPAdditiveHaar.adelicMeasure F := by
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let v := KPContFlatSourceRecipe.flatR F ζ hζ s
    (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι (f s))
  have hsum : ∀ q : KPCompactFourier.AdditiveQuotient F,
      KPGlobalEisensteinData.EisensteinSummable
        (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
          KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.rational F ζ hζ
            (Quotient.out c)) v.val
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) := by
    intro q
    have hh := KPContActualChamberNormalSeries.mixed_summable F ζ hζ U ι f hι hf
      0 [] s hs (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
    change Summable (fun c => ‖KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
      (KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.rational F ζ hζ
        (Quotient.out c) * (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g))‖)
    simpa only [KPGlobalEisensteinData.EisensteinSummable,
      KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord,
      List.foldr_nil, iteratedDerivWithin_zero, KPContActualChamberNormalSeries.term,
      chamber_lift_eq_rational] using hh
  have h := KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.integral_two_cells
    F ζ hζ s v (KPAdditiveHaar.adelicMeasure F) (KPWildKernelUpperBound.quotientHaar F)
    (actual_quotientHaar_compatible F) g hsum
    (standard_measurable F ζ hζ U ι s (f s) g)
    (actual_standard_integrable F ζ hζ U ι f hι hf s hs g)
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with q
  unfold KPContActualChamberNormalSeries.E KPGlobalEisensteinData.eisenstein
  apply tsum_congr
  intro c
  unfold KPContActualChamberNormalSeries.term
  rw [chamber_lift_eq_rational]
  rfl
  rfl

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspForms.RadialComparison
section









noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCuspRadialFormComparison

open KPContSectorSmoothFramesSupport KPContActualSectorSmoothTestModules
open KPContActualSectorTestEmbeddings

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def d : ℝ := (Module.finrank ℚ F : ℝ) / 2

abbrev Cusp := KPMsFixedHaarDisintegration.CuspIndex (H.atlas U)

abbrev Stabilizer (c : Cusp F ζ hζ U R P H) :=
  KPCuspArithmetic.conjugatedStabilizer F
    (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
    (((H.atlas U).cuspAtlas c.1).cusp c.2)
    (((H.atlas U).cuspAtlas c.1).representative c.2)

abbrev Y_c (c : Cusp F ζ hζ U R P H) :=
  KPCuspCharts.CrossQuotient F (Stabilizer F ζ hζ U R P H c)

def nu_c (c : Cusp F ζ hζ U R P H) : Measure (Y_c F ζ hζ U R P H c) :=
  (H.disintegration U).componentWeight c.1 •
    (((H.atlas U).cuspAtlas c.1).geometry c.2).sectionMeasure

def endSet (c : Cusp F ζ hζ U R P H) (T : ℝ) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative c.1) ''
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
      (((H.atlas U).cuspAtlas c.1).representative c.2) T

def endChart (c : Cusp F ζ hζ U R P H) (T : ℝ) :
    Y_c F ζ hζ U R P H c × Set.Ioi T → KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  fun z => KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative c.1)
    (KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
      (((H.atlas U).cuspAtlas c.1).cusp c.2)
      (((H.atlas U).cuspAtlas c.1).representative c.2) T
      ((((H.atlas U).cuspAtlas c.1).geometry c.2).highPresentation T z))

abbrev ActualLine (c : Cusp F ζ hζ U R P H) :=
  KPCuspGenuineMonodromy.OrbifoldLine F ζ hζ U ((H.atlas U).representative c.1)
    ((H.atlas U).line c.1).rho

def transverseLineRelation (c : Cusp F ζ hζ U R P H) :
    Setoid (KPCuspCharts.Cross F × Coefficient F ζ hζ U) :=
  Setoid.comap (fun z => (cuspPoint F ζ hζ U R P H c.1 c.2
      (z.1, ((H.atlas U).cuspAtlas c.1).threshold + 1), z.2))
    (KPCuspGenuineMonodromy.flatLineRelation F ζ hζ U
      ((H.atlas U).representative c.1) ((H.atlas U).line c.1).rho)

abbrev L_c (c : Cusp F ζ hζ U R P H) := Quotient (transverseLineRelation F ζ hζ U R P H c)

def endLineRelation (c : Cusp F ζ hζ U R P H) (T : ℝ) :
    Setoid ((KPCuspCharts.Cross F × Set.Ioi T) × Coefficient F ζ hζ U) :=
  Setoid.comap (fun z => (cuspPoint F ζ hζ U R P H c.1 c.2 (z.1.1, z.1.2.val), z.2))
    (KPCuspGenuineMonodromy.flatLineRelation F ζ hζ U
      ((H.atlas U).representative c.1) ((H.atlas U).line c.1).rho)

abbrev EndLine (c : Cusp F ζ hζ U R P H) (T : ℝ) :=
  Quotient (endLineRelation F ζ hζ U R P H c T)

def endLineToActual (c : Cusp F ζ hζ U R P H) (T : ℝ) :
    EndLine F ζ hζ U R P H c T → ActualLine F ζ hζ U R P H c :=
  Quotient.map (fun z => (cuspPoint F ζ hζ U R P H c.1 c.2 (z.1.1, z.1.2.val), z.2))
    (fun _ _ h => h)

 theorem smul_toArch_crossAction (c : Cusp F ζ hζ U R P H)
    (g : Stabilizer F ζ hζ U R P H c) (p : KPCuspCharts.Cross F) (t : ℝ) :
    (g : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F (p, t) =
      KPCuspCharts.toArch F
        ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction g p, t) := by
  obtain ⟨A, hA, hA10⟩ := (((H.atlas U).cuspAtlas c.1).parabolic c.2).upper g g.2
  have hsm : (g : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F (p, t) =
      KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F)
        (KPCuspCharts.toArch F (p, t)) := rfl
  rw [hsm, (((H.atlas U).cuspAtlas c.1).geometry c.2).actual_action g A hA hA10 (p, t),
    (((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction_formula g A hA hA10]
  rfl

 theorem lineBase_wellDefined (c : Cusp F ζ hζ U R P H)
    (z z' : KPCuspCharts.Cross F × Coefficient F ζ hζ U)
    (h : transverseLineRelation F ζ hζ U R P H c z z') :
    Quotient.mk (KPCuspCharts.crossRelation F (Stabilizer F ζ hζ U R P H c)) z.1 =
      Quotient.mk (KPCuspCharts.crossRelation F (Stabilizer F ζ hζ U R P H c)) z'.1 := by
  obtain ⟨γ, hγ, -⟩ := h
  have hd : 0 < KPCuspLogShape.dimension F :=
    (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension
  let p : {q : KPCuspCharts.Coordinates F //
      ((H.atlas U).cuspAtlas c.1).threshold < q.2} :=
    ⟨(z.1, ((H.atlas U).cuspAtlas c.1).threshold + 1), by linarith⟩
  let p' : {q : KPCuspCharts.Coordinates F //
      ((H.atlas U).cuspAtlas c.1).threshold < q.2} :=
    ⟨(z'.1, ((H.atlas U).cuspAtlas c.1).threshold + 1), by linarith⟩
  have hγ' : (γ : KPCuspArithmetic.PGL2 F) •
        (((H.atlas U).cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F p.val) =
      ((H.atlas U).cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F p'.val := by
    have hh := hγ
    simp only [cuspPoint] at hh
    simpa using hh.symm
  have heq : KPFiniteCuspAtlas.endMap F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
        (((H.atlas U).cuspAtlas c.1).cusp c.2)
        (((H.atlas U).cuspAtlas c.1).representative c.2)
        ((H.atlas U).cuspAtlas c.1).threshold (Quotient.mk _ p') =
      KPFiniteCuspAtlas.endMap F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
        (((H.atlas U).cuspAtlas c.1).cusp c.2)
        (((H.atlas U).cuspAtlas c.1).representative c.2)
        ((H.atlas U).cuspAtlas c.1).threshold (Quotient.mk _ p) := by
    simp only [KPFiniteCuspAtlas.endMap, KPCuspSiegel.projection, Quotient.lift_mk]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨γ, hγ'⟩))
  have hinj := (KPMsFixedHaar.RadialIntegrationSteps.endMap_embedding
    (A := H.atlas U) c ((H.atlas U).cuspAtlas c.1).threshold
    (le_of_eq ((H.atlas U).common_threshold c.1).symm)).injective heq
  have hrel : KPCuspCharts.highRelation F (Stabilizer F ζ hζ U R P H c)
      ((H.atlas U).cuspAtlas c.1).threshold p' p := Quotient.exact hinj
  have hmem : KPCuspCharts.toArch F p'.val ∈
      MulAction.orbit (Stabilizer F ζ hζ U R P H c) (KPCuspCharts.toArch F p.val) :=
    MulAction.orbitRel_apply.mp hrel
  obtain ⟨s, hs'⟩ := MulAction.mem_orbit_iff.mp hmem
  have hs2 : (s : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F
        (z.1, ((H.atlas U).cuspAtlas c.1).threshold + 1) =
      KPCuspCharts.toArch F (z'.1, ((H.atlas U).cuspAtlas c.1).threshold + 1) := by
    simpa only [Subgroup.smul_def, show p.val = (z.1, ((H.atlas U).cuspAtlas c.1).threshold + 1) from rfl,
      show p'.val = (z'.1, ((H.atlas U).cuspAtlas c.1).threshold + 1) from rfl] using hs'
  have hs1 : KPCuspCharts.toArch F (z'.1, 0) =
      (s : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F (z.1, 0) := by
    have hcross : z'.1 = (((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction s z.1 := by
      have h1 : KPCuspCharts.toArch F (z'.1, ((H.atlas U).cuspAtlas c.1).threshold + 1) =
          KPCuspCharts.toArch F
            ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction s z.1,
              ((H.atlas U).cuspAtlas c.1).threshold + 1) := by
        rw [← smul_toArch_crossAction F ζ hζ U R P H c s z.1
          (((H.atlas U).cuspAtlas c.1).threshold + 1)]
        simpa only [Subgroup.smul_def] using hs2.symm
      exact (Prod.ext_iff.mp ((KPCuspCharts.toArchHomeomorph F hd).injective h1)).1
    rw [hcross, smul_toArch_crossAction F ζ hζ U R P H c s z.1 0]
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨s⁻¹, by
      show (s⁻¹ : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F (z'.1, 0) =
        KPCuspCharts.toArch F (z.1, 0)
      rw [hs1, ← mul_smul, inv_mul_cancel, one_smul]⟩))

def lineBase (c : Cusp F ζ hζ U R P H) : L_c F ζ hζ U R P H c → Y_c F ζ hζ U R P H c :=
  Quotient.lift (fun z => Quotient.mk _ z.1) (lineBase_wellDefined F ζ hζ U R P H c)

def lineNormSq (c : Cusp F ζ hζ U R P H) (l : L_c F ζ hζ U R P H c) : ℝ :=
  ‖(Quotient.out l).2‖ ^ 2

def coefficient (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (t : ℝ) : Coefficient F ζ hζ U :=
  cuspCoefficient F ζ hζ U R P H (scalarSections f) c.1 c.2 (p, t)

def radialDerivative (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (t : ℝ) : ℂ :=
  deriv (fun s => (coefficient F ζ hζ U R P H f c p s : ℂ)) t

theorem radialDerivative_mem (f : S_U F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (p : KPCuspCharts.Cross F) (t : ℝ) :
    radialDerivative F ζ hζ U R P H f c p t ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
  rcases ((H.atlas U).line c.1).rank with h | h
  · rw [h, Submodule.mem_bot]
    unfold radialDerivative
    have hf : (fun s => (coefficient F ζ hζ U R P H f c p s : ℂ)) = fun _ => (0 : ℂ) := by
      funext s
      have hs : (coefficient F ζ hζ U R P H f c p s : ℂ) = 0 := by
        have hmem : (coefficient F ζ hζ U R P H f c p s : ℂ) ∈
            KPCuspGenuineMonodromy.scalarFiber F ζ hζ U :=
          (coefficient F ζ hζ U R P H f c p s).2
        rw [h] at hmem
        simpa using hmem
      simp [hs]
    rw [hf, deriv_const]
  · rw [h]; exact Submodule.mem_top

 theorem cuspPoint_transition (c : Cusp F ζ hζ U R P H)
    (σ : Stabilizer F ζ hζ U R P H c) (p : KPCuspCharts.Cross F) (t : ℝ) :
    cuspPoint F ζ hζ U R P H c.1 c.2
        ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction σ p, t) =
      (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
        (((H.atlas U).cuspAtlas c.1).cusp c.2)
        (((H.atlas U).cuspAtlas c.1).representative c.2) σ) •
      cuspPoint F ζ hζ U R P H c.1 c.2 (p, t) := by
  simp only [cuspPoint, Subgroup.smul_def]
  rw [KPCuspGenuineMonodromy.cuspInclusion_formula,
    ← smul_toArch_crossAction F ζ hζ U R P H c σ p t]
  simp only [mul_smul, inv_smul_smul]

def v_c (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) (t : ℝ) :
    Y_c F ζ hζ U R P H c → L_c F ζ hζ U R P H c :=
  Quotient.lift (fun p => Quotient.mk _ (p, coefficient F ζ hζ U R P H f c p t)) (by
    intro p p' h
    obtain ⟨σ, hσ⟩ := h
    have hd : 0 < KPCuspLogShape.dimension F :=
      (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension
    have hσ' : KPCuspCharts.toArch F (p', 0) =
        ((σ⁻¹ : Stabilizer F ζ hζ U R P H c) : KPCuspArithmetic.PGL2 F) •
          KPCuspCharts.toArch F (p, 0) := by
      have hcong := congrArg
        (fun y => ((σ⁻¹ : Stabilizer F ζ hζ U R P H c) : KPCuspArithmetic.PGL2 F) • y) hσ
      simpa [Subgroup.smul_def] using hcong
    have h1 : KPCuspCharts.toArch F (p', 0) = KPCuspCharts.toArch F
        ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction σ⁻¹ p, 0) := by
      rw [hσ', smul_toArch_crossAction F ζ hζ U R P H c σ⁻¹ p 0]
    have hcp : p' = (((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction σ⁻¹ p :=
      (Prod.ext_iff.mp ((KPCuspCharts.toArchHomeomorph F hd).injective h1)).1
    refine Quotient.sound ⟨KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
      (((H.atlas U).cuspAtlas c.1).cusp c.2)
      (((H.atlas U).cuspAtlas c.1).representative c.2) σ⁻¹, ?_, ?_⟩
    · dsimp only
      rw [hcp, cuspPoint_transition]
      simp only [Subgroup.smul_def]
    · have ht := (cuspCoefficient_transition F ζ hζ U R P H (scalarSections f)
        c.1 c.2 σ⁻¹ p t).1
      dsimp only
      show (coefficient F ζ hζ U R P H f c p' t : ℂ) =
        (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line c.1).rho _) : ℂ) *
          (coefficient F ζ hζ U R P H f c p t : ℂ)
      rw [hcp]
      simp only [coefficient]
      rw [ht]
      rfl)

def nabla_t (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) (t : ℝ) :
    Y_c F ζ hζ U R P H c → L_c F ζ hζ U R P H c :=
  Quotient.lift (fun p => Quotient.mk _ (p,
    (⟨radialDerivative F ζ hζ U R P H f c p t,
      radialDerivative_mem F ζ hζ U R P H f c p t⟩ : Coefficient F ζ hζ U))) (by
    intro p p' h
    obtain ⟨σ, hσ⟩ := h
    have hd : 0 < KPCuspLogShape.dimension F :=
      (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension
    have hσ' : KPCuspCharts.toArch F (p', 0) =
        ((σ⁻¹ : Stabilizer F ζ hζ U R P H c) : KPCuspArithmetic.PGL2 F) •
          KPCuspCharts.toArch F (p, 0) := by
      have hcong := congrArg
        (fun y => ((σ⁻¹ : Stabilizer F ζ hζ U R P H c) : KPCuspArithmetic.PGL2 F) • y) hσ
      simpa [Subgroup.smul_def] using hcong
    have h1 : KPCuspCharts.toArch F (p', 0) = KPCuspCharts.toArch F
        ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction σ⁻¹ p, 0) := by
      rw [hσ', smul_toArch_crossAction F ζ hζ U R P H c σ⁻¹ p 0]
    have hcp : p' = (((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction σ⁻¹ p :=
      (Prod.ext_iff.mp ((KPCuspCharts.toArchHomeomorph F hd).injective h1)).1
    refine Quotient.sound ⟨KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
      (((H.atlas U).cuspAtlas c.1).cusp c.2)
      (((H.atlas U).cuspAtlas c.1).representative c.2) σ⁻¹, ?_, ?_⟩
    · dsimp only
      rw [hcp, cuspPoint_transition]
      simp only [Subgroup.smul_def]
    · dsimp only
      have hfun : (fun s => (coefficient F ζ hζ U R P H f c p' s : ℂ)) =
          fun s => (KPCuspGenuineMonodromy.chi F ζ hζ
              (((H.atlas U).line c.1).rho (KPCuspGenuineMonodromy.cuspInclusion F
                (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
                (((H.atlas U).cuspAtlas c.1).cusp c.2)
                (((H.atlas U).cuspAtlas c.1).representative c.2) σ⁻¹)) : ℂ) *
            (coefficient F ζ hζ U R P H f c p s : ℂ) := by
        funext s
        have ht := (cuspCoefficient_transition F ζ hζ U R P H (scalarSections f)
          c.1 c.2 σ⁻¹ p s).1
        rw [hcp]
        simp only [coefficient]
        rw [ht]
        rfl
      simp only [radialDerivative]
      rw [hfun, deriv_const_mul_field])

def scalarDensity (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (y : Y_c F ζ hζ U R P H c) (t : ℝ) : ℝ :=
  Real.exp (-2 * d F * t) * lineNormSq F ζ hζ U R P H c (v_c F ζ hζ U R P H f c t y)

def gradientDensity (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (y : Y_c F ζ hζ U R P H c) (t : ℝ) : ℝ :=
  Real.exp (-2 * d F * t) * lineNormSq F ζ hζ U R P H c (nabla_t F ζ hζ U R P H f c t y)

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "A" => KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization

abbrev Q_U := ClosedGradientSpace A

abbrev j_U : Q_U F ζ hζ U R P H μG hμG hR realization →L[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U := closedGradientEmbedding A

abbrev closedGradient : Q_U F ζ hζ U R P H μG hμG hR realization →L[ℂ]
    KPContActualSectorCotangentL2.V F ζ hζ U R P H := closedGradientCoordinate A

def q_U (v : Q_U F ζ hζ U R P H μG hμG hR realization) : ℝ :=
  ‖closedGradient F ζ hζ U R P H μG hμG hR realization v‖ ^ 2

def coreLift (f : S_U F ζ hζ U R P H) : Q_U F ζ hζ U R P H μG hμG hR realization :=
  ⟨WithLp.toLp 2 (iota f,
    (A).closure (KPContActualSectorFriedrichsSynthesis.formTest
      F ζ hζ U R P H μG hμG hR realization f)), by
    exact (A).closure.mem_graph
      (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f)⟩

private theorem chi_norm_one (ε : rootsOfUnity 3 F) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨3, by decide, ?_⟩
  have hp : ε ^ 3 = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp ε.property
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun x => (KPCuspGenuineMonodromy.chi F ζ hζ x : ℂ)) hp

private theorem transverse_norm_eq (c : Cusp F ζ hζ U R P H)
    (z z' : KPCuspCharts.Cross F × Coefficient F ζ hζ U)
    (h : transverseLineRelation F ζ hζ U R P H c z z') : ‖z'.2‖ = ‖z.2‖ := by
  obtain ⟨γ, -, h2⟩ := h
  have h2' : ((z'.2 : Coefficient F ζ hζ U) : ℂ) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line c.1).rho γ) : ℂ) *
        ((z.2 : Coefficient F ζ hζ U) : ℂ) := h2
  rw [show ‖z'.2‖ = ‖(z'.2 : ℂ)‖ from rfl, h2', norm_mul,
    chi_norm_one F ζ hζ (((H.atlas U).line c.1).rho γ), one_mul]
  rfl

private theorem hermitian_norm_proof (c : Cusp F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (a : Coefficient F ζ hζ U) :
    lineNormSq F ζ hζ U R P H c (Quotient.mk _ (p,a)) = ‖a‖ ^ 2 := by
  unfold lineNormSq
  congr 1
  exact (transverse_norm_eq F ζ hζ U R P H c _ _
    (Quotient.mk_out (s := transverseLineRelation F ζ hζ U R P H c) (p, a))).symm

private theorem positive_dimension_proof : 0 < d F := by
  unfold d
  have : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  linarith

private theorem dimension_eq_proof (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    d F = (KPCuspLogShape.dimension F : ℝ) := by
  have h := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
  have hcast : ((Module.finrank ℚ F / 2 : ℕ) : ℝ) = (Module.finrank ℚ F : ℝ) / 2 := by
    have hrank : Module.finrank ℚ F = 2 * NumberField.InfinitePlace.nrComplexPlaces F := by
      have hn := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
      rw [h.1, zero_add] at hn
      exact hn.symm
    rw [hrank]
    have hd : 2 * NumberField.InfinitePlace.nrComplexPlaces F / 2 =
        NumberField.InfinitePlace.nrComplexPlaces F :=
      Nat.mul_div_right _ (by norm_num : 0 < 2)
    rw [hd, Nat.cast_mul]
    ring
  unfold d KPCuspLogShape.dimension
  rw [h.2.1, hcast]

open KPContCotangentActualOverlap

 def radialVector : KPContCotangentActualOverlap.M F := ∑ i : Fin (KPContCotangentActualOverlap.d F), HyperbolicChart.coordinateVector (KPContCotangentActualOverlap.d F) i 2
 def radialPoint (p : KPCuspCharts.Cross F) (t : ℝ) : KPContCotangentActualOverlap.M F :=
  labeledAInv (placeEquiv F ζ hζ) (KPCuspCharts.toArch F (p,t))

private theorem radialVector_apply (i : Fin (KPContCotangentActualOverlap.d F)) (k : Fin 3) :
  radialVector F (i,k) = if k=2 then 1 else 0 := by
  by_cases hk : k=2
  · subst k
    simp [radialVector, HyperbolicChart.coordinateVector]
  · simp [radialVector, HyperbolicChart.coordinateVector, hk]
private theorem radialPoint_affine (p : KPCuspCharts.Cross F) (t : ℝ) :
  radialPoint F ζ hζ p t = radialPoint F ζ hζ p 0 + t • radialVector F := by
  apply PiLp.ext
  rintro ⟨i,k⟩
  fin_cases k <;> simp [radialPoint, labeledAInv, CotangentLogCoframe.A,
    PiLp.add_apply, PiLp.smul_apply, KPCuspCharts.toArch, radialVector_apply, add_comm]
private theorem radialPoint_hasDeriv (p : KPCuspCharts.Cross F) (t : ℝ) :
  HasDerivAt (radialPoint F ζ hζ p) (radialVector F) t := by
  have h := (hasDerivAt_id t).smul_const (radialVector F)
  have h2 := h.const_add (radialPoint F ζ hζ p 0)
  simp only [one_smul] at h2
  convert h2 using 1
  funext s
  exact radialPoint_affine F ζ hζ p s
private theorem radial_deriv (g : KPContCotangentActualOverlap.M F → ℂ) (p : KPCuspCharts.Cross F) (t : ℝ)
    (hg : DifferentiableAt ℝ g (radialPoint F ζ hζ p t)) :
    deriv (fun s => g (radialPoint F ζ hζ p s)) t =
      ∑ i : Fin (KPContCotangentActualOverlap.d F),
        HyperbolicChart.differential (KPContCotangentActualOverlap.d F) g (radialPoint F ζ hζ p t) i 0 := by
  have h := hg.hasFDerivAt.comp_hasDerivAt t (radialPoint_hasDeriv F ζ hζ p t)
  change deriv (g ∘ radialPoint F ζ hζ p) t = _
  rw [h.deriv]
  simp only [radialVector, map_sum, HyperbolicChart.differential,
    Matrix.cons_val_zero, HyperbolicChart.coordinateDerivative]
private theorem radial_energy_le (g : KPContCotangentActualOverlap.M F → ℂ) (p : KPCuspCharts.Cross F) (t : ℝ)
    (hg : DifferentiableAt ℝ g (radialPoint F ζ hζ p t)) :
    ‖deriv (fun s => g (radialPoint F ζ hζ p s)) t‖^2 ≤
      (KPContCotangentActualOverlap.d F : ℝ) *
        ∑ i : Fin (KPContCotangentActualOverlap.d F), ∑ k : Fin 3,
          ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F) g (radialPoint F ζ hζ p t) i k‖^2 := by
  rw [radial_deriv F ζ hζ g p t hg]
  calc
    _ ≤ (∑ i : Fin (KPContCotangentActualOverlap.d F),
      ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F) g (radialPoint F ζ hζ p t) i 0‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (KPContCotangentActualOverlap.d F : ℝ) * ∑ i : Fin (KPContCotangentActualOverlap.d F),
      ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F) g (radialPoint F ζ hζ p t) i 0‖^2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin (KPContCotangentActualOverlap.d F) =>
          ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F) g (radialPoint F ζ hζ p t) i 0‖))
    _ ≤ _ := by
      gcongr with i
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun k : Fin 3 => ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F)
          g (radialPoint F ζ hζ p t) i k‖^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
 def cuspFlatScalar (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F) : ℂ :=
  ((scalarSections f) c.1).val
    (((H.atlas U).cuspAtlas c.1).representative c.2 • labeledA (placeEquiv F ζ hζ) x)
private theorem labeledA_labeledAInv (z : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
  funext i
  simp [labeledA, labeledAInv]
private theorem cuspFlatScalar_radial (f : S_U F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (p : KPCuspCharts.Cross F) (t : ℝ) :
    cuspFlatScalar F ζ hζ U R P H f c (radialPoint F ζ hζ p t) =
      (coefficient F ζ hζ U R P H f c p t : ℂ) := by
  simp only [cuspFlatScalar, radialPoint, labeledA_labeledAInv]
  rfl
private theorem cuspFlatScalar_smooth
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) :
    ContDiff ℝ (⊤ : ℕ∞) (cuspFlatScalar F ζ hζ U R P H f c) := by
  have tests := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar
    R.adelic_isHaar U R rfl P H realization
  have hact : ContDiff ℝ (⊤ : ℕ∞) (fun x : KPCuspGenuineMonodromy.SymmetricSpace F =>
      ((H.atlas U).cuspAtlas c.1).representative c.2 • x) := by
    obtain ⟨B,hB⟩ := Matrix.ProjGenLinGroup.mk_surjective
      (((H.atlas U).cuspAtlas c.1).representative c.2)
    rw [← hB]
    have he : (fun x : KPCuspGenuineMonodromy.SymmetricSpace F =>
        (Matrix.ProjGenLinGroup.mk B : KPCuspArithmetic.PGL2 F) • x) = KPCuspSiegel.glAction F B := by
      funext x
      exact KPCuspSiegel.action_mk F B x
    rw [he]
    exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
      (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding B)).of_le le_top
  have hlabel : ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ)) := by
    apply contDiff_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ => KPArch.H3) (placeEquiv F ζ hζ |>.symm i)).comp
      (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).contDiff
  exact ((tests.scalar_smooth f) c.1).comp (hact.comp hlabel)
private theorem actual_radial_height_sum
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    radialDerivative F ζ hζ U R P H f c p t =
      ∑ i : Fin (KPContCotangentActualOverlap.d F), HyperbolicChart.differential
        (KPContCotangentActualOverlap.d F) (cuspFlatScalar F ζ hζ U R P H f c)
          (radialPoint F ζ hζ p t) i 0 := by
  have he : (fun s => cuspFlatScalar F ζ hζ U R P H f c (radialPoint F ζ hζ p s)) =
      fun s => (coefficient F ζ hζ U R P H f c p s : ℂ) := by
    funext s
    exact cuspFlatScalar_radial F ζ hζ U R P H f c p s
  rw [radialDerivative, ← he]
  exact radial_deriv F ζ hζ _ p t
    ((cuspFlatScalar_smooth F ζ hζ U R P H realization f c).differentiable (by simp)).differentiableAt
private theorem actual_radial_energy_le
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    ‖radialDerivative F ζ hζ U R P H f c p t‖^2 ≤
      (KPContCotangentActualOverlap.d F : ℝ) *
      ∑ i : Fin (KPContCotangentActualOverlap.d F), ∑ k : Fin 3,
        ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F)
          (cuspFlatScalar F ζ hζ U R P H f c) (radialPoint F ζ hζ p t) i k‖^2 := by
  have he : (fun s => cuspFlatScalar F ζ hζ U R P H f c (radialPoint F ζ hζ p s)) =
      fun s => (coefficient F ζ hζ U R P H f c p s : ℂ) := by
    funext s
    exact cuspFlatScalar_radial F ζ hζ U R P H f c p s
  rw [radialDerivative, ← he]
  exact radial_energy_le F ζ hζ _ p t
    ((cuspFlatScalar_smooth F ζ hζ U R P H realization f c).differentiable (by simp)).differentiableAt
private theorem actual_radial_joint_continuous
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) :
    Continuous (fun z : KPCuspCharts.Cross F × ℝ => radialDerivative F ζ hζ U R P H f c z.1 z.2) := by
  have hd := (cuspFlatScalar_smooth F ζ hζ U R P H realization f c).continuous_fderiv (by simp)
  have hp : Continuous (fun z : KPCuspCharts.Cross F × ℝ => radialPoint F ζ hζ z.1 z.2) := by
    unfold radialPoint labeledAInv
    apply Continuous.comp (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).symm.continuous
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (KPCuspCharts.toArch_contDiff F).continuous
  have he : (fun z : KPCuspCharts.Cross F × ℝ => radialDerivative F ζ hζ U R P H f c z.1 z.2) =
      fun z => fderiv ℝ (cuspFlatScalar F ζ hζ U R P H f c)
        (radialPoint F ζ hζ z.1 z.2) (radialVector F) := by
    funext z
    rw [actual_radial_height_sum F ζ hζ U R P H realization f c z.1 z.2]
    simp only [radialVector, map_sum, HyperbolicChart.differential,
      Matrix.cons_val_zero, HyperbolicChart.coordinateDerivative]
  rw [he]
  exact (hd.comp hp).clm_apply continuous_const

theorem radialCoefficient_coframe_bound
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    (d F)⁻¹ * ‖radialDerivative F ζ hζ U R P H f c p t‖ ^ 2 ≤
      ∑ i : Fin (KPContCotangentActualOverlap.d F), ∑ k : Fin 3,
        ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F)
          (fun x => ((scalarSections f) c.1).val
            (((H.atlas U).cuspAtlas c.1).representative c.2 •
              labeledA (placeEquiv F ζ hζ) x))
          (labeledAInv (placeEquiv F ζ hζ) (KPCuspCharts.toArch F (p, t))) i k‖ ^ 2 := by
  apply (inv_mul_le_iff₀ (positive_dimension_proof F)).mpr
  have hd : (KPContCotangentActualOverlap.d F : ℝ) = d F := by
    have hn : KPContCotangentActualOverlap.d F = KPCuspLogShape.dimension F := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (placeEquiv F ζ hζ)
    rw [hn, dimension_eq_proof F ζ hζ]
  rw [← hd]
  exact actual_radial_energy_le F ζ hζ U R P H realization f c p t

theorem radialCoefficient_joint_continuous
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) :
    Continuous (fun z : KPCuspCharts.Cross F × ℝ =>
      radialDerivative F ζ hζ U R P H f c z.1 z.2) := by
  exact actual_radial_joint_continuous F ζ hζ U R P H realization f c

private theorem radialQuotient_map (c : Cusp F ζ hζ U R P H) :
    IsQuotientMap (fun z : KPCuspCharts.Cross F × ℝ =>
      (Quotient.mk (KPCuspCharts.crossRelation F (Stabilizer F ζ hζ U R P H c)) z.1, z.2)) := by
  let G := ((H.atlas U).cuspAtlas c.1).geometry c.2
  have h := G.radialPresentation.symm.isQuotientMap.comp
    (isQuotientMap_quotient_mk' (s := KPCuspCharts.totalRelation F (Stabilizer F ζ hζ U R P H c)))
  have he : (fun z : KPCuspCharts.Cross F × ℝ =>
      (Quotient.mk (KPCuspCharts.crossRelation F (Stabilizer F ζ hζ U R P H c)) z.1, z.2)) =
      G.radialPresentation.symm ∘
        Quotient.mk (KPCuspCharts.totalRelation F (Stabilizer F ζ hζ U R P H c)) := by
    funext z
    apply G.radialPresentation.injective
    simp only [Function.comp_apply, G.radialPresentation_formula, Homeomorph.apply_symm_apply]
  rw [he]
  exact h
private theorem scalarDensity_mk (f : S_U F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (p : KPCuspCharts.Cross F) (t : ℝ) :
    scalarDensity F ζ hζ U R P H f c (Quotient.mk _ p) t =
      Real.exp (-2 * d F * t) * ‖coefficient F ζ hζ U R P H f c p t‖ ^ 2 := by
  unfold scalarDensity v_c
  rw [Quotient.lift_mk]
  exact congrArg (fun x : ℝ => Real.exp (-2 * d F * t) * x)
    (hermitian_norm_proof F ζ hζ U R P H c p _)
private theorem gradientDensity_mk (f : S_U F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (p : KPCuspCharts.Cross F) (t : ℝ) :
    gradientDensity F ζ hζ U R P H f c (Quotient.mk _ p) t =
      Real.exp (-2 * d F * t) * ‖radialDerivative F ζ hζ U R P H f c p t‖ ^ 2 := by
  unfold gradientDensity nabla_t
  rw [Quotient.lift_mk]
  exact congrArg (fun x : ℝ => Real.exp (-2 * d F * t) * x)
    (hermitian_norm_proof F ζ hζ U R P H c p _)

private theorem scalarDensity_joint_continuous
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) :
    Continuous (fun z : Y_c F ζ hζ U R P H c × ℝ =>
      scalarDensity F ζ hζ U R P H f c z.1 z.2) := by
  apply (radialQuotient_map F ζ hζ U R P H c).continuous_iff.mpr
  have tests := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar
    R.adelic_isHaar U R rfl P H realization
  have hc := (cuspCoefficient_smooth F ζ hζ U R P H (scalarSections f)
    (tests.scalar_smooth f) c.1 c.2).continuous
  have he : ((fun z : Y_c F ζ hζ U R P H c × ℝ =>
      scalarDensity F ζ hζ U R P H f c z.1 z.2) ∘
        (fun z : KPCuspCharts.Cross F × ℝ => (Quotient.mk _ z.1, z.2))) =
      fun z : KPCuspCharts.Cross F × ℝ =>
        Real.exp (-2 * d F * z.2) * ‖coefficient F ζ hζ U R P H f c z.1 z.2‖ ^ 2 := by
    funext z
    exact scalarDensity_mk F ζ hζ U R P H f c z.1 z.2
  rw [he]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul (hc.norm.pow 2)

private theorem gradientDensity_joint_continuous
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) :
    Continuous (fun z : Y_c F ζ hζ U R P H c × ℝ =>
      gradientDensity F ζ hζ U R P H f c z.1 z.2) := by
  apply (radialQuotient_map F ζ hζ U R P H c).continuous_iff.mpr
  have he : ((fun z : Y_c F ζ hζ U R P H c × ℝ =>
      gradientDensity F ζ hζ U R P H f c z.1 z.2) ∘
        (fun z : KPCuspCharts.Cross F × ℝ => (Quotient.mk _ z.1, z.2))) =
      fun z : KPCuspCharts.Cross F × ℝ =>
        Real.exp (-2 * d F * z.2) * ‖radialDerivative F ζ hζ U R P H f c z.1 z.2‖ ^ 2 := by
    funext z
    exact gradientDensity_mk F ζ hζ U R P H f c z.1 z.2
  rw [he]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
    ((radialCoefficient_joint_continuous F ζ hζ U R P H realization f c).norm.pow 2)

private theorem compact_transverse_proof (c : Cusp F ζ hζ U R P H) :
    CompactSpace (Y_c F ζ hζ U R P H c) :=
  (((H.atlas U).cuspAtlas c.1).geometry c.2).compact_cross

private theorem finite_transverse_proof (c : Cusp F ζ hζ U R P H) :
    IsFiniteMeasure (nu_c F ζ hζ U R P H c) := by
  unfold nu_c
  refine ⟨?_⟩
  rw [Measure.smul_apply]
  refine ENNReal.mul_lt_top ((H.disintegration U).finite_componentWeight c.1) ?_
  exact (((H.atlas U).cuspAtlas c.1).geometry c.2).finite_sectionMeasure.measure_univ_lt_top

private theorem positive_transverse_proof (c : Cusp F ζ hζ U R P H) :
    0 < nu_c F ζ hζ U R P H c Set.univ := by
  unfold nu_c
  rw [Measure.smul_apply]
  refine ENNReal.mul_pos ?_ ?_
  · exact ne_of_gt ((H.disintegration U).positive_componentWeight c.1)
  · exact (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_sectionMeasure

private theorem section_base_proof (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (t : ℝ) (y : Y_c F ζ hζ U R P H c) :
    lineBase F ζ hζ U R P H c (v_c F ζ hζ U R P H f c t y) = y ∧
    lineBase F ζ hζ U R P H c (nabla_t F ζ hζ U R P H f c t y) = y := by
  constructor <;> induction y using Quotient.inductionOn with
  | h p => rfl

private theorem core_inclusion_proof (f : S_U F ζ hζ U R P H) :
    j_U F ζ hζ U R P H μG hμG hR realization
      (coreLift F ζ hζ U R P H μG hμG hR realization f) = iota f := by
  simp [j_U, coreLift, closedGradientEmbedding]

private theorem core_energy_proof (f : S_U F ζ hζ U R P H) :
    q_U F ζ hζ U R P H μG hμG hR realization
      (coreLift F ζ hζ U R P H μG hμG hR realization f) =
    KPContActualSectorFriedrichsSynthesis.energy F ζ hζ U R P H μG hμG hR realization
      (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f) := by
  simp [q_U, coreLift, closedGradient, closedGradientCoordinate,
    KPContActualSectorFriedrichsSynthesis.energy, closedGradientEnergy]

private theorem transition_coefficient (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (g : Stabilizer F ζ hζ U R P H c) (p : KPCuspCharts.Cross F) (t : ℝ) :
    coefficient F ζ hζ U R P H f c
        ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction g p) t =
      phaseTransport F ζ hζ U (((H.atlas U).line c.1).rho
        (KPCuspGenuineMonodromy.cuspInclusion F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
          (((H.atlas U).cuspAtlas c.1).cusp c.2)
          (((H.atlas U).cuspAtlas c.1).representative c.2) g))
        (coefficient F ζ hζ U R P H f c p t) :=
  (cuspCoefficient_transition F ζ hζ U R P H (scalarSections f) c.1 c.2 g p t).1

private theorem transition_radialDerivative (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (g : Stabilizer F ζ hζ U R P H c) (p : KPCuspCharts.Cross F) (t : ℝ) :
    radialDerivative F ζ hζ U R P H f c
        ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction g p) t =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line c.1).rho
        (KPCuspGenuineMonodromy.cuspInclusion F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
          (((H.atlas U).cuspAtlas c.1).cusp c.2)
          (((H.atlas U).cuspAtlas c.1).representative c.2) g)) : ℂ) *
        radialDerivative F ζ hζ U R P H f c p t := by
  have hfun : (fun s => (coefficient F ζ hζ U R P H f c
        ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction g p) s : ℂ)) =
      fun s => (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line c.1).rho
          (KPCuspGenuineMonodromy.cuspInclusion F
            (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
            (((H.atlas U).cuspAtlas c.1).cusp c.2)
            (((H.atlas U).cuspAtlas c.1).representative c.2) g)) : ℂ) *
        (coefficient F ζ hζ U R P H f c p s : ℂ) := by
    funext s
    rw [transition_coefficient F ζ hζ U R P H f c g p s]
    rfl
  simp only [radialDerivative]
  rw [hfun, deriv_const_mul_field]

private theorem componentMap_isEmbedding (c : Cusp F ζ hζ U R P H) :
    Topology.IsEmbedding
      (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative c.1)) := by
  have h1 : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative c.1) =
      (H.atlas U).components ∘ (Sigma.mk c.1) := by
    funext x
    exact ((H.atlas U).components_formula c.1 x).symm
  rw [h1]
  exact (H.atlas U).components.isEmbedding.comp Topology.IsEmbedding.sigmaMk

private theorem base_embedding_proof (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T) :
    Topology.IsEmbedding (endChart F ζ hζ U R P H c T) ∧
    Set.range (endChart F ζ hζ U R P H c T) = endSet F ζ hζ U R P H c T := by
  have hd : 0 < KPCuspLogShape.dimension F :=
    (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension
  have hth : (H.atlas U).threshold ≤ T := by
    rw [← (H.atlas U).common_threshold c.1]
    exact le_of_lt hT
  have hemb : Topology.IsEmbedding (KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
      (((H.atlas U).cuspAtlas c.1).cusp c.2)
      (((H.atlas U).cuspAtlas c.1).representative c.2) T) :=
    (KPMsFixedHaar.RadialIntegrationSteps.endMap_embedding (H.atlas U) c T hth)
  let G := ((H.atlas U).cuspAtlas c.1).geometry c.2
  have hpres : Topology.IsEmbedding (G.highPresentation T) :=
    (G.highPresentation T).isEmbedding
  have hfac : endChart F ζ hζ U R P H c T =
      KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative c.1) ∘
        (KPFiniteCuspAtlas.endMap F
          (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
          (((H.atlas U).cuspAtlas c.1).cusp c.2)
          (((H.atlas U).cuspAtlas c.1).representative c.2) T ∘
          (((H.atlas U).cuspAtlas c.1).geometry c.2).highPresentation T) := by
    funext z
    rfl
  refine ⟨?_, ?_⟩
  · rw [hfac]
    exact (componentMap_isEmbedding F ζ hζ U R P H c).comp (hemb.comp hpres)
  · rw [hfac, Set.range_comp, Set.range_comp,
      Set.range_eq_univ.mpr (Homeomorph.surjective _), Set.image_univ]
    rw [KPFiniteCuspAtlas.endMap_range F hd]
    rfl

private theorem fixed_haar_proof (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T) :
    Measure.map (endChart F ζ hζ U R P H c T)
      ((nu_c F ζ hζ U R P H c).prod
        (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
          (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)))) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        (endSet F ζ hζ U R P H c T) := by
  let At := H.atlas U
  let Gc := ((At.cuspAtlas c.1).geometry c.2)
  letI : T2Space (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    CoreChartLocalizers.quotient_hausdorff F ζ hζ _ U At
  letI : SecondCountableTopology (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    CoreChartLocalizers.chart_quotient_secondCountable F ζ hζ _ U At
  have hemb : Topology.IsEmbedding (fun x =>
      KPFiniteCuspAtlas.componentMap F ζ hζ U (At.representative c.1)
        (KPFiniteCuspAtlas.endMap F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (At.representative c.1))
          ((At.cuspAtlas c.1).cusp c.2) ((At.cuspAtlas c.1).representative c.2) T x)) := by
    exact (componentMap_isEmbedding F ζ hζ U R P H c).comp
      (KPMsFixedHaar.RadialIntegrationSteps.endMap_embedding At c T (by
        rw [← At.common_threshold c.1]; exact hT.le))
  letI : T0Space (KPCuspCharts.HighQuotient F (Stabilizer F ζ hζ U R P H c) T) := hemb.t0Space
  letI : SecondCountableTopology (KPCuspCharts.HighQuotient F (Stabilizer F ζ hζ U R P H c) T) :=
    hemb.secondCountableTopology
  letI : PolishSpace {p : KPCuspCharts.Coordinates F // T < p.2} :=
    (isOpen_lt continuous_const continuous_snd).polishSpace
  letI : BorelSpace (KPCuspCharts.HighQuotient F (Stabilizer F ζ hζ U R P H c) T) := inferInstance
  let ν := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  have hfinite : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ioi T → ℝ) ν) := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply,
      Set.image_univ, Subtype.range_coe]
    unfold ν KPCuspCharts.radialMeasure
    rw [withDensity_apply _ measurableSet_Ioi]
    have hd : (0 : ℝ) < KPCuspLogShape.dimension F := by
      exact_mod_cast Gc.positive_dimension
    have hi := integrableOn_exp_mul_Ioi (a := -2 * (KPCuspLogShape.dimension F : ℝ))
      (by linarith) T
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (fun t => (Real.exp_pos _).le))).mp hi.hasFiniteIntegral
  letI := hfinite
  let D := H.disintegration U
  let comp := KPFiniteCuspAtlas.componentMap F ζ hζ U (At.representative c.1)
  let E := KPFiniteCuspAtlas.endSet F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (At.representative c.1))
    ((At.cuspAtlas c.1).representative c.2) T
  have hcomp : Continuous comp := by
    have he : comp = At.components ∘ Sigma.mk c.1 := by
      funext x
      exact (At.components_formula c.1 x).symm
    rw [he]
    exact At.components.continuous.comp continuous_sigmaMk
  have hcompOpen : IsOpenMap comp := by
    have he : comp = At.components ∘ Sigma.mk c.1 := by
      funext x
      exact (At.components_formula c.1 x).symm
    rw [he]
    exact At.components.isOpenMap.comp isOpenMap_sigmaMk
  have hE : MeasurableSet (comp '' E) :=
    (hcompOpen _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ T)).measurableSet
  have hpre : comp ⁻¹' (comp '' E) = E :=
    Set.preimage_image_eq _ (componentMap_isEmbedding F ζ hζ U R P H c).injective
  have hth : At.threshold ≤ T := by
    rw [← At.common_threshold c.1]
    exact hT.le
  have hv := KPMsFixedHaar.RadialIntegrationSteps.end_volume_at_cutoff At c T hth
  have hsub : comp '' E ⊆ Set.range comp := Set.image_subset_range _ _
  have hres : ((KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
      (Set.range comp)).restrict (comp '' E) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict (comp '' E) := by
    rw [Measure.restrict_restrict hE, Set.inter_eq_left.mpr hsub]
  change Measure.map (endChart F ζ hζ U R P H c T)
    ((nu_c F ζ hζ U R P H c).prod
      (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
        (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)))) =
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict (comp '' E)
  rw [← hres, D.component_measure c.1, Measure.restrict_smul,
    Measure.restrict_map hcomp.measurable hE, hpre, ← hv]
  unfold nu_c endChart
  have hend : Measurable (KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (At.representative c.1))
      ((At.cuspAtlas c.1).cusp c.2) ((At.cuspAtlas c.1).representative c.2) T) := by
    apply measurable_from_quotient.mpr
    exact measurable_quotient_mk''.comp
      ((KPCuspSiegel.continuous_action F _).measurable.comp
        ((KPCuspCharts.toArchHomeomorph F Gc.positive_dimension).continuous.measurable.comp
          measurable_subtype_coe))
  have hpres := (Gc.highPresentation T).continuous.measurable
  have hwhole := (hcomp.measurable.comp hend).comp hpres
  rw [Measure.prod_smul_left]
  have hwh : AEMeasurable (endChart F ζ hζ U R P H c T)
      (Gc.sectionMeasure.prod (Measure.comap (Subtype.val : Set.Ioi T → ℝ) ν)) := hwhole.aemeasurable
  change Measure.map (endChart F ζ hζ U R P H c T)
    (D.componentWeight c.1 • Gc.sectionMeasure.prod (Measure.comap (Subtype.val : Set.Ioi T → ℝ) ν)) = _
  rw [Measure.map_smul _ hwh]
  congr 1
  rw [Measure.map_map hcomp.measurable hend,
    Measure.map_map (hcomp.measurable.comp hend) hpres]
  rfl

private theorem radial_tail_uniform_support
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (f : S_U F ζ hζ U R P H)
    (hsupp : scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T) :
    ∃ a b : ℝ, T < a ∧ ∀ (p : KPCuspCharts.Cross F) (t : ℝ),
      T < t → (t < a ∨ b < t) →
        (coefficient F ζ hζ U R P H f c p t : ℂ) = 0 ∧
        radialDerivative F ζ hζ U R P H f c p t = 0 := by
  have tests := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar
    R.adelic_isHaar U R rfl P H realization
  have hSupport := tests.scalar_support f
  have hCompact : IsCompact (tsupport (sectionNorm F ζ hζ U R P H (scalarSections f))) := by
    rw [← hSupport]
    exact f.property.2.2
  have hEmb := base_embedding_proof F ζ hζ U R P H c T hT
  have hContained : tsupport (sectionNorm F ζ hζ U R P H (scalarSections f)) ⊆
      Set.range (endChart F ζ hζ U R P H c T) := by
    rw [← hSupport, hEmb.2]
    exact hsupp
  obtain ⟨a, b, ha, hab⟩ := KPRadialTail.compact_embedding_height_bounds T
    (endChart F ζ hζ U R P H c T) hEmb.1 _ hCompact hContained
  have hpoint : ∀ (p : KPCuspCharts.Cross F) (t : ℝ) (ht : T < t),
      endChart F ζ hζ U R P H c T (Quotient.mk _ p, (⟨t, ht⟩ : Set.Ioi T)) =
        (H.atlas U).components ⟨c.1,
          Quotient.mk _ (cuspPoint F ζ hζ U R P H c.1 c.2 (p, t))⟩ := by
    intro p t ht
    unfold endChart
    rw [(((H.atlas U).cuspAtlas c.1).geometry c.2).highPresentation_formula]
    rw [(H.atlas U).components_formula]
    rfl
  have hzero : ∀ (p : KPCuspCharts.Cross F) (t : ℝ),
      T < t → (t < a ∨ b < t) → (coefficient F ζ hζ U R P H f c p t : ℂ) = 0 := by
    intro p t ht hout
    by_contra hne
    have hmem : endChart F ζ hζ U R P H c T (Quotient.mk _ p, (⟨t, ht⟩ : Set.Ioi T)) ∈
        tsupport (sectionNorm F ζ hζ U R P H (scalarSections f)) := by
      apply subset_tsupport
      change sectionNorm F ζ hζ U R P H (scalarSections f) _ ≠ 0
      rw [hpoint p t ht, sectionNorm_component]
      exact norm_ne_zero_iff.mpr hne
    have hz := hab _ hmem
    rcases hout with hout | hout <;> linarith [hz.1, hz.2]
  refine ⟨a, b, ha, fun p t ht hout => ⟨hzero p t ht hout, ?_⟩⟩
  have hopen : IsOpen (Set.Ioi T ∩ (Set.Iio a ∪ Set.Ioi b)) :=
    isOpen_Ioi.inter (isOpen_Iio.union isOpen_Ioi)
  have he : (fun s => (coefficient F ζ hζ U R P H f c p s : ℂ)) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds (show t ∈ Set.Ioi T ∩ (Set.Iio a ∪ Set.Ioi b) from ⟨ht, hout⟩)] with s hs
    exact hzero p s hs.1 hs.2
  exact he.deriv_eq.trans (deriv_const t (0 : ℂ))

section CompactTailIntegrability
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  (ν : Measure Y) [IsFiniteMeasure ν]
private theorem compact_tail_zeroExtension
    (f : Y × ℝ → ℝ) (hf : Continuous f) (T a b : ℝ) (ha : T < a)
    (hz : ∀ y t, T < t → (t < a ∨ b < t) → f (y,t) = 0) :
    Continuous (fun z : Y × ℝ => if T < z.2 then f z else 0) ∧
      HasCompactSupport (fun z : Y × ℝ => if T < z.2 then f z else 0) := by
  let g : Y × ℝ → ℝ := fun z => if T < z.2 then f z else 0
  have hzero : ∀ z : Y × ℝ, z.2 < a → g z = 0 := by
    intro z hza
    by_cases ht : T < z.2
    · simp only [g, if_pos ht]
      exact hz z.1 z.2 ht (Or.inl hza)
    · simp [g, ht]
  refine ⟨?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hza : z.2 < a
    · have he : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hza] with w hw
        exact hzero w hw
      exact continuousAt_const.congr_of_eventuallyEq he
    · have ht : T < z.2 := lt_of_lt_of_le ha (le_of_not_gt hza)
      have he : g =ᶠ[𝓝 z] f := by
        filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds ht] with w hw
        exact if_pos (show T < w.2 from hw)
      exact hf.continuousAt.congr_of_eventuallyEq he
  · apply HasCompactSupport.intro' (K := Set.univ ×ˢ Set.Icc a b)
      (isCompact_univ.prod isCompact_Icc) (isClosed_univ.prod isClosed_Icc)
    intro z hnot
    have hout : z.2 < a ∨ b < z.2 := by
      simpa only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
        not_and_or, not_le] using hnot
    by_cases ht : T < z.2
    · simp only [if_pos ht]
      exact hz z.1 z.2 ht hout
    · simp [ht]

private theorem compact_tail_integrable
    (f : Y × ℝ → ℝ) (hf : Continuous f) (T a b : ℝ) (ha : T < a)
    (hz : ∀ y t, T < t → (t < a ∨ b < t) → f (y,t) = 0) :
    (∀ y, IntegrableOn (fun t => f (y,t)) (Set.Ioi T) volume) ∧
      Integrable f (ν.prod (volume.restrict (Set.Ioi T))) := by
  have hg := compact_tail_zeroExtension f hf T a b ha hz
  have hgi := hg.1.integrable_of_hasCompactSupport (μ := ν.prod volume) hg.2
  have he : (fun z : Y × ℝ => if T < z.2 then f z else 0) =
      (Set.univ ×ˢ Set.Ioi T).indicator f := by
    funext z
    simp [Set.indicator, Set.mem_prod]
  rw [he, integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioi)] at hgi
  have hprod : Integrable f (ν.prod (volume.restrict (Set.Ioi T))) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hgi
  refine ⟨fun y => ?_, hprod⟩
  have hfy : Continuous (fun t : ℝ => f (y,t)) := hf.comp (continuous_const.prodMk continuous_id)
  have hzy : ∀ (_ : Unit) t, T < t → (t < a ∨ b < t) → (fun z : Unit × ℝ => f (y,z.2)) ((),t) = 0 := by
    intro u t ht hout
    exact hz y t ht hout
  have hg' := compact_tail_zeroExtension (fun z : Unit × ℝ => f (y,z.2))
    (hfy.comp continuous_snd) T a b ha hzy
  have hycont := hg'.1.comp ((show Continuous (fun _ : ℝ => ()) from continuous_const).prodMk continuous_id)
  have hycompact : HasCompactSupport (fun t : ℝ => if T < t then f (y,t) else 0) := by
    apply HasCompactSupport.intro' (K := Set.Icc a b) isCompact_Icc isClosed_Icc
    intro t hnot
    have hout : t < a ∨ b < t := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
    by_cases ht : T < t
    · simp [ht, hz y t ht hout]
    · simp [ht]
  have hi := hycont.integrable_of_hasCompactSupport (μ := volume) hycompact
  have he' : (fun t : ℝ => if T < t then f (y,t) else 0) =
      (Set.Ioi T).indicator (fun t => f (y,t)) := by
    funext t
    rfl
  change Integrable (fun t : ℝ => if T < t then f (y,t) else 0) volume at hi
  rwa [he', integrable_indicator_iff measurableSet_Ioi] at hi

end CompactTailIntegrability

theorem radialDensities_integrable
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (f : S_U F ζ hζ U R P H)
    (hsupp : scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T) :
    (∀ y, IntegrableOn (scalarDensity F ζ hζ U R P H f c y) (Set.Ioi T) volume ∧
      IntegrableOn (gradientDensity F ζ hζ U R P H f c y) (Set.Ioi T) volume) ∧
    Integrable (fun z : Y_c F ζ hζ U R P H c × ℝ =>
      scalarDensity F ζ hζ U R P H f c z.1 z.2)
      ((nu_c F ζ hζ U R P H c).prod (volume.restrict (Set.Ioi T))) ∧
    Integrable (fun z : Y_c F ζ hζ U R P H c × ℝ =>
      gradientDensity F ζ hζ U R P H f c z.1 z.2)
      ((nu_c F ζ hζ U R P H c).prod (volume.restrict (Set.Ioi T))) := by
  letI := compact_transverse_proof F ζ hζ U R P H c
  letI := finite_transverse_proof F ζ hζ U R P H c
  obtain ⟨a, b, ha, hz⟩ := radial_tail_uniform_support F ζ hζ U R P H realization c T hT f hsupp
  have hzero : ∀ (y : Y_c F ζ hζ U R P H c) (t : ℝ),
      T < t → (t < a ∨ b < t) →
      scalarDensity F ζ hζ U R P H f c y t = 0 ∧
      gradientDensity F ζ hζ U R P H f c y t = 0 := by
    intro y t ht hout
    induction y using Quotient.inductionOn with
    | h p =>
      obtain ⟨hc, hd⟩ := hz p t ht hout
      rw [scalarDensity_mk, gradientDensity_mk]
      have hc' : ‖coefficient F ζ hζ U R P H f c p t‖ = 0 := by
        change ‖(coefficient F ζ hζ U R P H f c p t : ℂ)‖ = 0
        rw [hc, norm_zero]
      simp [hc', hd]
  have hs := compact_tail_integrable (nu_c F ζ hζ U R P H c)
    (fun z : Y_c F ζ hζ U R P H c × ℝ => scalarDensity F ζ hζ U R P H f c z.1 z.2)
    (scalarDensity_joint_continuous F ζ hζ U R P H realization f c) T a b ha
    (fun y t ht hout => (hzero y t ht hout).1)
  have hg := compact_tail_integrable (nu_c F ζ hζ U R P H c)
    (fun z : Y_c F ζ hζ U R P H c × ℝ => gradientDensity F ζ hζ U R P H f c z.1 z.2)
    (gradientDensity_joint_continuous F ζ hζ U R P H realization f c) T a b ha
    (fun y t ht hout => (hzero y t ht hout).2)
  exact ⟨fun y => ⟨hs.1 y, hg.1 y⟩, hs.2, hg.2⟩

private theorem iota_norm_integral (f : S_U F ζ hζ U R P H) :
    ‖iota f‖ ^ 2 = ∫ b, sectionNorm F ζ hζ U R P H (scalarSections f) b ^ 2
      ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
  have hsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections f) :=
    (Classical.choose_spec (scalar_gluing f)).1.1
  have hcont : Continuous (scalarCovered f).val :=
    (KPContSectorLineL2Isometry.continuous_iff F ζ hζ U R P H (scalarSections f)).mp
      (fun i => (hsmooth i).continuous)
  have hn := kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H (scalarCovered f)
    hcont.measurable
  have he : ‖iota f‖ ^ 2 =
      (∫⁻ b, ENNReal.ofReal (sectionNorm F ζ hζ U R P H (scalarSections f) b ^ 2)
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).toReal := by
    have h := hn.lp_norm (scalar_memLp f)
    change ‖(scalar_memLp f).toLp (scalarCovered f).val‖ ^ 2 = _
    rw [h]
    congr 2
    funext b
    simp only [KPContSectorFixedLineNormIntegrals.lineNorm, S_scalarCovered]
  rw [he]
  symm
  apply integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hm : Measurable (fun b => ENNReal.ofReal (sectionNorm F ζ hζ U R P H (scalarSections f) b ^ 2)) := by
    have h := hn.borel
    change Measurable (fun b => ENNReal.ofReal
      (sectionNorm F ζ hζ U R P H (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H (scalarCovered f)) b ^ 2)) at h
    rw [S_scalarCovered] at h
    exact h
  have hr : (fun b => sectionNorm F ζ hζ U R P H (scalarSections f) b ^ 2) =
      fun b => (ENNReal.ofReal (sectionNorm F ζ hζ U R P H (scalarSections f) b ^ 2)).toReal := by
    funext b
    rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [hr]
  exact hm.ennreal_toReal.aestronglyMeasurable

theorem scalar_radial_norm
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (f : S_U F ζ hζ U R P H)
    (hsupp : scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T) :
    ‖iota f‖ ^ 2 = ∫ y, ∫ t in Set.Ioi T,
      scalarDensity F ζ hζ U R P H f c y t ∂volume ∂nu_c F ζ hζ U R P H c := by
  let N := fun b => sectionNorm F ζ hζ U R P H (scalarSections f) b ^ 2
  let L := fun b => ENNReal.ofReal (N b)
  have hsmooth : IsSmoothSections F ζ hζ U R P H (scalarSections f) :=
    (Classical.choose_spec (scalar_gluing f)).1.1
  have hcont : Continuous (scalarCovered f).val :=
    (KPContSectorLineL2Isometry.continuous_iff F ζ hζ U R P H (scalarSections f)).mp
      (fun i => (hsmooth i).continuous)
  have hnorm := kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H (scalarCovered f)
    hcont.measurable
  have hL : Measurable L := by
    have h := hnorm.borel
    change Measurable (fun b => ENNReal.ofReal
      (sectionNorm F ζ hζ U R P H (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H (scalarCovered f)) b ^ 2)) at h
    rw [S_scalarCovered] at h
    exact h
  have hNsupp : Function.support L ⊆ endSet F ζ hζ U R P H c T := by
    intro b hb
    apply hsupp
    rw [(kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar
      R.adelic_isHaar U R rfl P H realization).scalar_support f]
    apply subset_tsupport
    intro hz
    exact hb (by simp [L, N, hz])
  let ν := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  let μt := Measure.comap (Subtype.val : Set.Ioi T → ℝ) ν
  letI : IsFiniteMeasure μt := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply,
      Set.image_univ, Subtype.range_coe]
    unfold ν KPCuspCharts.radialMeasure
    rw [withDensity_apply _ measurableSet_Ioi]
    have hd : (0 : ℝ) < KPCuspLogShape.dimension F := by
      exact_mod_cast (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension
    have hi := integrableOn_exp_mul_Ioi (a := -2 * (KPCuspLogShape.dimension F : ℝ))
      (by linarith) T
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (fun t => (Real.exp_pos _).le))).mp hi.hasFiniteIntegral
  have hemb := (base_embedding_proof F ζ hζ U R P H c T hT).1
  have hpoint : ∀ y t, L (endChart F ζ hζ U R P H c T (y,t)) =
      ENNReal.ofReal (lineNormSq F ζ hζ U R P H c (v_c F ζ hζ U R P H f c t.val y)) := by
    intro y t
    induction y using Quotient.inductionOn with
    | h p =>
      unfold endChart
      rw [(((H.atlas U).cuspAtlas c.1).geometry c.2).highPresentation_formula,
        ← (H.atlas U).components_formula]
      change ENNReal.ofReal (sectionNorm F ζ hζ U R P H (scalarSections f)
        ((H.atlas U).components ⟨c.1, Quotient.mk _ (cuspPoint F ζ hζ U R P H c.1 c.2 (p,t.val))⟩) ^ 2) = _
      rw [sectionNorm_component]
      unfold v_c
      rw [Quotient.lift_mk, hermitian_norm_proof]
      rfl
  have hl : (∫⁻ b, L b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) =
      ∫⁻ z : Y_c F ζ hζ U R P H c × ℝ,
        ENNReal.ofReal (scalarDensity F ζ hζ U R P H f c z.1 z.2)
        ∂(nu_c F ζ hζ U R P H c).prod (volume.restrict (Set.Ioi T)) := by
    rw [← setLIntegral_eq_of_support_subset hNsupp, ← fixed_haar_proof F ζ hζ U R P H c T hT,
      lintegral_map hL hemb.continuous.measurable]
    have hp := lintegral_prod (μ := nu_c F ζ hζ U R P H c) (ν := μt)
      (fun z : Y_c F ζ hζ U R P H c × Set.Ioi T => L (endChart F ζ hζ U R P H c T z))
      ((hL.comp hemb.continuous.measurable).aemeasurable)
    rw [hp]
    simp_rw [hpoint]
    have hr : ∀ y, (∫⁻ t : Set.Ioi T, ENNReal.ofReal
        (lineNormSq F ζ hζ U R P H c (v_c F ζ hζ U R P H f c t.val y)) ∂μt) =
        ∫⁻ t in Set.Ioi T, ENNReal.ofReal (scalarDensity F ζ hζ U R P H f c y t) ∂volume := by
      intro y
      dsimp only [μt]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun t : ℝ => ENNReal.ofReal (lineNormSq F ζ hζ U R P H c
          (v_c F ζ hζ U R P H f c t y)))]
      unfold ν KPCuspCharts.radialMeasure
      rw [restrict_withDensity measurableSet_Ioi]
      have hw : Measurable (fun t : ℝ => ENNReal.ofReal
          (Real.exp (-2 * (KPCuspLogShape.dimension F : ℝ) * t))) :=
        ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable)
      rw [lintegral_withDensity_eq_lintegral_mul _ hw]
      · apply lintegral_congr
        intro t
        rw [scalarDensity, dimension_eq_proof F ζ hζ,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        rfl
      · have hc : Continuous (fun t : ℝ => scalarDensity F ζ hζ U R P H f c y t) :=
          (scalarDensity_joint_continuous F ζ hζ U R P H realization f c).comp
            (continuous_const.prodMk continuous_id)
        have hn : Continuous (fun t : ℝ => lineNormSq F ζ hζ U R P H c
            (v_c F ζ hζ U R P H f c t y)) := by
          have hdiv : Continuous (fun t : ℝ => scalarDensity F ζ hζ U R P H f c y t /
              Real.exp (-2 * d F * t)) :=
            hc.div (Real.continuous_exp.comp (continuous_const.mul continuous_id))
              (fun t => (Real.exp_pos _).ne')
          simpa only [scalarDensity, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] using hdiv
        exact ENNReal.measurable_ofReal.comp hn.measurable
    simp_rw [hr]
    symm
    apply lintegral_prod
    exact (ENNReal.measurable_ofReal.comp
      (scalarDensity_joint_continuous F ζ hζ U R P H realization f c).measurable).aemeasurable
  have hi := (radialDensities_integrable F ζ hζ U R P H realization c T hT f hsupp).2.1
  letI := finite_transverse_proof F ζ hζ U R P H c
  rw [← integral_prod _ hi]
  rw [iota_norm_integral F ζ hζ U R P H f]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hL.ennreal_toReal.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun b =>
      ENNReal.toReal_ofReal (sq_nonneg _)))]
  rw [hl]
  symm
  apply integral_eq_lintegral_of_nonneg_ae _ hi.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private theorem actual_lift_exists (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H))
      (y : KPContCotangentOverlapRationalBranches.omega a),
      KPContCotangentOverlapRationalBranches.q a y.val = x := by
  let C := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hB := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H C
  have hx : x ∈ ⋃ n, KPContActualCotangentBorelRefinement.basePiece C n := by
    rw [hB.covers]
    exact Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := Set.mem_range.mp (hB.base_subset n hn)
  refine ⟨C.chart n, KPContActualCotangentPieceHilbertSum.coordinates (C.chart n) y, ?_⟩
  have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
    funext k
    simp [labeledA, labeledAInv]
  simpa only [KPContCotangentOverlapRationalBranches.q,
    KPContActualCotangentCountableShrinking.ShrunkChart.toBase,
    KPContActualCotangentPieceHilbertSum.coordinates, Subtype.coe_mk, hi] using hy

theorem fullPlacePair_normSquare (W : T_U F ζ hζ U R P H)
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    (∑ i : Fin (KPContCotangentActualOverlap.d F),
      KPContActualSectorFriedrichsSynthesis.placePair W W i x).re =
    (KPContActualCotangentMeasurableFamilies.normSquare W.val x : ℝ) := by
  obtain ⟨a, y, rfl⟩ := actual_lift_exists F ζ hζ U R P H x
  simp only [KPContActualCotangentMeasurableFamilies.normSquare_chart,
    map_sum, KPContActualSectorFriedrichsSynthesis.placePair_chart,
    Complex.re_sum,
    Complex.ofReal_re, NNReal.coe_pow, coe_nnnorm, PiLp.norm_sq_eq_of_L2,
    Fintype.sum_prod_type]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem coreLift_gradient_integral (f : S_U F ζ hζ U R P H) :
    q_U F ζ hζ U R P H μG hμG hR realization
      (coreLift F ζ hζ U R P H μG hμG hR realization f) =
      ∫ x, (KPContActualCotangentMeasurableFamilies.normSquare
        (KPContActualSectorTestDifferentialDescent.D_U f).val x : ℝ)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hgrad : closedGradient F ζ hζ U R P H μG hμG hR realization
      (coreLift F ζ hζ U R P H μG hμG hR realization f) =
      j (KPContActualSectorTestDifferentialDescent.D_U f) := by
    change (A).closure
      (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f) = _
    have h := LinearPMap.apply_comp_inclusion (A).le_closure
      ⟨iota f, LinearMap.mem_range_self iota f⟩
    exact h.symm.trans (KPTestOperator.descend_image _ _ _ _ f)
  rw [q_U, hgrad]
  exact (kp_cont_actual_sector_cotangent_l2 F ζ hζ μG hμG U R hR P H realization).norm_integral
    (j (KPContActualSectorTestDifferentialDescent.D_U f))
    (cotangentSquareFamily (KPContActualSectorTestDifferentialDescent.D_U f)) rfl

theorem radialDerivative_intrinsic_bound
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    (d F)⁻¹ * ‖radialDerivative F ζ hζ U R P H f c p t‖ ^ 2 ≤
    (KPContActualCotangentMeasurableFamilies.normSquare
      (KPContActualSectorTestDifferentialDescent.D_U f).val
      ((H.atlas U).components ⟨c.1, Quotient.mk _
        (cuspPoint F ζ hζ U R P H c.1 c.2 (p,t))⟩) : ℝ) := by
  have hb := radialCoefficient_coframe_bound F ζ hζ U R P H realization f c p t
  rw [KPContCuspCoframeNaturality.actual_cusp_coframe_placePair F ζ hζ U R P H realization f c p t,
    fullPlacePair_normSquare F ζ hζ U R P H] at hb
  exact hb

theorem radial_energy_comparison
    (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (f : S_U F ζ hζ U R P H)
    (hsupp : scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T) :
    (d F)⁻¹ * (∫ y, ∫ t in Set.Ioi T,
      gradientDensity F ζ hζ U R P H f c y t ∂volume ∂nu_c F ζ hζ U R P H c) ≤
      q_U F ζ hζ U R P H μG hμG hR realization
        (coreLift F ζ hζ U R P H μG hμG hR realization f) := by
  let N := fun x => (KPContActualCotangentMeasurableFamilies.normSquare
    (KPContActualSectorTestDifferentialDescent.D_U f).val x : ℝ)
  let L := fun x => ENNReal.ofReal (N x)
  have hN : Measurable N :=
    (KPContActualCotangentMeasurableFamilies.measurable_normSquare _).coe_nnreal_real
  have hL : Measurable L := ENNReal.measurable_ofReal.comp hN
  have hNi : Integrable N (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
    KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare
      (cotangentSquareFamily (KPContActualSectorTestDifferentialDescent.D_U f))
  let ν := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  let μt := Measure.comap (Subtype.val : Set.Ioi T → ℝ) ν
  letI : IsFiniteMeasure μt := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply,
      Set.image_univ, Subtype.range_coe]
    unfold ν KPCuspCharts.radialMeasure
    rw [withDensity_apply _ measurableSet_Ioi]
    have hd : (0 : ℝ) < KPCuspLogShape.dimension F := by
      exact_mod_cast (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension
    have hi := integrableOn_exp_mul_Ioi (a := -2 * (KPCuspLogShape.dimension F : ℝ))
      (by linarith) T
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (fun t => (Real.exp_pos _).le))).mp hi.hasFiniteIntegral
  letI := finite_transverse_proof F ζ hζ U R P H c
  have hi := (radialDensities_integrable F ζ hζ U R P H realization c T hT f hsupp).2.2
  let J := ∫⁻ z : Y_c F ζ hζ U R P H c × ℝ,
    ENNReal.ofReal (gradientDensity F ζ hζ U R P H f c z.1 z.2)
      ∂(nu_c F ζ hζ U R P H c).prod (volume.restrict (Set.Ioi T))
  have hJ : J = ∫⁻ z : Y_c F ζ hζ U R P H c × Set.Ioi T,
      ENNReal.ofReal (lineNormSq F ζ hζ U R P H c
        (nabla_t F ζ hζ U R P H f c z.2.val z.1))
      ∂(nu_c F ζ hζ U R P H c).prod μt := by
    dsimp only [J]
    rw [lintegral_prod (μ := nu_c F ζ hζ U R P H c)
      (ν := volume.restrict (Set.Ioi T))
      (fun z : Y_c F ζ hζ U R P H c × ℝ =>
        ENNReal.ofReal (gradientDensity F ζ hζ U R P H f c z.1 z.2))
      (ENNReal.measurable_ofReal.comp
        (gradientDensity_joint_continuous F ζ hζ U R P H realization f c).measurable).aemeasurable]
    have hr : ∀ y, (∫⁻ t : Set.Ioi T, ENNReal.ofReal
        (lineNormSq F ζ hζ U R P H c (nabla_t F ζ hζ U R P H f c t.val y)) ∂μt) =
        ∫⁻ t in Set.Ioi T, ENNReal.ofReal (gradientDensity F ζ hζ U R P H f c y t) ∂volume := by
      intro y
      dsimp only [μt]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun t : ℝ => ENNReal.ofReal (lineNormSq F ζ hζ U R P H c
          (nabla_t F ζ hζ U R P H f c t y)))]
      unfold ν KPCuspCharts.radialMeasure
      rw [restrict_withDensity measurableSet_Ioi]
      have hw : Measurable (fun t : ℝ => ENNReal.ofReal
          (Real.exp (-2 * (KPCuspLogShape.dimension F : ℝ) * t))) :=
        ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable)
      rw [lintegral_withDensity_eq_lintegral_mul _ hw]
      · apply lintegral_congr
        intro t
        rw [gradientDensity, dimension_eq_proof F ζ hζ,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        rfl
      · have hc : Continuous (fun t : ℝ => gradientDensity F ζ hζ U R P H f c y t) :=
          (gradientDensity_joint_continuous F ζ hζ U R P H realization f c).comp
            (continuous_const.prodMk continuous_id)
        have hn : Continuous (fun t : ℝ => lineNormSq F ζ hζ U R P H c
            (nabla_t F ζ hζ U R P H f c t y)) := by
          have hdiv : Continuous (fun t : ℝ => gradientDensity F ζ hζ U R P H f c y t /
              Real.exp (-2 * d F * t)) :=
            hc.div (Real.continuous_exp.comp (continuous_const.mul continuous_id))
              (fun t => (Real.exp_pos _).ne')
          simpa only [gradientDensity, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] using hdiv
        exact ENNReal.measurable_ofReal.comp hn.measurable
    simp_rw [← hr]
    symm
    apply lintegral_prod
    have hcont : Continuous (fun z : Y_c F ζ hζ U R P H c × ℝ =>
        lineNormSq F ζ hζ U R P H c (nabla_t F ζ hζ U R P H f c z.2 z.1)) := by
      have hdiv : Continuous (fun z : Y_c F ζ hζ U R P H c × ℝ =>
          gradientDensity F ζ hζ U R P H f c z.1 z.2 / Real.exp (-2 * d F * z.2)) :=
        (gradientDensity_joint_continuous F ζ hζ U R P H realization f c).div
          (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
          (fun z => (Real.exp_pos _).ne')
      simpa only [gradientDensity, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] using hdiv
    exact (ENNReal.measurable_ofReal.comp (hcont.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).measurable).aemeasurable
  have hpoint : ∀ z : Y_c F ζ hζ U R P H c × Set.Ioi T,
      ENNReal.ofReal ((d F)⁻¹) * ENNReal.ofReal
        (lineNormSq F ζ hζ U R P H c (nabla_t F ζ hζ U R P H f c z.2.val z.1)) ≤
      L (endChart F ζ hζ U R P H c T z) := by
    rintro ⟨y,t⟩
    induction y using Quotient.inductionOn with
    | h p =>
      unfold nabla_t endChart
      rw [Quotient.lift_mk, hermitian_norm_proof,
        (((H.atlas U).cuspAtlas c.1).geometry c.2).highPresentation_formula,
        ← (H.atlas U).components_formula,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (positive_dimension_proof F).le)]
      exact ENNReal.ofReal_le_ofReal (radialDerivative_intrinsic_bound F ζ hζ U R P H realization f c p t.val)
  have hlin : ENNReal.ofReal ((d F)⁻¹) * J ≤ ∫⁻ x, L x
      ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
    rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ z, L (endChart F ζ hζ U R P H c T z)
        ∂(nu_c F ζ hζ U R P H c).prod μt := lintegral_mono hpoint
      _ = ∫⁻ x in endSet F ζ hζ U R P H c T, L x
          ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
        rw [← fixed_haar_proof F ζ hζ U R P H c T hT,
          lintegral_map hL (base_embedding_proof F ζ hζ U R P H c T hT).1.continuous.measurable]
      _ ≤ ∫⁻ x, L x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
        lintegral_mono' Measure.restrict_le_self le_rfl
  have hreal := ENNReal.toReal_mono
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x =>
      (KPContActualCotangentMeasurableFamilies.normSquare _ x).coe_nonneg)).mp hNi.hasFiniteIntegral).ne hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (positive_dimension_proof F).le)] at hreal
  rw [coreLift_gradient_integral F ζ hζ U R P H μG hμG hR realization f]
  rw [← integral_prod _ hi]
  have hgpos : 0 ≤ᵐ[(nu_c F ζ hζ U R P H c).prod (volume.restrict (Set.Ioi T))]
      (fun z : Y_c F ζ hζ U R P H c × ℝ => gradientDensity F ζ hζ U R P H f c z.1 z.2) :=
    Filter.Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [integral_eq_lintegral_of_nonneg_ae hgpos hi.aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
    (KPContActualCotangentMeasurableFamilies.normSquare _ x).coe_nonneg) hNi.aestronglyMeasurable]
  exact hreal

theorem high_cusp_relation_parallel
    (c : Cusp F ζ hζ U R P H) (γ : KPCuspGenuineMonodromy.Component F ζ hζ U
      ((H.atlas U).representative c.1))
    (p q : KPCuspCharts.Cross F) (t s : ℝ)
    (ht : ((H.atlas U).cuspAtlas c.1).threshold < t)
    (hs : ((H.atlas U).cuspAtlas c.1).threshold < s)
    (he : cuspPoint F ζ hζ U R P H c.1 c.2 (q,s) =
      (γ : KPCuspArithmetic.PGL2 F) • cuspPoint F ζ hζ U R P H c.1 c.2 (p,t)) :
    s = t ∧ ∀ r : ℝ, cuspPoint F ζ hζ U R P H c.1 c.2 (q,r) =
      (γ : KPCuspArithmetic.PGL2 F) • cuspPoint F ζ hζ U R P H c.1 c.2 (p,r) := by
  let At := H.atlas U
  let σ := (At.cuspAtlas c.1).representative c.2
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (At.representative c.1)
  have hd := (At.cuspAtlas c.1).geometry c.2 |>.positive_dimension
  have hz : σ • KPCuspCharts.toArch F (p,t) ∈
      KPCuspSiegel.highCusp F σ (At.cuspAtlas c.1).threshold := by
    refine ⟨KPCuspCharts.toArch F (p,t), ?_, rfl⟩
    change (At.cuspAtlas c.1).threshold < KPCuspLogShape.meanHeight _ _
    rw [KPCuspCharts.toArch_meanHeight F hd]
    exact ht
  have hγz : (γ : KPCuspArithmetic.PGL2 F) • (σ • KPCuspCharts.toArch F (p,t)) ∈
      KPCuspSiegel.highCusp F σ (At.cuspAtlas c.1).threshold := by
    change (γ : KPCuspArithmetic.PGL2 F) • cuspPoint F ζ hζ U R P H c.1 c.2 (p,t) ∈ _
    rw [← he]
    refine ⟨KPCuspCharts.toArch F (q,s), ?_, rfl⟩
    change (At.cuspAtlas c.1).threshold < KPCuspLogShape.meanHeight _ _
    rw [KPCuspCharts.toArch_meanHeight F hd]
    exact hs
  have hp := KPContGenericEndMapRigidity.actual_high_intersection_of_endMap_injective
    F hd Γ ((At.cuspAtlas c.1).cusp c.2) σ (At.cuspAtlas c.1).threshold
    ((At.cuspAtlas c.1).end_embedding c.2).injective γ _ hz hγz
  let g : Stabilizer F ζ hζ U R P H c :=
    ⟨σ⁻¹ * (γ : KPCuspArithmetic.PGL2 F) * σ,
      Subgroup.mem_map.mpr ⟨γ, hp, by
        change σ⁻¹ * (γ : KPCuspArithmetic.PGL2 F) * (σ⁻¹)⁻¹ = _
        rw [inv_inv]⟩⟩
  have hg : (KPCuspGenuineMonodromy.cuspInclusion F Γ
      ((At.cuspAtlas c.1).cusp c.2) σ g : KPCuspArithmetic.PGL2 F) = γ := by
    rw [KPCuspGenuineMonodromy.cuspInclusion_formula]
    change σ * (σ⁻¹ * (γ : KPCuspArithmetic.PGL2 F) * σ) * σ⁻¹ = _
    group
  have hflat : KPCuspCharts.toArch F (q,s) =
      KPCuspCharts.toArch F ((((At.cuspAtlas c.1).geometry c.2).crossAction g p),t) := by
    have h := he
    have ht' := cuspPoint_transition F ζ hζ U R P H c g p t
    have hg' : KPCuspGenuineMonodromy.cuspInclusion F Γ
        ((At.cuspAtlas c.1).cusp c.2) σ g = γ := Subtype.ext hg
    change cuspPoint F ζ hζ U R P H c.1 c.2
        ((((At.cuspAtlas c.1).geometry c.2).crossAction g p),t) =
      (KPCuspGenuineMonodromy.cuspInclusion F Γ
        ((At.cuspAtlas c.1).cusp c.2) σ g : KPCuspArithmetic.PGL2 F) •
        cuspPoint F ζ hζ U R P H c.1 c.2 (p,t) at ht'
    rw [hg'] at ht'
    rw [← ht'] at h
    exact MulAction.injective σ h
  have hcoord := (KPCuspCharts.toArchHomeomorph F hd).injective hflat
  refine ⟨(Prod.ext_iff.mp hcoord).2, ?_⟩
  intro r
  have hq : q = ((At.cuspAtlas c.1).geometry c.2).crossAction g p := (Prod.ext_iff.mp hcoord).1
  rw [hq, cuspPoint_transition]
  have hg' : KPCuspGenuineMonodromy.cuspInclusion F Γ
      ((At.cuspAtlas c.1).cusp c.2) σ g = γ := Subtype.ext hg
  exact congrArg (fun δ : Γ => (δ : KPCuspArithmetic.PGL2 F) •
    cuspPoint F ζ hζ U R P H c.1 c.2 (p,r)) hg'

theorem endLineRelation_iff_parallel
    (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (z z' : (KPCuspCharts.Cross F × Set.Ioi T) × Coefficient F ζ hζ U) :
    endLineRelation F ζ hζ U R P H c T z z' ↔
      transverseLineRelation F ζ hζ U R P H c (z.1.1,z.2) (z'.1.1,z'.2) ∧
      z.1.2 = z'.1.2 := by
  constructor
  · rintro ⟨γ, hp, hc⟩
    have hh := high_cusp_relation_parallel F ζ hζ U R P H c γ z.1.1 z'.1.1
      z.1.2.val z'.1.2.val (lt_trans hT z.1.2.property) (lt_trans hT z'.1.2.property) hp
    exact ⟨⟨γ, hh.2 _, hc⟩, Subtype.ext hh.1.symm⟩
  · rintro ⟨⟨γ, hp, hc⟩, ht⟩
    have hh := high_cusp_relation_parallel F ζ hζ U R P H c γ z.1.1 z'.1.1
      (((H.atlas U).cuspAtlas c.1).threshold + 1)
      (((H.atlas U).cuspAtlas c.1).threshold + 1) (by linarith) (by linarith) hp
    refine ⟨γ, ?_, hc⟩
    change cuspPoint F ζ hζ U R P H c.1 c.2 (z'.1.1,z'.1.2.val) =
      (γ : KPCuspArithmetic.PGL2 F) • cuspPoint F ζ hζ U R P H c.1 c.2 (z.1.1,z.1.2.val)
    rw [← ht]
    exact hh.2 _

 def radialLineForward (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (z : L_c F ζ hζ U R P H c × Set.Ioi T) : EndLine F ζ hζ U R P H c T :=
  Quotient.lift (fun w : KPCuspCharts.Cross F × Coefficient F ζ hζ U =>
    Quotient.mk _ ((w.1,z.2),w.2)) (fun w w' hw => Quotient.sound
      ((endLineRelation_iff_parallel F ζ hζ U R P H c T hT _ _).mpr ⟨hw,rfl⟩)) z.1

 def radialLineBackward (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T) :
    EndLine F ζ hζ U R P H c T → L_c F ζ hζ U R P H c × Set.Ioi T :=
  Quotient.lift (fun w => (Quotient.mk _ (w.1.1,w.2),w.1.2)) (fun w w' hw => by
    obtain ⟨hl,ht⟩ := (endLineRelation_iff_parallel F ζ hζ U R P H c T hT w w').mp hw
    exact Prod.ext (Quotient.sound hl) ht)

def radialLineHomeomorph (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T) :
    L_c F ζ hζ U R P H c × Set.Ioi T ≃ₜ EndLine F ζ hζ U R P H c T where
  toFun := radialLineForward F ζ hζ U R P H c T hT
  invFun := radialLineBackward F ζ hζ U R P H c T hT
  left_inv := by
    rintro ⟨y,t⟩
    induction y using Quotient.inductionOn with
    | h p => rfl
  right_inv := by
    intro y
    induction y using Quotient.inductionOn with
    | h p => rfl
  continuous_toFun := by
    letI : LocallyCompactSpace (Set.Ioi T) := isOpen_Ioi.locallyCompactSpace
    apply (isQuotientMap_quotient_mk'
      (s := transverseLineRelation F ζ hζ U R P H c)).continuous_lift_prod_left
    have he : (fun z : (KPCuspCharts.Cross F × Coefficient F ζ hζ U) × Set.Ioi T =>
        radialLineForward F ζ hζ U R P H c T hT (Quotient.mk _ z.1,z.2)) =
        fun z => Quotient.mk (endLineRelation F ζ hζ U R P H c T) ((z.1.1,z.2),z.1.2) := rfl
    change Continuous (fun z : (KPCuspCharts.Cross F × Coefficient F ζ hζ U) × Set.Ioi T =>
      radialLineForward F ζ hζ U R P H c T hT (Quotient.mk _ z.1,z.2))
    rw [he]
    exact continuous_quotient_mk'.comp
      ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  continuous_invFun := by
    apply Continuous.quotient_lift
    exact ((continuous_quotient_mk'.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd)

@[simp] theorem radialLineHomeomorph_mk
    (c : Cusp F ζ hζ U R P H) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (p : KPCuspCharts.Cross F) (a : Coefficient F ζ hζ U) (t : Set.Ioi T) :
    radialLineHomeomorph F ζ hζ U R P H c T hT (Quotient.mk _ (p,a),t) =
      Quotient.mk _ ((p,t),a) := rfl

private theorem actualLine_quotient_open (c : Cusp F ζ hζ U R P H) :
    IsOpenMap (Quotient.mk (KPCuspGenuineMonodromy.flatLineRelation F ζ hζ U
      ((H.atlas U).representative c.1) ((H.atlas U).line c.1).rho)) := by
  letI := KPFiniteAdelicCuspEnds.canonicalAction_continuousConstSMul F
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1)
  let Q := Quotient.mk (KPCuspGenuineMonodromy.flatLineRelation F ζ hζ U
    ((H.atlas U).representative c.1) ((H.atlas U).line c.1).rho)
  let act : Γ → (KPCuspGenuineMonodromy.SymmetricSpace F × Coefficient F ζ hζ U ≃ₜ
      KPCuspGenuineMonodromy.SymmetricSpace F × Coefficient F ζ hζ U) := fun γ =>
    (Homeomorph.smul (γ : KPCuspArithmetic.PGL2 F)).prodCongr
      (phaseTransport F ζ hζ U (((H.atlas U).line c.1).rho γ)).toHomeomorph
  intro V hV
  change IsOpen (Q '' V)
  rw [isOpen_coinduced]
  have hsat : Q ⁻¹' (Q '' V) = ⋃ γ : Γ, act γ '' V := by
    ext z
    constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨γ, hp, hc⟩ := Quotient.exact he
      apply Set.mem_iUnion.mpr
      refine ⟨γ, w, hw, ?_⟩
      apply Prod.ext hp.symm
      apply Subtype.ext
      exact hc.symm
    · intro hz
      obtain ⟨γ,w,hw,he⟩ := Set.mem_iUnion.mp hz
      refine ⟨w,hw,Quotient.sound ⟨γ, ?_, ?_⟩⟩
      · exact (congrArg Prod.fst he).symm
      · exact (congrArg (fun z => (z.2 : ℂ)) he).symm
  change IsOpen (Q ⁻¹' (Q '' V))
  rw [hsat]
  exact isOpen_iUnion (fun γ => (act γ).isOpenMap V hV)

private theorem rawEndLine_openEmbedding (c : Cusp F ζ hζ U R P H) (T : ℝ) :
    IsOpenEmbedding (fun z : (KPCuspCharts.Cross F × Set.Ioi T) × Coefficient F ζ hζ U =>
      (cuspPoint F ζ hζ U R P H c.1 c.2 (z.1.1,z.1.2.val),z.2)) := by
  letI := KPFiniteAdelicCuspEnds.canonicalAction_continuousConstSMul F
  let E := (KPCuspCharts.toArchHomeomorph F
    (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension).trans
      (Homeomorph.smul (((H.atlas U).cuspAtlas c.1).representative c.2))
  have hsub : IsOpenEmbedding (fun z : KPCuspCharts.Cross F × Set.Ioi T => (z.1,z.2.val)) :=
    IsOpenEmbedding.id.prodMap isOpen_Ioi.isOpenEmbedding_subtypeVal
  have he : IsOpenEmbedding (fun z : KPCuspCharts.Cross F × Set.Ioi T =>
      cuspPoint F ζ hζ U R P H c.1 c.2 (z.1,z.2.val)) := by
    exact E.isOpenEmbedding.comp hsub
  exact he.prodMap IsOpenEmbedding.id

theorem endLineToActual_isEmbedding (c : Cusp F ζ hζ U R P H) (T : ℝ) :
    IsEmbedding (endLineToActual F ζ hζ U R P H c T) := by
  let raw := fun z : (KPCuspCharts.Cross F × Set.Ioi T) × Coefficient F ζ hζ U =>
    (cuspPoint F ζ hζ U R P H c.1 c.2 (z.1.1,z.1.2.val),z.2)
  let Q := Quotient.mk (KPCuspGenuineMonodromy.flatLineRelation F ζ hζ U
    ((H.atlas U).representative c.1) ((H.atlas U).line c.1).rho)
  have hraw := rawEndLine_openEmbedding F ζ hζ U R P H c T
  have hcont : Continuous (endLineToActual F ζ hζ U R P H c T) := by
    apply Continuous.quotient_lift
    exact continuous_quotient_mk'.comp hraw.continuous
  have hinj : Function.Injective (endLineToActual F ζ hζ U R P H c T) := by
    intro z z' he
    induction z using Quotient.inductionOn with
    | h w =>
      induction z' using Quotient.inductionOn with
      | h w' =>
        change Q (raw w) = Q (raw w') at he
        have hrel : KPCuspGenuineMonodromy.flatLineRelation F ζ hζ U
            ((H.atlas U).representative c.1) ((H.atlas U).line c.1).rho (raw w) (raw w') :=
          Quotient.exact he
        exact Quotient.sound hrel
  have hopen : IsOpenMap (endLineToActual F ζ hζ U R P H c T) := by
    intro V hV
    have hpre : IsOpen (Quotient.mk (endLineRelation F ζ hζ U R P H c T) ⁻¹' V) :=
      hV.preimage continuous_quotient_mk'
    have he : endLineToActual F ζ hζ U R P H c T '' V =
        Q '' (raw '' (Quotient.mk (endLineRelation F ζ hζ U R P H c T) ⁻¹' V)) := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨v,rfl⟩ := Quotient.exists_rep w
        exact ⟨raw v, ⟨v,hw,rfl⟩,rfl⟩
      · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨Quotient.mk _ v,hv,rfl⟩
    rw [he]
    exact actualLine_quotient_open F ζ hζ U R P H c _ (hraw.isOpenMap _ hpre)
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isEmbedding

structure Properties : Prop where
  positive_dimension : 0 < d F
  dimension_eq : d F = (KPCuspLogShape.dimension F : ℝ)
  compact_transverse : ∀ c : Cusp F ζ hζ U R P H, CompactSpace (Y_c F ζ hζ U R P H c)
  finite_transverse : ∀ c : Cusp F ζ hζ U R P H, IsFiniteMeasure (nu_c F ζ hζ U R P H c)
  positive_transverse : ∀ c : Cusp F ζ hζ U R P H, 0 < nu_c F ζ hζ U R P H c Set.univ
  hermitian_norm : ∀ (c : Cusp F ζ hζ U R P H) (p : KPCuspCharts.Cross F)
      (a : Coefficient F ζ hζ U),
    lineNormSq F ζ hζ U R P H c (Quotient.mk _ (p,a)) = ‖a‖ ^ 2
  section_base : ∀ (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H) t y,
    lineBase F ζ hζ U R P H c (v_c F ζ hζ U R P H f c t y) = y ∧
    lineBase F ζ hζ U R P H c (nabla_t F ζ hζ U R P H f c t y) = y
  core_inclusion : ∀ f : S_U F ζ hζ U R P H,
    j_U F ζ hζ U R P H μG hμG hR realization
      (coreLift F ζ hζ U R P H μG hμG hR realization f) = iota f
  core_energy : ∀ f : S_U F ζ hζ U R P H,
    q_U F ζ hζ U R P H μG hμG hR realization
      (coreLift F ζ hζ U R P H μG hμG hR realization f) =
    KPContActualSectorFriedrichsSynthesis.energy F ζ hζ U R P H μG hμG hR realization
      (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f)

  radial_pullback : ∀ (c : Cusp F ζ hζ U R P H) (T : ℝ),
    ((H.atlas U).cuspAtlas c.1).threshold < T →
      ∃ e : L_c F ζ hζ U R P H c × Set.Ioi T ≃ₜ EndLine F ζ hζ U R P H c T,
        (∀ (p : KPCuspCharts.Cross F) (a : Coefficient F ζ hζ U) (t : Set.Ioi T),
          e (Quotient.mk _ (p,a),t) = Quotient.mk _ ((p,t),a)) ∧
        Topology.IsEmbedding (endLineToActual F ζ hζ U R P H c T)
  base_embedding : ∀ (c : Cusp F ζ hζ U R P H) (T : ℝ),
    ((H.atlas U).cuspAtlas c.1).threshold < T →
    Topology.IsEmbedding (endChart F ζ hζ U R P H c T) ∧
    Set.range (endChart F ζ hζ U R P H c T) = endSet F ζ hζ U R P H c T

  fixed_haar : ∀ (c : Cusp F ζ hζ U R P H) (T : ℝ),
    ((H.atlas U).cuspAtlas c.1).threshold < T →
    Measure.map (endChart F ζ hζ U R P H c T)
      ((nu_c F ζ hζ U R P H c).prod
        (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
          (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)))) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        (endSet F ζ hζ U R P H c T)

  transition : ∀ (f : S_U F ζ hζ U R P H) (c : Cusp F ζ hζ U R P H)
      (g : Stabilizer F ζ hζ U R P H c) (p : KPCuspCharts.Cross F) (t : ℝ),
    let γ := KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
      (((H.atlas U).cuspAtlas c.1).cusp c.2)
      (((H.atlas U).cuspAtlas c.1).representative c.2) g
    coefficient F ζ hζ U R P H f c
      ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction g p) t =
      phaseTransport F ζ hζ U (((H.atlas U).line c.1).rho γ)
        (coefficient F ζ hζ U R P H f c p t) ∧
    radialDerivative F ζ hζ U R P H f c
      ((((H.atlas U).cuspAtlas c.1).geometry c.2).crossAction g p) t =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line c.1).rho γ) : ℂ) *
        radialDerivative F ζ hζ U R P H f c p t

  finite_integrals : ∀ (c : Cusp F ζ hζ U R P H) (T : ℝ),
    ((H.atlas U).cuspAtlas c.1).threshold < T →
    ∀ f : S_U F ζ hζ U R P H,
      scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T →
      (∀ y, IntegrableOn (scalarDensity F ζ hζ U R P H f c y) (Set.Ioi T) volume ∧
        IntegrableOn (gradientDensity F ζ hζ U R P H f c y) (Set.Ioi T) volume) ∧
      Integrable (fun y => ∫ t in Set.Ioi T, scalarDensity F ζ hζ U R P H f c y t ∂volume)
        (nu_c F ζ hζ U R P H c) ∧
      Integrable (fun y => ∫ t in Set.Ioi T, gradientDensity F ζ hζ U R P H f c y t ∂volume)
        (nu_c F ζ hζ U R P H c)

  comparison : ∀ (c : Cusp F ζ hζ U R P H) (T : ℝ),
    ((H.atlas U).cuspAtlas c.1).threshold < T →
    ∀ f : S_U F ζ hζ U R P H,
      scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T →
      Integrable (fun z : Y_c F ζ hζ U R P H c × ℝ =>
        scalarDensity F ζ hζ U R P H f c z.1 z.2)
        ((nu_c F ζ hζ U R P H c).prod (volume.restrict (Set.Ioi T))) ∧
      Integrable (fun z : Y_c F ζ hζ U R P H c × ℝ =>
        gradientDensity F ζ hζ U R P H f c z.1 z.2)
        ((nu_c F ζ hζ U R P H c).prod (volume.restrict (Set.Ioi T))) ∧
      ‖iota f‖ ^ 2 =
        ∫ y, ∫ t in Set.Ioi T, scalarDensity F ζ hζ U R P H f c y t
          ∂volume ∂nu_c F ζ hζ U R P H c ∧
      (d F)⁻¹ * (∫ y, ∫ t in Set.Ioi T, gradientDensity F ζ hζ U R P H f c y t
          ∂volume ∂nu_c F ζ hζ U R P H c) ≤
        q_U F ζ hζ U R P H μG hμG hR realization
          (coreLift F ζ hζ U R P H μG hμG hR realization f)

end DedekindZetaZeroFree.KPContActualCuspRadialFormComparison

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cusp_radial_form_comparison
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (friedrichs : KPContActualSectorTestFriedrichs.Properties F ζ hζ U R P H
      μG hμG hR realization) :
    KPContActualCuspRadialFormComparison.Properties F ζ hζ U R P H μG hμG hR realization := by
  refine
    { positive_dimension :=
        KPContActualCuspRadialFormComparison.positive_dimension_proof F
      dimension_eq :=
        KPContActualCuspRadialFormComparison.dimension_eq_proof F ζ hζ
      compact_transverse := fun c =>
        KPContActualCuspRadialFormComparison.compact_transverse_proof F ζ hζ U R P H c
      finite_transverse := fun c =>
        KPContActualCuspRadialFormComparison.finite_transverse_proof F ζ hζ U R P H c
      positive_transverse := fun c =>
        KPContActualCuspRadialFormComparison.positive_transverse_proof F ζ hζ U R P H c
      hermitian_norm := fun c p a =>
        KPContActualCuspRadialFormComparison.hermitian_norm_proof F ζ hζ U R P H c p a
      section_base := fun f c t y =>
        KPContActualCuspRadialFormComparison.section_base_proof F ζ hζ U R P H f c t y
      core_inclusion := fun f =>
        KPContActualCuspRadialFormComparison.core_inclusion_proof F ζ hζ U R P H μG hμG hR
          realization f
      core_energy := fun f =>
        KPContActualCuspRadialFormComparison.core_energy_proof F ζ hζ U R P H μG hμG hR
          realization f
      radial_pullback := by
        intro c T hT
        refine ⟨KPContActualCuspRadialFormComparison.radialLineHomeomorph F ζ hζ U R P H c T hT,
          fun p a t => rfl,
          KPContActualCuspRadialFormComparison.endLineToActual_isEmbedding F ζ hζ U R P H c T⟩
      base_embedding := fun c T hT =>
        KPContActualCuspRadialFormComparison.base_embedding_proof F ζ hζ U R P H c T hT
      fixed_haar := fun c T hT =>
        KPContActualCuspRadialFormComparison.fixed_haar_proof F ζ hζ U R P H c T hT
      transition := fun f c g p t =>
        ⟨KPContActualCuspRadialFormComparison.transition_coefficient F ζ hζ U R P H f c g p t,
          KPContActualCuspRadialFormComparison.transition_radialDerivative F ζ hζ U R P H f c g p t⟩
      finite_integrals := by
        intro c T hT f hf
        letI := KPContActualCuspRadialFormComparison.finite_transverse_proof F ζ hζ U R P H c
        have hi := KPContActualCuspRadialFormComparison.radialDensities_integrable
          F ζ hζ U R P H realization c T hT f hf
        exact ⟨hi.1, hi.2.1.integral_prod_left, hi.2.2.integral_prod_left⟩
      comparison := by
        intro c T hT f hf
        have hi := KPContActualCuspRadialFormComparison.radialDensities_integrable
          F ζ hζ U R P H realization c T hT f hf
        refine ⟨hi.2.1, hi.2.2,
          KPContActualCuspRadialFormComparison.scalar_radial_norm
            F ζ hζ U R P H realization c T hT f hf, ?_⟩
        exact KPContActualCuspRadialFormComparison.radial_energy_comparison
          F ζ hζ U R P H μG hμG hR realization c T hT f hf }

end DedekindZetaZeroFree

end

end
