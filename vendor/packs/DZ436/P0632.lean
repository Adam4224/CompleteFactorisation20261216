-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0600
public import DZ436.P0572
public import DZ436.P0638
public import DZ436.P0460
public import DZ436.P0523
public import DZ436.P0613
public import DZ436.P0366
public import DZ436.P0609
public import DZ436.P0599
public import DZ436.P0535
public import DZ436.P0624
public import DZ436.P0586
public import DZ436.P0560
public import DZ436.P0545
public import DZ436.P0571
public import DZ436.P0519
public import DZ436.P0626
public import DZ436.P0627
public import DZ436.P0323
public import DZ436.P0607
public import DZ436.P0595
public import DZ436.P0454
public import DZ436.P0394
public import DZ436.P0597

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CompactConvolution.Range
section








noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactConvolution
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming finite_literal_compact_numerator → finite_literal_compact_numerator
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
local instance : IsTopologicalGroup (G F ζ hζ) :=
 (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

def observation {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (q : C(Y,X)) (μ : Measure Y) [IsProbabilityMeasure μ] (h : C(Y,ℂ)) :
    C(X,ℂ) →L[ℂ] ℂ :=
  let l : C(X,ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ k, h k * f (q k) ∂μ
    map_add' := by
      intro f g
      simp only [ContinuousMap.add_apply, mul_add]
      exact integral_add
        ((h.continuous.mul (f.continuous.comp q.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((h.continuous.mul (g.continuous.comp q.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    map_smul' := by
      intro c f
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (h _) c]
      exact integral_const_mul c _ }
  l.mkContinuous ‖h‖ (by
    intro f
    change ‖∫ k, h k * f (q k) ∂μ‖ ≤ ‖h‖ * ‖f‖
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun k => h k * f (q k))
      (Filter.Eventually.of_forall (fun k => by
        rw [norm_mul]
        exact mul_le_mul (h.norm_coe_le_norm k) (f.norm_coe_le_norm (q k))
          (norm_nonneg _) (norm_nonneg _))))

theorem residue_expansion
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (A : TensorActionSource.LiteralResidueFamily hK)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (h : C(K,ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ (n : ℕ) (b : Fin n → Flat F ζ hζ K) (c : Fin n → ℂ),
      ∀ g, (∫ k:K, h k * A.cleared f 0 (g*k.val*a) ∂μ) =
        ∑ i, c i * A.cleared (b i) 0 g := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨n,b,c,hc,hch⟩ :=
    KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ChamberExchange.representative_raw_chamber_expansion
      F ζ hζ K hK μ f a h hh
  refine ⟨n,b,fun i => c i 0,?_⟩
  intro g
  let D : Set (G F ζ hζ) := (fun k:K => g*k.val*a) '' Set.univ
  have hD : IsCompact D := isCompact_univ.image
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let q : C(K,D) := ⟨fun k => ⟨g*k.val*a,⟨k,Set.mem_univ _,rfl⟩⟩,
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _⟩
  let L : C(D,ℂ) →L[ℂ] ℂ := observation q μ h
  obtain ⟨Q,S,T,r,hQ,hQ0,hS,hSc,hr,hball,hT,hclear⟩ :=
    finite_literal_compact_numerator F ζ hζ C R P H D hD K hK f
  have hpin := ResidualOwnedCompactPin.center_eq F ζ hζ K hK A f D hD
    Q S T hQ hQ0 hS hSc r hr hT hclear
  have he : (fun s => L (S s)) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun s => Q s * ∑ i, c i s * A.E (b i) s g) := by
    apply CompactPeriodAnalyticity.UpperPeriodContinuation.chamber_identity_germ
      (CompactPeriodAnalyticity.UpperPeriodContinuation.meromorphicOn_observation L S _ hS)
      (hQ.meromorphicOn.mul (MeromorphicOn.fun_sum
        (fun i _ => (show MeromorphicOn (c i) KPContinuation.spectralDomain from fun s _ => ((hc i).analyticAt s).meromorphicAt).mul ((A.normal (b i) g).meromorphicOn))))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ?_ 0 ?_
    · intro s hs
      change (∫ k:K, h k * S s (q k) ∂μ) = _
      simp_rw [hSc s hs]
      simp_rw [mul_left_comm (h _) (Q s)]
      rw [integral_const_mul]
      change Q s * (∫ k:K, h k * eisenstein F ζ hζ K f s (g*k.val*a) ∂μ) = _
      rw [hch s hs]
      change Q s * (∑ i, c i s * eisenstein F ζ hζ K (b i) s g) =
        Q s * (∑ i, c i s * A.E (b i) s g)
      simp only [A.germ.1 _ s hs]
    · norm_num [KPContinuation.spectralDomain]
  have hall : ∀ᶠ s in 𝓝[≠] (0:ℂ),
      ∀ i, A.cleared (b i) s g = s * A.E (b i) s g := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨O,u,hO,hcon,hOc,hu,hub,hE,hAc,han⟩ := A.germ.2 (b i)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) hu),self_mem_nhdsWithin]
      with s hs hn
    exact congrFun (hAc s hs hn) g
  have hnum : (fun s => L (T s)) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun s => Q s * ∑ i, c i s * A.cleared (b i) s g) := by
    filter_upwards [he,hall,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) hr),self_mem_nhdsWithin]
      with s hes hcs hs hn
    rw [hclear s hs hn, map_smul, smul_eq_mul, hes]
    simp_rw [hcs]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcont : ContinuousAt (fun s => Q s * ∑ i, c i s * A.cleared (b i) s g) 0 := by
    apply (hQ 0 (by norm_num [KPContinuation.spectralDomain])).continuousAt.mul
    have hci (i : Fin n) : ContinuousAt (fun s => c i s * A.cleared (b i) s g) 0 := by
      obtain ⟨O,u,hO,hcon,hOc,hu,hub,hE,hAc,han⟩ := A.germ.2 (b i)
      exact (hc i 0).continuousAt.mul ((han g) 0 (Metric.mem_ball_self hu)).continuousAt
    fun_prop
  have he0 := (((L.analyticAt _).comp (hT 0 (Metric.mem_ball_self hr))).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hcont).mp hnum |>.eq_of_nhds
  simp only [hQ0,one_mul] at he0
  change (∫ k:K, h k * A.cleared f 0 (g*k.val*a) ∂μ) = _
  convert he0 using 1
  change _ = ∫ k:K, h k * T 0 (q k) ∂μ
  exact integral_congr_ae (Filter.Eventually.of_forall (fun k => by change h k * _ = h k * _; rw [hpin]; rfl))

theorem convolution_mem_owned_range
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (A : TensorActionSource.LiteralResidueFamily hK)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ)
    (h : C(K,ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    (fun g => ∫ k:K, h k * A.cleared f 0 (g*k.val*a) ∂μ) ∈ A.residue.range := by
  obtain ⟨n,b,c,he⟩ := residue_expansion F ζ hζ C R P H K hK A μ f a h hh
  refine ⟨∑ i, c i • TensorActionSource.literalZeroProfileEquiv hK
    (b i : TensorActionSource.literalFlatModule K), ?_⟩
  funext g
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    TensorActionSource.LiteralResidueFamily.residue_flat]
  exact (he g).symm

end DedekindZetaZeroFree.FourierContinuation.ResidualCompactConvolution

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FlatApproximationAndPeriods
section










noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualOwnedDensity
open KPLiteralRaw
open KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
local instance : IsTopologicalGroup (G F ζ hζ) :=
 (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

theorem right_automorphic (f : Functions F ζ hζ) (hf : Automorphic F ζ hζ f)
    (a : G F ζ hζ) : Automorphic F ζ hζ (fun g => f (g*a)) := by
  obtain ⟨U,hU⟩ := hf.1.2.2
  obtain ⟨V,hV⟩ := compact_uniform_conjugated_finite_level F ζ hζ {a} isCompact_singleton U
  refine ⟨⟨hf.1.1.comp (continuous_id.mul continuous_const), ?_, V, ?_⟩, ?_, ?_⟩
  · intro g
    exact ArchRegularity.right_translate_arch_slice_smooth F ζ hζ f hf.1 g a
  · intro g b hb
    have hc := hV a (Set.mem_singleton a) b hb
    change f ((g*b)*a) = f (g*a)
    rw [show (g*b)*a = (g*a)*(a⁻¹*b*a) by group, hU _ _ hc]
  · intro γ g
    simpa only [mul_assoc] using hf.2.1 γ (g*a)
  · intro ε g
    simpa only [mul_assoc] using hf.2.2 ε (g*a)

theorem flat_root_approximation
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (A : TensorActionSource.LiteralResidueFamily hK)
    (f : Flat F ζ hζ K) (hf : Automorphic F ζ hζ (A.cleared f 0))
    (a : G F ζ hζ) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : Flat F ζ hζ K, Automorphic F ζ hζ (A.cleared b 0) ∧
      ∀ x : KPAdditiveQuotient F,
        ‖A.cleared b 0 (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x)) -
          A.cleared f 0 (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x)*a)‖ < ε := by
  let φ := fun g => A.cleared f 0 (g*a)
  have hφ := right_automorphic F ζ hζ _ hf a
  obtain ⟨D,hD,hrep⟩ := KPLiteralPeriod.HCCoreDensity.compact_root_evaluation_representatives F ζ hζ
  obtain ⟨μ,hHaar,hProb,h,hh,happrox⟩ := representative_convolution_uniform_approximation
    F ζ hζ K hK.1 φ hφ.1.1 D hD ε hε
  letI : μ.IsHaarMeasure := hHaar
  letI : IsProbabilityMeasure μ := hProb
  obtain ⟨v,hv⟩ := ResidualCompactConvolution.convolution_mem_owned_range
    F ζ hζ C R P H K hK A μ f a h hh
  let b : TensorActionSource.literalFlatModule K := (TensorActionSource.literalZeroProfileEquiv hK).symm v
  have hb : A.cleared (TensorActionSource.asLiteralFlat b) 0 = compactConvolution F ζ hζ K μ h φ := by
    rw [← A.residue_flat b]
    change A.residue ((TensorActionSource.literalZeroProfileEquiv hK)
      ((TensorActionSource.literalZeroProfileEquiv hK).symm v)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hv
  have hauto := (representative_convolution_automorphic_kfinite F ζ hζ K hK.1 μ h hh φ hφ).1
  refine ⟨b, hb ▸ hauto, ?_⟩
  intro x
  obtain ⟨y,hy,heval⟩ := hrep x
  have hbval := heval _ hauto.2.1
  have hφval := heval φ hφ.2.1
  rw [hb,hbval]
  change ‖compactConvolution F ζ hζ K μ h φ y - φ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x))‖ < ε
  rw [hφval]
  exact happrox y hy

theorem exists_flat_period_ne_zero
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (A : TensorActionSource.LiteralResidueFamily hK)
    (f : Flat F ζ hζ K) (hf : Automorphic F ζ hζ (A.cleared f 0))
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure)
    (a : G F ζ hζ) (ha : KPLiteralRaw.period F ζ hζ ψ μ
      (rightAction F ζ hζ a (A.cleared f 0)) ≠ 0) :
    ∃ b : Flat F ζ hζ K, Automorphic F ζ hζ (A.cleared b 0) ∧
      KPLiteralRaw.period F ζ hζ ψ μ (A.cleared b 0) ≠ 0 := by
  obtain ⟨hfinite,hmass,hint,_⟩ :=
    KPLiteralPeriod.haar_fourier_vanishing_forces_root_invariance F ζ hζ ψ hψ μ hμ
      (A.cleared f 0) hf
  let I := {b : Flat F ζ hζ K // Automorphic F ζ hζ (A.cleared b 0)}
  let v : I → KPAdditiveQuotient F → ℂ := fun b x =>
    A.cleared b.val 0 (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x))
  have hv : ∀ b:I, Integrable (fun x => v b x * star (ψ.toAddChar x)) μ := by
    intro b
    have hb := (KPLiteralPeriod.haar_fourier_vanishing_forces_root_invariance
      F ζ hζ ψ hψ μ hμ (A.cleared b.val 0) b.property).2.2.1 (1:G F ζ hζ)
    simpa only [v,mul_one] using hb
  have happrox : ∀ ε:ℝ, 0 < ε → ∃ b:I, ∀ x,
      ‖v b x - A.cleared f 0 (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x)*a)‖ < ε := by
    intro ε hε
    obtain ⟨b,hb,he⟩ := flat_root_approximation F ζ hζ C R P H K hK A f hf a ε hε
    exact ⟨⟨b,hb⟩,he⟩
  obtain ⟨b,hb⟩ := KPLiteralPeriod.nonzero_integral_detected_by_uniform_approximation
    μ hfinite hmass
    (fun x => A.cleared f 0 (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x)*a))
    (fun x => star (ψ.toAddChar x))
    (fun x => by rw [norm_star]; exact ψ.unitary x) (hint a) ha v hv happrox
  exact ⟨b.val,b.property,hb⟩

end DedekindZetaZeroFree.FourierContinuation.ResidualOwnedDensity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Casimir.ArchimedeanInvariantKernel
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualArchSL2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
local notation "ins" => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
open KPMsGreenFlux

theorem casimir_zero_of_arch_invariant (θ : G → ℂ) (hs : RawWordKFinite.NativeSmooth θ)
    (hθ : ∀ k g, θ (ins k * g) = θ g) (g : G) : casimir F ζ hζ θ g = 0 := by
  let f : G → ℂ := fun a => θ (a*g)
  have hd (w : InfinitePlace F) (j : Fin 6) (k : KPSmoothActualFlowData.GInfinity F) :
      rightDerivative F ζ hζ w j f (ins k) = 0 := by
    unfold rightDerivative
    have he : (fun t : ℝ => f (ins k * ins (KPSmoothActualFlowData.flow F (w,j) t))) =
        fun _ : ℝ => θ g := by
      funext t
      change θ ((ins k * ins (KPSmoothActualFlowData.flow F (w,j) t))*g) = θ g
      rw [mul_assoc, hθ, hθ]
    rw [he]
    exact deriv_const _ _
  have hdd (w : InfinitePlace F) (i j : Fin 6) :
      rightDerivative F ζ hζ w i (rightDerivative F ζ hζ w j f) 1 = 0 := by
    unfold rightDerivative
    change deriv (fun t : ℝ => rightDerivative F ζ hζ w j f
      (1 * ins (KPSmoothActualFlowData.flow F (w,i) t))) 0 = 0
    simp only [one_mul, hd]
    exact deriv_const _ _
  have he := ResidualFullGroupTranslation.casimir_right_translate θ hs 1 g
  rw [one_mul] at he
  rw [← he]
  change casimir F ζ hζ f 1 = 0
  simp [casimir, hdd]

end DedekindZetaZeroFree.FourierContinuation.ResidualArchSL2

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Residues.NonzeroFourierCoefficient
section









noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem coreResidue_zero_of_period_zero (x : V)
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure)
    (hp : ∀ g, KPLiteralRaw.period F ζ hζ ψ μ
      (KPLiteralRaw.rightAction F ζ hζ g (coreResidue R P C x)) = 0) :
    coreResidue R P C x = 0 := by
  have hu := coreResidue_upper_invariant_of_period_zero R P C x ψ hψ μ hμ hp
  have hsl := coreResidue_sl2_invariant_of_upper_invariant R P C x hu
  have ha := ResidualArchSL2.arch_invariant_of_sl2_invariant F ζ hζ
    (coreResidue R P C x) hsl
  have hn := (coreResidue_raw_automorphic R P C x).1.2.1
  have hd : 0 < KPCuspLogShape.dimension F := KPCuspLogShape.dimension_pos F
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by decide : 2 < 12) hζ)
  have heig : KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 ≠ 0 := by
    rw [KPContinuation.spectralCoordinate_zero]
    have hdc : ((KPCuspLogShape.dimension F : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    exact div_ne_zero (mul_ne_zero (by norm_num) hdc) (by norm_num)
  funext g
  have hc := ResidualArchSL2.casimir_zero_of_arch_invariant (coreResidue R P C x) hn ha g
  rw [coreResidue_native_eigen R P C x g] at hc
  exact (mul_eq_zero.mp hc).resolve_left heig

theorem exists_coreResidue_period_ne_zero
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure) :
    ∃ (x : V) (g : MomentSources.Group R), KPLiteralRaw.period F ζ hζ ψ μ
      (KPLiteralRaw.rightAction F ζ hζ g (coreResidue R P C x)) ≠ 0 := by
  obtain ⟨x,hx⟩ := CofactorChamber.exists_coreResidue_ne_zero_unconditional R P C
  by_contra h
  push Not at h
  exact hx (coreResidue_zero_of_period_zero R P C x ψ hψ μ hμ (h x))

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FlatFourierDetection
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

include P C in
theorem exists_owned_flat_standard_fourier_ne_zero :
    ∃ b : Flat F ζ hζ (fullProductCompact R),
      Automorphic F ζ hζ ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared b 0) ∧
      MomentSources.fourier R (KPWildKernelUpperBound.quotientHaar F)
        ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared b 0) 1 ≠ 0 := by
  obtain ⟨x,g,hg⟩ := exists_coreResidue_period_ne_zero R P C
    (PrincipalOfKP.standardCharacter F) (PrincipalOfKP.standardCharacter_nontrivial F)
    (KPWildKernelUpperBound.quotientHaar F) inferInstance
  obtain ⟨M,HR,HP,HH,hrest⟩ := core_residue_hilbert_orthogonal_centers R P C x
  have hauto : Automorphic F ζ hζ
      ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared
        (asLiteralFlat (coreFlatInsertion R P C x)) 0) := by
    rw [← coreResidue_eq_owned_cleared R P C x]
    exact coreResidue_raw_automorphic R P C x
  rw [coreResidue_eq_owned_cleared R P C x] at hg
  obtain ⟨b,hb,hne⟩ := ResidualOwnedDensity.exists_flat_period_ne_zero F ζ hζ M HR HP HH
    (fullProductCompact R) (full_product_compact_iwasawa R)
    (ownedLiteralResidueFamily (full_product_compact_iwasawa R))
    (asLiteralFlat (coreFlatInsertion R P C x)) hauto
    (PrincipalOfKP.standardCharacter F) (PrincipalOfKP.standardCharacter_nontrivial F)
    (KPWildKernelUpperBound.quotientHaar F) inferInstance g hg
  refine ⟨b,hb,?_⟩
  have hp : KPLiteralRaw.period F ζ hζ (PrincipalOfKP.standardCharacter F)
      (KPWildKernelUpperBound.quotientHaar F)
      ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared b 0) =
      MomentSources.fourier R (KPWildKernelUpperBound.quotientHaar F)
      ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared b 0) 1 := by
    unfold KPLiteralRaw.period MomentSources.fourier
    simp only [mul_one]
    rfl
  exact hp ▸ hne

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FourierPeriods
section








noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
variable (N : MomentSources.TraceHaarTransport R)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "W" => MomentSources.actualLocal R (actualImageData R P C μ hμ)
local notation "V" => RestrictedTensorSimple.Core W (actualReference R P C μ hμ) (bad R.A P C)
local notation "dq" => KPWildKernelUpperBound.quotientHaar F
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem actualCoreResidue_automorphic (x : V) :
    Automorphic F ζ hζ (actualCoreResidue R P C μ hμ N x) := by
  have hm : actualCoreResidue R P C μ hμ N x ∈ (coreResidue R P C).range := by
    rw [← actualCoreResidue_range_eq R P C μ hμ N]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hm
  rw [← hy]
  exact coreResidue_raw_automorphic R P C y

theorem actualCoreResidue_period_integrable (x : V) (g : MomentSources.Group R) :
    Integrable (fun q : KPAdditiveQuotient F => actualCoreResidue R P C μ hμ N x
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g) *
      star (adelicTraceQuotientCharacter F q : ℂ)) dq := by
  exact (KPLiteralPeriod.haar_fourier_vanishing_forces_root_invariance F ζ hζ
    (PrincipalOfKP.standardCharacter F) (PrincipalOfKP.standardCharacter_nontrivial F)
    dq inferInstance _ (actualCoreResidue_automorphic R P C μ hμ N x)).2.2.1 g

def actualCoreFourier (g : MomentSources.Group R) : V →ₗ[ℂ] ℂ where
  toFun x := MomentSources.fourier R dq (actualCoreResidue R P C μ hμ N x) g
  map_add' x y := by
    simp only [MomentSources.fourier,map_add,Pi.add_apply,add_mul]
    exact integral_add (actualCoreResidue_period_integrable R P C μ hμ N x g)
      (actualCoreResidue_period_integrable R P C μ hμ N y g)
  map_smul' c x := by
    simp only [MomentSources.fourier,map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact integral_const_mul c _

@[simp] theorem actualCoreFourier_apply (g : MomentSources.Group R) (x : V) :
    actualCoreFourier R P C μ hμ N g x = MomentSources.fourier R dq
      (actualCoreResidue R P C μ hμ N x) g := rfl

theorem actualCore_fourier_left_root (x : V) (a : KPAdeles F) (g : MomentSources.Group R) :
    actualCoreFourier R P C μ hμ N
      (KPGlobalTorusFunctionData.N F ζ hζ a*g) x =
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk a) : ℂ) *
        actualCoreFourier R P C μ hμ N g x := by
  apply ExteriorWhittakerValues.StoredWhittaker.fourier_left_root R dq _ ?_ a g
    (actualCoreResidue_period_integrable R P C μ hμ N x g)
  intro t g
  rw [← KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact (actualCoreResidue_automorphic R P C μ hμ N x).2.1 _ _

theorem actual_upper_local_injection (q : KPFinitePlace F) (z : q.adicCompletion F) :
    KPGlobalTorusFunctionData.N F ζ hζ (KPRationalAdelicSplitting.localAdele F (Sum.inr q) z) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q)
          (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) z)) := by
  unfold KPGlobalTorusFunctionData.N KPAdelicCoverRestrictedProduct.localInjection
  congr 1
  change KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _ =
    KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _
  congr 1
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inl p =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inl p) 0 =
      RestrictedProduct.mulSingle _ (Sum.inr q) _ (Sum.inl p)
    simp
  | inr p =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p)
      (RestrictedProduct.single (fun w : KPFinitePlace F => w.adicCompletionIntegers F) q z p) =
      RestrictedProduct.mulSingle _ (Sum.inr q) _ (Sum.inr p)
    by_cases hp : p = q
    · subst p; simp
    · simp [hp,Ne.symm hp]

theorem actualCoreFourier_stage_finite (t : RestrictedTensorSimple.Level (bad R.A P C))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (x : ∀ j:t.val, W j.val) :
    actualCoreFourier R P C μ hμ N 1
      (RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ) (bad R.A P C) t
        (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
          (KPRankOneShellRepair.actualCanonicalImageRepresentation F ζ hζ q
            (actualImageData R P C μ hμ q).inducing
            (actualImageData R P C μ hμ q).inducing.polarization (μ q) (hμ q)
            (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) a) (x ⟨Sum.inr q,hq⟩))))) =
    actualCoreFourier R P C μ hμ N
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a))
      (RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ) (bad R.A P C) t
        (PiTensorProduct.tprod ℂ x)) := by
  unfold actualCoreFourier MomentSources.fourier
  simp only [LinearMap.coe_mk,AddHom.coe_mk,mul_one]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [actualCoreResidue_update_finite]

theorem actualCoreFourier_stage_upper (t : RestrictedTensorSimple.Level (bad R.A P C))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (z : q.adicCompletion F) (x : ∀ j:t.val, W j.val) :
    actualCoreFourier R P C μ hμ N 1
      (RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ) (bad R.A P C) t
        (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
          (KPRankOneShellRepair.actualCanonicalImageRepresentation F ζ hζ q
            (actualImageData R P C μ hμ q).inducing
            (actualImageData R P C μ hμ q).inducing.polarization (μ q) (hμ q)
            (KPPGLLocalCover.N F ζ hζ (Sum.inr q) z) (x ⟨Sum.inr q,hq⟩))))) =
    (adelicTraceQuotientCharacter F (QuotientAddGroup.mk
      (KPRationalAdelicSplitting.localAdele F (Sum.inr q) z)) : ℂ) *
    actualCoreFourier R P C μ hμ N 1
      (RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ) (bad R.A P C) t
        (PiTensorProduct.tprod ℂ x)) := by
  have he := actualCoreFourier_stage_finite R P C μ hμ N t q hq
    (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) z) x
  rw [← actual_upper_local_injection R q z] at he
  have hr := actualCore_fourier_left_root R P C μ hμ N
    (RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ) (bad R.A P C) t
      (PiTensorProduct.tprod ℂ x)) (KPRationalAdelicSplitting.localAdele F (Sum.inr q) z) 1
  rw [mul_one] at hr
  exact he.trans hr

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RangeAndFourierNonvanishing
section








noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages TensorActionSource ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

theorem coreZeroProfile_surjective : Function.Surjective (coreZeroProfile R P C) := by
  intro v
  obtain ⟨b,hb⟩ := v.property
  obtain ⟨x,hx⟩ := CurrentGlobalSource.quotientCoreEvaluator_source_range R.A P C
    (fullProductCompact R) (full_product_compact_iwasawa R) (asLiteralFlat b)
  refine ⟨x,Subtype.ext ?_⟩
  rw [coreZeroProfile_val,hx]
  exact hb

theorem exists_coreResidue_standard_fourier_one_ne_zero :
    ∃ x : V, MomentSources.fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C x) 1 ≠ 0 := by
  obtain ⟨b,ha,hb⟩ := exists_owned_flat_standard_fourier_ne_zero R P C
  obtain ⟨x,hx⟩ := coreZeroProfile_surjective R P C
    (literalZeroProfileEquiv (full_product_compact_iwasawa R) (b : literalFlatModule (fullProductCompact R)))
  have he : coreResidue R P C x =
      (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared b 0 := by
    change (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).residue
      (coreZeroProfile R P C x) = _
    rw [hx,LiteralResidueFamily.residue_flat]
  exact ⟨x,he.symm ▸ hb⟩

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
variable (N : MomentSources.TraceHaarTransport R)

theorem exists_actualCoreFourier_one_ne_zero :
    ∃ x, actualCoreFourier R P C μ hμ N 1 x ≠ 0 := by
  obtain ⟨y,hy⟩ := exists_coreResidue_standard_fourier_one_ne_zero R P C
  refine ⟨actualCoreEquiv R P C μ hμ (finiteCoreQuotient R P C μ hμ y),?_⟩
  rw [actualCoreFourier_apply,actualCoreResidue_quotient]
  exact hy
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Convolution.ProjectedNumerator
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NativeProjectedNumerator
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming finite_literal_compact_numerator → finite_literal_compact_numerator

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

section Integration
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]

 def weightedOrbitFunctional (q : C(X, Y))
    (μ : Measure X) [IsFiniteMeasure μ] (h : C(X, ℂ)) :
    C(Y, ℂ) →L[ℂ] ℂ := by
  let l : C(Y, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ x, h x * v (q x) ∂μ
      map_add' := by
        intro v w
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add
          ((h * v.comp q).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((h * w.comp q).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro z v
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (h _) z]
        exact integral_const_mul z _ }
  refine l.mkContinuous (μ.real Set.univ * ‖h‖) ?_
  intro v
  change ‖∫ x, h x * v (q x) ∂μ‖ ≤ (μ.real Set.univ * ‖h‖) * ‖v‖
  calc
    _ ≤ (‖h‖ * ‖v‖) * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (h.norm_coe_le_norm x) (v.norm_coe_le_norm (q x))
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

 theorem weightedOrbitFunctional_apply (q : C(X, Y))
    (μ : Measure X) [IsFiniteMeasure μ] (h : C(X, ℂ)) (v : C(Y, ℂ)) :
    weightedOrbitFunctional q μ h v = ∫ x, h x * v (q x) ∂μ := rfl

 theorem meromorphic_comp_functional (L : C(Y, ℂ) →L[ℂ] ℂ)
    {S : ℂ → C(Y, ℂ)} {O : Set ℂ} (hS : MeromorphicOn S O) :
    MeromorphicOn (fun s => L (S s)) O := by
  intro s hs
  obtain ⟨n, hn⟩ := hS s hs
  refine ⟨n, ?_⟩
  simpa only [Function.comp_def, map_smul] using (L.analyticAt _).comp hn
end Integration

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NativeProjectedNumerator

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CompactProjectionPreimages
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming projected_family_finite_flat_expansion → projected_family_finite_flat_expansion
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ProjectedChamberComparison renaming finite_flat_projected_chamber → finite_flat_projected_chamber
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NativeProjectedNumerator renaming weightedOrbitFunctional → weightedOrbitFunctional
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NativeProjectedNumerator renaming weightedOrbitFunctional_apply → weightedOrbitFunctional_apply
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NativeProjectedNumerator renaming meromorphic_comp_functional → meromorphic_comp_functional
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming finite_literal_compact_numerator → finite_literal_compact_numerator
open _root_.DedekindZetaZeroFree.RootDerivatives renaming chamber_germ_unique → chamber_germ_unique
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 theorem projected_flat_residue {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (Cf : FlatScalarResidue F ζ hζ f) (a : G F ζ hζ)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : C(K, ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ (v : Flat F ζ hζ K) (Cv : FlatScalarResidue F ζ hζ v),
      ∀ g, Cv.numerator 0 g = ∫ k : K, h k * Cf.numerator 0 (g * k.val * a) ∂μ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨n,b,c,hc,he⟩ := projected_family_finite_flat_expansion F ζ hζ K hK μ f a h hh
  let C := fun j => Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK (b j))
  let v := FiniteWhittakerProjectors.FlatFiniteSum.sum F ζ hζ Finset.univ (fun j => c j 0) b
  let Cv := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK v)
  refine ⟨v,Cv,?_⟩
  intro g
  rw [flat_sum_residue hK Finset.univ (fun j => c j 0) b Cv C]
  let orbit : K → G F ζ hζ := fun k => g * k.val * a
  have ho : Continuous orbit := (continuous_const.mul continuous_subtype_val).mul continuous_const
  let D : Set (G F ζ hζ) := Set.range orbit
  have hD : IsCompact D := isCompact_range ho
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let q : C(K,D) := ⟨fun k => ⟨orbit k,⟨k,rfl⟩⟩,ho.subtype_mk _⟩
  letI : T2Space (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨M,_⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨R,_,_,P,⟨H⟩⟩ := kp_ms_fixed_haar_disintegration F ζ hζ
    (Measure.haar : Measure (G F ζ hζ)) inferInstance
  obtain ⟨Q,A,B,r,hQ,hQ0,hAm,hAc,hr,hball,hBa,hclear⟩ :=
    finite_literal_compact_numerator F ζ hζ M R P H D hD K hK f
  have hz : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have hpin (x : D) : B 0 x = Cf.numerator 0 x.val := by
    have hg := chamber_germ_unique (fun s => A s x) (fun s => Q s * Cf.E s x.val)
      (meromorphic_comp_functional (ContinuousMap.evalCLM ℂ x) hAm)
      (hQ.meromorphicOn.mul (Cf.meromorphic x.val))
      (fun s hs => by rw [hAc s hs,Cf.chamber s hs])
    have hn : (fun s => B s x) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => Q s * Cf.numerator s x.val) := by
      filter_upwards [hg,Cf.clears x.val,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin]
        with s hg hc hs hn
      rw [hclear s hs hn]
      change s * A s x = _
      rw [hg,hc]; ring
    have hb := ((ContinuousMap.evalCLM ℂ x).analyticAt _).comp (hBa 0 (Metric.mem_ball_self hr))
    have hcf := (hQ 0 hz).continuousAt.mul ((Cf.analytic x.val 0 (Metric.mem_ball_self Cf.radius_pos)).continuousAt)
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, Pi.mul_apply, hQ0,one_mul] using ((hb.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcf).mp hn).eq_of_nhds
  let W := weightedOrbitFunctional q μ h
  have hWc (s : ℂ) (hs : (1/3 : ℝ) < s.re) : W (A s) =
      Q s * ∑ j, c j s * (C j).E s g := by
    rw [weightedOrbitFunctional_apply]
    have hp : (fun k : K => h k * A s (q k)) =
        fun k : K => Q s * (h k * eisenstein F ζ hζ K f s (g * k.val * a)) := by
      funext k; rw [hAc s hs]; change h k * (Q s * eisenstein F ζ hζ K f s (g * k.val * a)) = _; ring
    rw [hp,integral_const_mul,finite_flat_projected_chamber F ζ hζ K hK μ f a h n b c he s hs g]
    simp_rw [(C _).chamber s hs]
  have hg := chamber_germ_unique (fun s => W (A s))
    (fun s => Q s * ∑ j, c j s * (C j).E s g)
    (meromorphic_comp_functional W hAm)
    (hQ.meromorphicOn.mul (MeromorphicOn.fun_sum (fun j _ =>
      ((hc j).mono (Set.subset_univ _)).meromorphicOn.mul ((C j).meromorphic g)))) hWc
  have hn : (fun s => W (B s)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => Q s * ∑ j, c j s * (C j).numerator s g) := by
    have hall := Filter.eventually_all.mpr (fun j => (C j).clears g)
    filter_upwards [hg,hall,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin]
      with s hg hcs hs hn
    rw [hclear s hs hn,map_smul]
    change s * W (A s) = _
    rw [hg]
    simp_rw [hcs]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hBc := (W.analyticAt _).comp (hBa 0 (Metric.mem_ball_self hr))
  have hCc : ContinuousAt (fun s => Q s * ∑ j, c j s * (C j).numerator s g) 0 := by
    apply (hQ 0 hz).continuousAt.mul
    apply tendsto_finsetSum
    intro j _
    exact (hc j 0 (Set.mem_univ _)).continuousAt.mul
      ((C j).analytic g 0 (Metric.mem_ball_self (C j).radius_pos)).continuousAt
  have hp := ((hBc.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hCc).mp hn).eq_of_nhds
  simp only [hQ0,one_mul] at hp
  rw [← hp]
  change weightedOrbitFunctional q μ h (B 0) = _
  rw [weightedOrbitFunctional_apply]
  apply integral_congr_ae
  filter_upwards [] with k
  rw [hpin]
  rfl

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CompactFiniteRange
section









noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ExactStageGeneration renaming compactConvolution_mem_typeStage → compactConvolution_mem_typeStage
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.FlatFiniteSum renaming smooth_smul → smooth_smul
open KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 def flatResidueRange (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) :
    Submodule ℂ (Functions F ζ hζ) where
  carrier := {u | ∃ (f : Flat F ζ hζ K) (C : FlatScalarResidue F ζ hζ f), C.numerator 0 = u}
  zero_mem' := by
    let f := FiniteWhittakerProjectors.FlatFiniteSum.zero F ζ hζ K
    let C := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK f)
    refine ⟨f,C,?_⟩
    exact C.zero_of_zero_section hK rfl
  add_mem' := by
    rintro u v ⟨f,C,rfl⟩ ⟨h,D,rfl⟩
    let b : Bool → Flat F ζ hζ K := fun j => if j then h else f
    let c : ∀ j, FlatScalarResidue F ζ hζ (b j) := fun j => by cases j; exact C; exact D
    let z := FiniteWhittakerProjectors.FlatFiniteSum.sum F ζ hζ Finset.univ (fun _ => 1) b
    let E := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK z)
    refine ⟨z,E,?_⟩
    ext g
    rw [flat_sum_residue hK Finset.univ (fun _ => 1) b E c]
    simp only [Fintype.sum_bool,one_mul,Pi.add_apply]
    change D.numerator 0 g + C.numerator 0 g = _
    exact add_comm _ _
  smul_mem' := by
    rintro a u ⟨f,C,rfl⟩
    let b : Unit → Flat F ζ hζ K := fun _ => f
    let z := FiniteWhittakerProjectors.FlatFiniteSum.sum F ζ hζ Finset.univ (fun _ => a) b
    let E := Classical.choice (flatScalarResidue_nonempty F ζ hζ K hK z)
    refine ⟨z,E,?_⟩
    ext g
    rw [flat_sum_residue hK Finset.univ (fun _ => a) b E (fun _ => C)]
    simp

 def translatedFlatResidueSpan (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) :
    Submodule ℂ (Functions F ζ hζ) := Submodule.span ℂ
      {u | ∃ (f : Flat F ζ hζ K) (C : FlatScalarResidue F ζ hζ f) (a : G F ζ hζ),
        u = rightAction F ζ hζ a (C.numerator 0)}

 theorem projected_span_in_range {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : C(K,ℂ)) (hh : h ∈ TauCeti.representativeSubmodule ℂ K)
    (u : Functions F ζ hζ) (hu : u ∈ translatedFlatResidueSpan F ζ hζ K hK)
    (hreg : ∀ (f : Flat F ζ hζ K) (C : FlatScalarResidue F ζ hζ f), Continuous (C.numerator 0)) :
    compactConvolution F ζ hζ K μ h u ∈ flatResidueRange F ζ hζ K hK := by
  letI : IsTopologicalGroup (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  have hc : ∀ u ∈ translatedFlatResidueSpan F ζ hζ K hK, Continuous u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨f,C,a,rfl⟩ := hu; exact (hreg f C).comp (continuous_mul_const a)
    | zero => exact continuous_const
    | add _ _ _ _ ih ih' => exact ih.add ih'
    | smul c _ _ ih => exact continuous_const.smul ih
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f,C,a,rfl⟩ := hu
    obtain ⟨v,D,he⟩ := projected_flat_residue F ζ hζ hK f C a μ h hh
    exact ⟨v,D,funext he⟩
  | zero =>
    have hz : compactConvolution F ζ hζ K μ h (0 : Functions F ζ hζ) = 0 := by ext g; simp [compactConvolution]
    rw [hz]; exact Submodule.zero_mem _
  | add u v hu hv ih ih' =>
    have he : compactConvolution F ζ hζ K μ h (u+v) =
        compactConvolution F ζ hζ K μ h u + compactConvolution F ζ hζ K μ h v := by
      ext g
      simp only [compactConvolution,Pi.add_apply,mul_add]
      exact integral_add
        ((h.continuous.mul ((hc u hu).comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((h.continuous.mul ((hc v hv).comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [he]; exact Submodule.add_mem _ ih ih'
  | smul c u hu ih =>
    have he : compactConvolution F ζ hζ K μ h (c • u) = c • compactConvolution F ζ hζ K μ h u := by
      ext g
      simp only [compactConvolution,Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (h _) c]
      exact integral_const_mul c _
    rw [he]; exact Submodule.smul_mem _ c ih

 theorem kfinite_mem_flat_range {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (u : Functions F ζ hζ)
    (hu : u ∈ translatedFlatResidueSpan F ζ hζ K hK) (huc : Continuous u)
    (hk : KFinite F ζ hζ K u)
    (hreg : ∀ (f : Flat F ζ hζ K) (C : FlatScalarResidue F ζ hζ f), Continuous (C.numerator 0)) :
    u ∈ flatResidueRange F ζ hζ K hK := by
  obtain ⟨T,hT,huT,ht⟩ := hk
  letI := hT
  let τ : KPGlobalEisensteinData.CompactTypeStage ((rightAction F ζ hζ).comp K.subtype) :=
    ⟨T,inferInstance,ht⟩
  let W := T ⊓ flatResidueRange F ζ hζ K hK
  have hW : IsClosed (W : Set (Functions F ζ hζ)) :=
    KPLiteralTensor.KernelAndHCRange.CoreGeneration.finite_stage_intersection_closed T T _ le_rfl
  have hcl : u ∈ closure (W : Set (Functions F ζ hζ)) := by
    apply mem_closure_iff.mpr
    intro O hO huO
    obtain ⟨I,v,hv,hsub⟩ := isOpen_pi_iff.mp hO u huO
    have hballs : ∀ j : I, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (u j.val) ε ⊆ v j.val := by
      intro j
      exact Metric.isOpen_iff.mp (hv j.val j.property).1 (u j.val) (hv j.val j.property).2
    choose ε hε hball using hballs
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ j : I, δ < ε j := by
      apply Filter.Eventually.and self_mem_nhdsWithin
      apply Filter.eventually_all.mpr
      intro j
      exact nhdsWithin_le_nhds (Iio_mem_nhds (hε j))
    obtain ⟨δ,hδ,hδsmall⟩ := hsmall.exists
    obtain ⟨μ,hμ,hμp,h,hh,happrox⟩ := representative_convolution_uniform_approximation
      F ζ hζ K hK.1 u huc (I : Set _) I.finite_toSet.isCompact δ hδ
    letI := hμ
    letI := hμp
    let z := compactConvolution F ζ hζ K μ h u
    refine ⟨z,hsub ?_,?_⟩
    · intro j hj
      apply hball ⟨j,hj⟩
      rw [Metric.mem_ball,dist_eq_norm]
      exact (happrox j hj).trans (hδsmall ⟨j,hj⟩)
    · exact ⟨compactConvolution_mem_typeStage F ζ hζ K hK.1 μ τ u huc huT h,
        projected_span_in_range F ζ hζ hK μ h hh u hu hreg⟩
  exact (hW.closure_eq ▸ hcl).2

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.HarishChandraHeckePreimages
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
open KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.RootDerivatives renaming chamber_germ_unique → chamber_germ_unique
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

 theorem flatScalarResidue_smooth {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (Cf : FlatScalarResidue F ζ hζ f) : Smooth F ζ hζ (Cf.numerator 0) := by
  letI : T2Space (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨M,_⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨μ,_,_,P,⟨H⟩⟩ := kp_ms_fixed_haar_disintegration F ζ hζ
    (Measure.haar : Measure (G F ζ hζ)) inferInstance
  obtain ⟨q,A,N,r,hq,hq0,hAs,hAm,hAc,hr,hball,hNs,hNa,hclear⟩ :=
    literal_allWord_numerator F ζ hζ M μ P H K hK f
  have he : N 0 = Cf.numerator 0 := by
    ext g
    have hg := chamber_germ_unique (fun s => A s g) (fun s => q s * Cf.E s g)
      (by simpa only [actualRightWord] using hAm [] g)
      (hq.meromorphicOn.mul (Cf.meromorphic g))
      (fun s hs => by rw [hAc s hs g,Cf.chamber s hs g])
    have hn : (fun s => N s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => q s * Cf.numerator s g) := by
      filter_upwards [hg,Cf.clears g,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin]
        with s hg hc hs hn
      rw [hclear s hs hn]
      change s * A s g = _
      rw [hg,hc]; ring
    have hz : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
    have hNc : ContinuousAt (fun s => N s g) 0 := by
      simpa only [actualRightWord] using (hNa [] g 0 (Metric.mem_ball_self hr)).continuousAt
    have hCc := (hq 0 hz).continuousAt.mul ((Cf.analytic g 0 (Metric.mem_ball_self Cf.radius_pos)).continuousAt)
    simpa only [Pi.mul_apply,hq0,one_mul] using ((hNc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hCc).mp hn).eq_of_nhds
  rw [← he]
  exact hNs 0

variable {F ζ hζ}
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
open MomentSources

private theorem actualRightWord_eq_adelic (w : List (Fin (groupDimension F)))
    (f : Functions R) : actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w f =
      AdelicRightLieWords.actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [KPContActualSphericalRightFieldIdentification.actualRightWord, AdelicRightLieWords.actualRightWord]
    rw [ih]
    rfl

 theorem hcHeckeSpan_native_ancestry {Q : AdmissibleFlatSources R} (T : Realization R Q) :
    hcHeckeSpan T ≤ translatedFlatResidueSpan F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K
      (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12) := by
  apply Submodule.span_le.mpr
  rintro u ⟨v,a,w,rfl⟩
  obtain ⟨f,C,hf0,hf,hC⟩ := native_word_flat_residue F R.A.zeta12 R.A.primitive_zeta12 Q.iwasawa
    (Q.flat v) (realizationScalarResidue T v) w
  apply Submodule.subset_span
  refine ⟨f,C,a,?_⟩
  rw [hC]
  simpa only [actualRightWord_eq_adelic R, realizationScalarResidue,
    MomentSources.Realization.theta]

 theorem hcHecke_kfinite_flat_preimage {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (u : MomentSources.Functions R) (hu : u ∈ hcHeckeSpan T) (hc : Continuous u)
    (hk : KFinite F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K u) :
    ∃ (f : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
      (C : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 f), C.numerator 0 = u := by
  exact kfinite_mem_flat_range F R.A.zeta12 R.A.primitive_zeta12
    (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12)
    u (hcHeckeSpan_native_ancestry R T hu) hc hk
    (fun f C => (flatScalarResidue_smooth F R.A.zeta12 R.A.primitive_zeta12
      (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12) f C).1)

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CompactPeriodLaurentGerms
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def archDiagonal (w : InfinitePlace F) (z : w.Completionˣ) : Group R :=
  KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
    (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z)

def weylWeight (w : InfinitePlace F) (z : w.Completionˣ) (s : ℂ) : ℂ :=
  KPGlobalExceptionalParameter.realLogPower (‖(z : w.Completion)‖ ^ 2) (1 / 3 - s)

def incoming (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient) (s : ℂ) (g : Group R) : ℂ :=
  (C.sources.flat v).val s g

def clearedPeriod (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient) (s : ℂ) (g : Group R) : ℂ :=
  upper R C.sources.dq (C.realization.cleared v s) g

def chamberPeriod (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient) (s : ℂ) (g : Group R) : ℂ :=
  upper R C.sources.dq
    (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 C.sources.K (C.sources.flat v) s) g

theorem residue_integrable (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient) (g : Group R) :
    Integrable (fun q => C.realization.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq := by
  have hp : Continuous (fun q : KPAdditiveQuotient F => (adelicTraceQuotientCharacter F q : ℂ)) :=
    continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)
  have hi := (C.factorization.period_integrable v g).mul_bdd hp.aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall (fun q => by simp))
  apply hi.congr
  filter_upwards [] with q
  rw [mul_assoc]
  have hunit : star (adelicTraceQuotientCharacter F q : ℂ) *
      (adelicTraceQuotientCharacter F q : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
    simp
  rw [hunit, mul_one]

theorem selected_compact_period_germ (C : JointForwardIdentitySources R N) :
    (∀ v s, s ∈ Metric.ball (0 : ℂ) C.realization.radius → ∀ g,
      Integrable (fun q => C.realization.cleared v s
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq) ∧
    (∀ v g, ContinuousAt (fun s => clearedPeriod C v s g) 0) := by
  constructor
  · intro v s hs g
    exact DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod.cleared_integrable C.realization v s hs g
  · intro v g
    exact DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod.upper_cleared_continuousAt_zero C.realization v g

end DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.UpperPeriodLocalContinuation
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity
open MomentSources
open ThetaExpansion.ChamberPeriods
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem selected_chamber_period_integrable (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    Integrable (fun q => KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
      C.sources.K (C.sources.flat v) s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq :=
  Chamber.upper_integrable F R.A.zeta12 R.A.primitive_zeta12 C.sources.K C.sources.iwasawa
    (C.sources.flat v) C.sources.dq C.sources.quotientHaar s hs g

end DedekindZetaZeroFree.CompactPeriodAnalyticity

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity
open MomentSources
open ThetaExpansion.ChamberPeriods
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem selected_chamber_period_analytic (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (g : Group R) : AnalyticOnNhd ℂ (fun s => chamberPeriod C v s g)
      {s : ℂ | (1 / 3 : ℝ) < s.re} :=
  Chamber.upper_analyticOnNhd C.sources v g

theorem selected_cleared_period_analytic (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (g : Group R) : AnalyticOnNhd ℂ (fun s => clearedPeriod C v s g)
      (Metric.ball (0 : ℂ) C.realization.radius) :=
  CompactPeriod.upper_cleared_analyticOnNhd C.realization v g

end DedekindZetaZeroFree.CompactPeriodAnalyticity

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.UpperOrbitContinuation
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation
open MomentSources ThetaExpansion.ChamberPeriods
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent renaming extension_of_compact_period → extension_of_compact_period
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming upper_fiber_eq → upper_fiber_eq
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming compact_additive_representatives → compact_additive_representatives

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem period_of_representative_source (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (g : Group R) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (q : C(X, KPAdditiveQuotient F)) (hq : Function.Surjective q)
    (L : C(X, ℂ) →L[ℂ] ℂ)
    (hL : ∀ f : C(KPAdditiveQuotient F, ℂ), L (f.comp q) = ∫ y, f y ∂C.sources.dq)
    (Q : ℂ → ℂ) (J : ℂ → C(X, ℂ))
    (hQ : AnalyticOnNhd ℂ Q KPContinuation.spectralDomain) (hQ0 : Q 0 = 1)
    (hJ : MeromorphicOn J KPContinuation.spectralDomain)
    (hch : ∀ s, (1 / 3 : ℝ) < s.re → ∀ x,
      J s x = Q s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        C.sources.K (C.sources.flat v) s
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (q x)) * g)) :
    ∃ I : ℂ → ℂ, MeromorphicOn I KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → I s = chamberPeriod C v s g) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) C.realization.radius, s ≠ 0 →
        clearedPeriod C v s g = s * I s := by
  letI : IsProbabilityMeasure C.sources.dq := ⟨C.sources.probability⟩
  let Ω := KPContinuation.spectralDomain
  let B := Metric.ball (0 : ℂ) C.realization.radius
  have h0 : (0 : ℂ) ∈ Ω := by norm_num [Ω, KPContinuation.spectralDomain]
  let K : ℂ → C(X, ℂ) := fun s =>
    (localMeromorphicIntegrand C.realization v s g).comp q
  have hK : MeromorphicOn K B := by
    intro z hz
    obtain ⟨n, hn⟩ := localMeromorphicIntegrand_meromorphic C.realization v g z hz
    refine ⟨n, ?_⟩
    exact ((ContinuousMap.compCLM ℂ ℂ q).analyticAt _).comp hn
  have hJK : J =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => Q s • K s) := by
    apply compact_meromorphic_germ_of_evaluation_germs (hJ 0 h0)
      ((hQ 0 h0).meromorphicAt.smul (hK 0 (Metric.mem_ball_self C.realization.radius_pos)))
    intro x
    let a := KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (q x)) * g
    have hjx : MeromorphicOn (fun s => J s x) Ω := by
      intro z hz
      obtain ⟨n, hn⟩ := hJ z hz
      refine ⟨n, ?_⟩
      simpa only [Function.comp_def, map_smul, ContinuousMap.evalCLM_apply] using
        ((ContinuousMap.evalCLM ℂ x).analyticAt _).comp hn
    have he := chamber_identity_germ hjx
      (hQ.meromorphicOn.mul (C.realization.meromorphic v a))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain
      (by
        intro s hs
        change J s x = Q s * C.realization.E v s a
        rw [hch s hs, C.realization.chamber v s hs]) 0 h0
    filter_upwards [he, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) C.realization.radius_pos), self_mem_nhdsWithin]
      with s hs hb hn
    change J s x = Q s * localMeromorphicIntegrand C.realization v s g (q x)
    rw [localMeromorphicIntegrand_apply C.realization v s hb hn]
    exact hs
  let A : ℂ → ℂ := fun s => L (J s) / Q s
  have hA : MeromorphicOn A Ω :=
    (meromorphicOn_observation L J Ω hJ).div hQ.meromorphicOn
  let I := toMeromorphicNFOn A Ω
  have hnear : A =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => CompactPeriod.localPeriod C.realization v s g) := by
    have hQne : ∀ᶠ s in 𝓝 (0 : ℂ), Q s ≠ 0 :=
      (hQ 0 h0).continuousAt.eventually_ne (by rw [hQ0]; exact one_ne_zero)
    filter_upwards [hJK, nhdsWithin_le_nhds hQne, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) C.realization.radius_pos)] with s hs hn hb
    dsimp [A]
    rw [hs, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hn, hL]
    change (∫ y, localMeromorphicIntegrand C.realization v s g y ∂C.sources.dq) = _
    simp only [localMeromorphicIntegrand, ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    unfold CompactPeriod.localPeriod upper
    simp_rw [clearedIntegrand_apply C.realization v s hb g]
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨I, (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn, ?_, ?_⟩
  · intro s hs
    apply ResidueContinuity.normalized_division_eq_chamber
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain
      (isOpen_lt continuous_const Complex.continuous_re)
      Q (fun t => L (J t)) (fun t => chamberPeriod C v t g)
      hQ hQ0 h0 (meromorphicOn_observation L J Ω hJ)
      (selected_chamber_period_analytic C v g) ?_ hs
    intro t ht
    let c : KPAdditiveQuotient F → ℂ := fun y => Q t *
      KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        C.sources.K (C.sources.flat v) t
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out y) * g)
    have hc : Continuous c := by
      apply (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
      exact (J t).continuous.congr (hch t ht)
    let f : C(KPAdditiveQuotient F, ℂ) := ⟨c, hc⟩
    have he : J t = f.comp q := by ext x; exact hch t ht x
    rw [he, hL]
    exact integral_const_mul _ _
  · intro s hs hn
    have hb : MeromorphicOn (fun t => CompactPeriod.localPeriod C.realization v t g) B :=
      CompactPeriod.localPeriod_meromorphic C.realization v g
    have ht0 : meromorphicOrderAt
        (fun t => A t - CompactPeriod.localPeriod C.realization v t g) 0 = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [hnear] with t ht
      exact sub_eq_zero.mpr ht
    have had : MeromorphicOn A B := fun t ht => hA t (C.realization.disc_domain ht)
    have hts := (had.sub hb).meromorphicOrderAt_eq_top_of_isPreconnected
      (convex_ball (0 : ℂ) C.realization.radius).isPreconnected
      (Metric.mem_ball_self C.realization.radius_pos) hs ht0
    have hes : A =ᶠ[𝓝[≠] s] (fun t => CompactPeriod.localPeriod C.realization v t g) := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hts] with t ht
      exact sub_eq_zero.mp ht
    have hba : AnalyticAt ℂ (fun t => CompactPeriod.localPeriod C.realization v t g) s :=
      (selected_cleared_period_analytic C v g s hs).div analyticAt_id hn
    have hid : I s = CompactPeriod.localPeriod C.realization v s g := by
      dsimp [I]
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hA (C.realization.disc_domain hs)]
      have he := (toMeromorphicNFAt_eventuallyEq_nhds_congr hes).eq_of_nhds
      rw [toMeromorphicNFAt_eq_self.mpr hba.meromorphicNFAt] at he
      exact he
    rw [hid]
    exact (CompactPeriod.localPeriod_clears C.realization v s hs hn g).2

theorem native_period_exists (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient) (g : Group R) :
    ∃ I : ℂ → ℂ, MeromorphicOn I KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → I s = chamberPeriod C v s g) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) C.realization.radius, s ≠ 0 →
        clearedPeriod C v s g = s * I s := by
  letI : IsProbabilityMeasure C.sources.dq := ⟨C.sources.probability⟩
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
      F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  obtain ⟨X, hX, hqX⟩ := compact_additive_representatives F
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let q : C(X, KPAdditiveQuotient F) :=
    ⟨fun x => QuotientAddGroup.mk x.val,
      QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hq : Function.Surjective q := by
    intro y
    have hy : y ∈ (QuotientAddGroup.mk : KPAdeles F → KPAdditiveQuotient F) '' X := by
      rw [hqX]
      exact Set.mem_univ y
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, he⟩
  let j : C(X, Group R) :=
    ⟨fun x => KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x.val * g,
      ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
        F R.A.zeta12 R.A.primitive_zeta12).comp continuous_subtype_val).mul continuous_const⟩
  let D := j '' Set.univ
  have hD : IsCompact D := isCompact_univ.image j.continuous
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let jj : C(X, D) :=
    ⟨fun x => ⟨j x, ⟨x, Set.mem_univ x, rfl⟩⟩, j.continuous.subtype_mk _⟩
  obtain ⟨Q, A, hQ, hQ0, hA, hch⟩ := native_compact_source_exists
    F R.A.zeta12 R.A.primitive_zeta12 D hD C.sources.K C.sources.iwasawa (C.sources.flat v)
  let J : ℂ → C(X, ℂ) := fun s => (A s).comp jj
  have hJ : MeromorphicOn J KPContinuation.spectralDomain := by
    intro z hz
    obtain ⟨n, hn⟩ := hA z hz
    refine ⟨n, ?_⟩
    simpa only [Function.comp_def, map_smul, ContinuousMap.compCLM_apply] using
      ((ContinuousMap.compCLM ℂ ℂ jj).analyticAt _).comp hn
  obtain ⟨L, hL⟩ := extension_of_compact_period q hq C.sources.dq
  apply period_of_representative_source C v g q hq L hL Q J hQ hQ0 hJ
  intro s hs x
  change A s (jj x) = Q s * _
  rw [hch s hs (jj x)]
  congr 1
  exact (upper_fiber_eq F R.A.zeta12 R.A.primitive_zeta12
    (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
      C.sources.K (C.sources.flat v) s)
    (KPLiteralExceptionalResidue.ResidueAutomorphy.eisenstein_rational
      F R.A.zeta12 R.A.primitive_zeta12 C.sources.K (C.sources.flat v) s hs) g x.val).symm

end DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Evaluation.DiagonalDerivative
section







noncomputable section
open scoped Classical Topology
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts ComplexLines
variable {α : Type*} [TopologicalSpace α]
variable (E : complexCore →ₗ[ℂ] (α → ℂ)) (he : ∀v,Continuous (E v)) (hb : CompactBound E)

include he in
theorem diagonal_derivative (γ : ℝ → α) (hγ : Continuous γ)
    (v : ℝ → PrincipalSeries negativeParameter) (D : PrincipalSeries negativeParameter)
    (hv : Tendsto (fun t : ℝ=>(t:ℂ)⁻¹ • (v t-v 0)) (𝓝[≠] 0) (𝓝 D))
    (d : ℂ) (hd : HasDerivAt (fun t=>extendedEvaluation E hb (γ t) (v 0)) d 0) :
    HasDerivAt (fun t=>extendedEvaluation E hb (γ t) (v t))
      (extendedEvaluation E hb (γ 0) D+d) 0 := by
  let I := Set.Icc (-1 : ℝ) 1
  let K := Set.image γ I
  have hK : IsCompact K := isCompact_Icc.image hγ
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let p : C(I,K) := ⟨fun r=>⟨γ r.val,⟨r.val,r.property,rfl⟩⟩,
    (hγ.comp continuous_subtype_val).subtype_mk _⟩
  let L := (ContinuousMap.compCLM ℂ ℂ p).comp (extendedCompact E he hb K hK)
  have hL (u : PrincipalSeries negativeParameter) (r : I) :
      L u r=extendedEvaluation E hb (γ r.val) u :=
    extendedCompact_eval E he hb K hK u (p r)
  have ht := L.continuous.tendsto D |>.comp hv
  have hf : HasDerivAt (fun t=>L (v t)) (L D) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    convert ht using 1
    funext t
    simp only [Function.comp_def,map_smul,map_sub,zero_add]
    ext r
    simp only [ContinuousMap.smul_apply,Complex.real_smul,Complex.ofReal_inv,smul_eq_mul]
  let c : ℝ → I := fun t=>⟨max (-1) (min 1 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hc : Continuous c := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hc0 : (c 0).val=0 := by norm_num [c]
  have hce : ∀ᶠ t in 𝓝 (0:ℝ), (c t).val=t := by
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with t ht
    simp only [c,min_eq_right ht.2.le,max_eq_right ht.1.le]
  have hdf : HasDerivAt (fun t=>L (v 0) (c t)) d 0 := hd.congr_of_eventuallyEq (by
    filter_upwards [hce] with t ht
    rw [hL,ht])
  have H := moving_evaluation_derivative (fun t=>L (v t)) (L D) hf c hc.continuousAt d hdf
  rw [hL,hc0] at H
  exact H.congr_of_eventuallyEq (by
    filter_upwards [hce] with t ht
    rw [hL,ht])
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Evaluation.FlowIntegration
section







noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts ComplexLines
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {α : Type*} [TopologicalSpace α]
variable (E : complexCore →ₗ[ℂ] (α → ℂ)) (he : ∀v,Continuous (E v)) (hb : CompactBound E)

include he in
theorem completed_flow_constant
    (X : Matrix (Fin 2) (Fin 2) ℂ) (q : ℝ → α) (hq : Continuous q)
    (hd : ∀v : PrincipalSeries negativeParameter, ∀t : ℝ,
      HasDerivAt (fun r=>extendedEvaluation E hb (q r) v)
        (extendedEvaluation E hb (q t) (NativeComplexHCOperators.derivative negativeParameter X v)) t)
    (v : PrincipalSeries negativeParameter) (t : ℝ) :
    extendedEvaluation E hb (q t)
      (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (sourceFlow (-X) t) v)=
    extendedEvaluation E hb (q 0) v := by
  let vt := fun r=>KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (sourceFlow (-X) r) v
  let f := fun r=>extendedEvaluation E hb (q r) (vt r)
  have hv0 : vt 0=v := by
    apply Subtype.ext
    funext g
    simp [vt,sourceFlow_zero,KPCplxPrincipalSeriesCharts.rightTranslate]
  have hder (a : ℝ) : HasDerivAt f 0 a := by
    let vr := fun r=>KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (sourceFlow (-X) r) (vt a)
    have hvr (r : ℝ) : vr r=vt (r+a) := sourceTranslate_add negativeParameter (-X) r a v
    have hz : vr 0=vt a := by simpa only [zero_add] using hvr 0
    have hs : Tendsto (fun r : ℝ=>(r:ℂ)⁻¹ • (vr r-vr 0)) (𝓝[≠] 0)
        (𝓝 (NativeComplexHCOperators.derivative negativeParameter (-X) (vt a))) := by
      rw [hz]
      exact source_flow_difference negativeParameter (-X) (vt a)
    have hh := hd (vt a) a
    have hh0 := (show HasDerivAt (fun r=>extendedEvaluation E hb (q r) (vt a))
        (extendedEvaluation E hb (q a) (NativeComplexHCOperators.derivative negativeParameter X (vt a))) (0+a) from by simpa using hh).comp_add_const 0 a
    have H := diagonal_derivative E he hb (fun r=>q (r+a)) (hq.comp (continuous_id.add_const a)) vr
      (NativeComplexHCOperators.derivative negativeParameter (-X) (vt a)) hs
      (extendedEvaluation E hb (q a) (NativeComplexHCOperators.derivative negativeParameter X (vt a)))
      (by simpa only [hz] using hh0)
    simp only [zero_add,sourceDerivative_neg,map_neg,neg_add_cancel] at H
    have He : (fun r=>extendedEvaluation E hb (q (r+a)) (vr r))=fun r=>f (r+a) := by
      funext r
      rw [hvr]
    rw [He] at H
    have H0 : HasDerivAt (fun r=>f (r+a)) 0 (a-a) := by simpa using H
    have H1 := H0.comp_sub_const a a
    simpa only [sub_add_cancel] using H1
  have hc := is_const_of_deriv_eq_zero (fun a=>(hder a).differentiableAt) (fun a=>(hder a).deriv) t 0
  simpa only [f,hv0] using hc

include he in
theorem completed_flow_action
    (X : Matrix (Fin 2) (Fin 2) ℂ) (q : ℝ → α) (hq : Continuous q)
    (hd : ∀v : PrincipalSeries negativeParameter, ∀t : ℝ,
      HasDerivAt (fun r=>extendedEvaluation E hb (q r) v)
        (extendedEvaluation E hb (q t) (NativeComplexHCOperators.derivative negativeParameter X v)) t)
    (v : PrincipalSeries negativeParameter) (t : ℝ) :
    extendedEvaluation E hb (q t) v=extendedEvaluation E hb (q 0)
      (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (sourceFlow X t) v) := by
  have h := completed_flow_constant E he hb X q hq hd
    (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (sourceFlow X t) v) t
  rw [sourceTranslate_inverse] at h
  exact h
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Complex.FlowAction
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts ComplexLines
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)

open KPContActualSphericalRightFieldIdentification KPMsClearedTruncationL2.NativeWordBridge
open KPSmoothActualFlowData
open LiteralSource HCGeneration TensorActionSource
set_option maxHeartbeats 1800000

theorem canonicalOutput_flow_action (i : Fin 6)
    (v : PrincipalSeries negativeParameter) (g : KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12)
    (t : ℝ) :
    canonicalOutput R N P C  s x w hw
      (g*archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
        (flow F (wordIndexEquiv F ((actualLieIndexEquiv (F:=F)).symm (w,i))) t)) v =
    canonicalOutput R N P C  s x w hw g
      (KPCplxPrincipalSeriesCharts.rightTranslate negativeParameter (sourceFlow (basisMatrix i) t) v) := by
  let E := actualSlot R P C s x w hw
  have he := actualSlot_continuous R P C s x w hw
  have hb := actualSlot_bound R N P C  s x w hw
  let b := (actualLieIndexEquiv (F:=F)).symm (w,i)
  let q : ℝ → KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12 := fun r=>
    g*archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12 (flow F (wordIndexEquiv F b) r)
  have hq : Continuous q := continuous_const.mul
    ((archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).2.2.1.comp
      (flow_properties F _).2.2)
  have hd := fun v r=>canonicalOutput_flow_derivative R N P C  s x w hw i v g r
  have H := completed_flow_action E he hb (basisMatrix i) q hq hd v t
  have hq0 : q 0=g := by
    dsimp [q]
    rw [(flow_properties F _).1,(archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).1,mul_one]
  rw [hq0] at H
  exact H
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.Groups.PGLTransvectionGeneration
section






noncomputable section
open scoped Classical MatrixGroups
namespace DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension
open Matrix

theorem projective_transvection_induction (P : PGL(Fin 2, ℂ) → Prop)
    (ht : ∀(i j : Fin 2) (h : i≠j) c,
      P (SpecialLinearGroup.toPGL (SpecialLinearGroup.transvection h c)))
    (hm : ∀a b,P a→P b→P (a*b)) (g : PGL(Fin 2,ℂ)) : P g := by
  have hs : Function.Surjective (ProjectiveSpecialLinearGroup.toPGL (n:=Fin 2) (R:=ℂ)) := by
    apply ProjectiveSpecialLinearGroup.toPGL_surj_of_roots
    intro r
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (r:ℂ) (n:=2) (by decide)
    have hn : z≠0 := by intro h;rw [h,zero_pow (by decide)] at hz;exact r.ne_zero hz.symm
    refine ⟨Units.mk0 z hn,?_⟩
    apply Units.ext
    simpa using hz
  obtain ⟨a,ha⟩ := hs g
  induction a using QuotientGroup.induction_on with
  | H a =>
    rw [←ha]
    change P (SpecialLinearGroup.toPGL a)
    apply SL2.transvection_induction (fun a=>P (SpecialLinearGroup.toPGL a)) ht
    intro a b h₁ h₂
    simpa only [map_mul] using hm (SpecialLinearGroup.toPGL a) (SpecialLinearGroup.toPGL b) h₁ h₂
end DedekindZetaZeroFree.FourierContinuation.CurrentOutputExtension

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SphericalJacquetNormalization
section







open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain ValuativeRel

namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ActualShellNormalization

open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open ActualSpherical ActualJacquet ActualShellOutput KPRankOneShellRepair
open KPExteriorUnitShellIntegrals

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))
variable (inducingData : CanonicalFiniteInducingData F ζ hζ v)
variable (P : Polarization inducingData.heisenberg)
variable (μ : MeasureTheory.Measure (LocalField F v)) [μ.IsAddHaarMeasure]
variable (hμ : μ ((valuation (LocalField F v)).integer : Set (LocalField F v)) = 1)
abbrev Image := actualCanonicalImageModule F ζ hζ v inducingData P μ hμ
abbrev ImageAction := actualCanonicalImageRepresentation F ζ hζ v inducingData P μ hμ
abbrev imageInclusion := (actualCanonicalImage F ζ hζ v inducingData P μ hμ).toSubmodule.subtype
abbrev ImageFixed (ht : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3) :=
  fixedSubmodule (ImageAction F ζ hζ v inducingData P μ hμ) (Compact F ζ hζ v ht)
variable (N : AddGroupNorm (VMinus F ζ hζ v inducingData P))
variable (hN : ∀ (c : ℂ) (b : VMinus F ζ hζ v inducingData P), N (c • b) = ‖c‖ * N b)

def sphericalFunctional
    (J : IMinusActual F ζ hζ v inducingData P →ₗ[ℂ] VMinus F ζ hζ v inducingData P)
    (Eφ : (Fin 3 → ℂ) ≃ₗ[ℂ] VMinus F ζ hζ v inducingData P) :
    Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ :=
  (LinearMap.proj (0 : Fin 3)).comp
    (Eφ.symm.toLinearMap.comp (J.comp (imageInclusion F ζ hζ v inducingData P μ hμ)))

def IsWhittaker (ψ : AddChar (LocalField F v) ℂ)
    (L : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ) : Prop :=
  ∀ (t : LocalField F v) (f : Image F ζ hζ v inducingData P μ hμ),
    L (ImageAction F ζ hζ v inducingData P μ hμ
      (inducingData.borel.upperRoot (Multiplicative.ofAdd t) : ActualCover F ζ hζ v) f) =
      ψ t * L f

def normalizedWhittaker
    (φ : Image F ζ hζ v inducingData P μ hμ)
    (L : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ)
    (g : ActualCover F ζ hζ v) : ℂ :=
  L (ImageAction F ζ hζ v inducingData P μ hμ g φ) / L φ

variable (ht : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3)
variable (hgood : valuation (LocalField F v) (6 : LocalField F v) = 1)
variable (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π)
variable (ψ : AddChar (LocalField F v) ℂ)
variable (hψcont : Continuous ψ) (hψunitary : ∀ x, ‖ψ x‖ = 1)
variable (hcond : ConductorZero ψ π)
variable (J : IMinusActual F ζ hζ v inducingData P →ₗ[ℂ] VMinus F ζ hζ v inducingData P)
variable (hJ : IsStableJacquet F ζ hζ v inducingData P μ N hN ψ π J)
variable (φ : Image F ζ hζ v inducingData P μ hμ)
variable (hφ : φ ∈ ImageFixed F ζ hζ v inducingData P μ hμ ht) (hne : φ ≠ 0)
variable (Eφ : (Fin 3 → ℂ) ≃ₗ[ℂ] VMinus F ζ hζ v inducingData P)
variable (hEφ : ∀ j : ℤ, Eφ (KPThreeShell.basis j) =
  bCoordinate F ζ hζ v inducingData P (uniformizerUnit F v π hπ) φ.val j)

include hgood hπ hψcont hψunitary hcond hJ in

theorem sphericalFunctional_whittaker :
    IsWhittaker F ζ hζ v inducingData P μ hμ ψ (sphericalFunctional F ζ hζ v inducingData P μ hμ J Eφ) := by
  intro t f
  change (Eφ.symm (J (IMinus inducingData.borel P _
    (imageInclusion F ζ hζ v inducingData P μ hμ f)))) 0 = _
  rw [stableJacquet_unipotent F ζ hζ v inducingData P μ N hN π hπ ψ hψunitary J hJ]
  simp [sphericalFunctional]

include ht hgood hπ hψcont hψunitary hcond hJ hφ hne hEφ in

theorem sphericalFunctional_at_spherical :
    sphericalFunctional F ζ hζ v inducingData P μ hμ J Eφ φ = 1 := by
  classical
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (valuation (LocalField F v)).integer)
  obtain ⟨χκ, hχκ, _⟩ := exists_unique_arithmetic_residue_character F ζ hζ v hgood
  obtain ⟨ψbar, hbar, _⟩ := exists_unique_residue_addChar π hπ ψ hψcont hψunitary hcond
  have hc := stableJacquet_spherical_coordinates F ζ hζ v inducingData P μ hμ N hN ht hgood π hπ ψ
    hψcont hψunitary hcond χκ hχκ.2 ψbar hbar.2.2 J hJ φ.val (fun k => congrArg Subtype.val (hφ k)) (by simpa using hne) Eφ hEφ 0
  have hf : sphericalTranslate F ζ hζ v inducingData P π hπ φ.val 0 =
      imageInclusion F ζ hζ v inducingData P μ hμ φ := by
    simp [sphericalTranslate, KPPGLLocalCover.A, KPStandardLocalRootLifts.A_one]
  rw [hf] at hc
  change (Eφ.symm (J (imageInclusion F ζ hζ v inducingData P μ hμ φ))) 0 = 1
  rw [hc]
  simp [KPThreeShell.shell, KPThreeShell.basis, Finset.sum_filter]

include ht hgood hπ hψcont hψunitary hcond hJ hφ hne hEφ in

theorem whittaker_scalar_multiple
    (L : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ)
    (hL : IsWhittaker F ζ hζ v inducingData P μ hμ ψ L) :
    L = (L φ) • sphericalFunctional F ζ hζ v inducingData P μ hμ J Eφ := by
  classical
  let χ : Multiplicative (LocalField F v) →ₜ* ℂˣ := {
    toFun := fun t => (ψ.val_isUnit (Multiplicative.toAdd t)).unit
    map_one' := by apply Units.ext; simp
    map_mul' := by
      intro x y
      apply Units.ext
      simp [ψ.map_add_eq_mul]
    continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
      (by
        have he : (Units.val ∘ fun t => (ψ.val_isUnit (Multiplicative.toAdd t)).unit) =
            (fun t => ψ (Multiplicative.toAdd t)) := by
          funext t
          exact (ψ.val_isUnit _).unit_spec
        rw [he]
        exact hψcont.comp continuous_toAdd) }
  have hχ (t : Multiplicative (LocalField F v)) : (χ t : ℂ) = ψ (Multiplicative.toAdd t) :=
    (ψ.val_isUnit _).unit_spec
  have hχne : χ.toMonoidHom ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := hcond.2
    apply hu
    have hh := congrArg (fun c : Multiplicative (LocalField F v) →* ℂˣ =>
      (c (Multiplicative.ofAdd ((π : LocalField F v)⁻¹ * (u : LocalField F v))) : ℂ)) h
    simpa [hχ] using hh
  have h6 : IsUnit (6 : (valuation (LocalField F v)).integer) :=
    (Valuation.integer.integers (valuation (LocalField F v))).isUnit_iff_valuation_eq_one.mpr
      (by simpa only [map_ofNat] using hgood)
  have h3 : IsUnit (3 : (valuation (LocalField F v)).integer) := by
    apply isUnit_of_mul_isUnit_right (x := (2 : (valuation (LocalField F v)).integer))
    convert h6 using 1 <;> norm_num
  have ht3 : (3 : (valuation (LocalField F v)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (LocalField F v)).integer := by
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h3
  let S := RootEquivariantMaps (ImageAction F ζ hζ v inducingData P μ hμ)
    (KPLocalJacquetImage.root inducingData.borel) χ.toMonoidHom ℂ
  have hrank : Module.rank ℂ S ≤ 1 :=
    ActualWhittaker.rank_le_one F ζ hζ v inducingData P μ hμ ht3 χ hχne
  letI : Module.Finite ℂ S := Module.rank_lt_aleph0_iff.mp
    (hrank.trans_lt Cardinal.one_lt_aleph0)
  have hle : Module.finrank ℂ S ≤ 1 := Module.finrank_le_of_rank_le
    (by simpa using hrank : Module.rank ℂ S ≤ (1 : ℕ))
  have hmem (l : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ)
      (hl : IsWhittaker F ζ hζ v inducingData P μ hμ ψ l) : l ∈ S := by
    intro t f
    simpa [KPLocalJacquetImage.root, hχ, smul_eq_mul] using hl (Multiplicative.toAdd t) f
  let l₀ : S := ⟨sphericalFunctional F ζ hζ v inducingData P μ hμ J Eφ,
    hmem _ (sphericalFunctional_whittaker F ζ hζ v inducingData P μ hμ N hN hgood π hπ ψ
      hψcont hψunitary hcond J hJ Eφ)⟩
  have hval := sphericalFunctional_at_spherical F ζ hζ v inducingData P μ hμ N hN ht hgood π hπ ψ
    hψcont hψunitary hcond J hJ φ hφ hne Eφ hEφ
  have hl₀ : l₀ ≠ 0 := by
    intro h
    have hz := congrArg (fun l : S => l.val φ) h
    change sphericalFunctional F ζ hζ v inducingData P μ hμ J Eφ φ = 0 at hz
    rw [hval] at hz
    exact one_ne_zero hz
  letI : Nontrivial S := ⟨⟨l₀, 0, hl₀⟩⟩
  have hdim : Module.finrank ℂ S = 1 := le_antisymm hle (Module.finrank_pos (R := ℂ) (M := S))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hl₀ (⟨L, hmem L hL⟩ : S)
  have hc' : c • sphericalFunctional F ζ hζ v inducingData P μ hμ J Eφ = L := congrArg Subtype.val hc
  have hcval := congrArg (fun l : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ => l φ) hc'
  simp only [LinearMap.smul_apply, smul_eq_mul, hval, mul_one] at hcval
  rw [← hcval]
  exact hc'.symm

include ht hgood hπ hψcont hψunitary hcond hJ hφ hne hEφ in

theorem whittaker_spherical_ne_zero
    (L : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ)
    (hL : IsWhittaker F ζ hζ v inducingData P μ hμ ψ L) (hLne : L ≠ 0) :
    L φ ≠ 0 := by
  intro hz
  apply hLne
  rw [whittaker_scalar_multiple F ζ hζ v inducingData P μ hμ N hN ht hgood π hπ ψ hψcont
    hψunitary hcond J hJ φ hφ hne Eφ hEφ L hL, hz, zero_smul]

include ht hgood hπ hψcont hψunitary hcond hJ hφ hne hEφ in

theorem normalizedWhittaker_eq_jacquet
    (L : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ)
    (hL : IsWhittaker F ζ hζ v inducingData P μ hμ ψ L) (hLne : L ≠ 0)
    (g : ActualCover F ζ hζ v) :
    normalizedWhittaker F ζ hζ v inducingData P μ hμ φ L g =
      (Eφ.symm (J (imageInclusion F ζ hζ v inducingData P μ hμ
        (ImageAction F ζ hζ v inducingData P μ hμ g φ)))) (0 : Fin 3) := by
  have hn := whittaker_spherical_ne_zero F ζ hζ v inducingData P μ hμ N hN ht hgood π hπ ψ
    hψcont hψunitary hcond J hJ φ hφ hne Eφ hEφ L hL hLne
  have hs := whittaker_scalar_multiple F ζ hζ v inducingData P μ hμ N hN ht hgood π hπ ψ
    hψcont hψunitary hcond J hJ φ hφ hne Eφ hEφ L hL
  unfold normalizedWhittaker
  conv_lhs => arg 1; rw [hs]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [mul_div_cancel_left₀ _ hn]
  rfl

end
end DedekindZetaZeroFree.ExteriorWhittakerValues.ActualShellNormalization

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Exterior.NormalizedExistence
section






open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.ResidualExteriorWhittaker
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open DedekindZetaZeroFree.ExteriorWhittakerValues
open ActualSpherical ActualJacquet ActualShellOutput ActualShellNormalization
open KPExteriorUnitShellIntegrals
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))
variable (inducingData : CanonicalFiniteInducingData F ζ hζ v)
variable (P : Polarization inducingData.heisenberg)
variable (μ : MeasureTheory.Measure (LocalField F v)) [μ.IsAddHaarMeasure]
variable (hμ : μ ((valuation (LocalField F v)).integer : Set (LocalField F v)) = 1)
variable [Fintype (IsLocalRing.ResidueField (valuation (LocalField F v)).integer)]
variable (ht : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3)
variable (hgood : valuation (LocalField F v) (6 : LocalField F v) = 1)
variable (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π)
variable (ψ : AddChar (LocalField F v) ℂ)
variable (hψcont : Continuous ψ) (hψunitary : ∀ x, ‖ψ x‖ = 1)
variable (hcond : ConductorZero ψ π)

variable (φ : Image F ζ hζ v inducingData P μ hμ)
variable (hφ : φ ∈ ImageFixed F ζ hζ v inducingData P μ hμ ht) (hne : φ ≠ 0)
include ht hgood hπ hψcont hψunitary hcond hφ hne in
theorem exists_normalized_whittaker :
    ∃ L : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ,
      IsWhittaker F ζ hζ v inducingData P μ hμ ψ L ∧ L φ = 1 := by
  classical
  have hπval : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F v)
      (valuation (LocalField F v) (uniformizerUnit F v π hπ : LocalField F v)) =
        WithZero.exp (-1 : ℤ) := by
    simpa only [uniformizerUnit, Units.val_mk0, WithZero.exp] using
      LocalFieldTheory.valueGroupWithZeroIsoInt_of_integerRing_irreducible (LocalField F v) π hπ
  obtain ⟨Eφ, hEφ, _⟩ := exists_unique_coordinateEquiv F ζ hζ v inducingData P ht hgood
    (uniformizerUnit F v π hπ) hπval φ.val
    (fun k ↦ congrArg Subtype.val (hφ k)) (by simpa using hne)
  letI : Module.Finite ℂ (VMinus F ζ hζ v inducingData P) := Module.Finite.equiv Eφ
  obtain ⟨N, hN⟩ := CompatibleFiniteNorm.exists_compatible (VMinus F ζ hζ v inducingData P)
  obtain ⟨J, hJ, _⟩ := exists_unique_stableJacquet F ζ hζ v inducingData P μ N hN
    hgood π hπ ψ hψcont hψunitary hcond
  exact ⟨sphericalFunctional F ζ hζ v inducingData P μ hμ J Eφ,
    sphericalFunctional_whittaker F ζ hζ v inducingData P μ hμ N hN hgood π hπ ψ
      hψcont hψunitary hcond J hJ Eφ,
    sphericalFunctional_at_spherical F ζ hζ v inducingData P μ hμ N hN ht hgood π hπ ψ
      hψcont hψunitary hcond J hJ φ hφ hne Eφ hEφ⟩
end
end DedekindZetaZeroFree.FourierContinuation.ResidualExteriorWhittaker

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.NonnegativeRadialValues
section






open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain ValuativeRel
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ActualShellValues
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open ActualSpherical ActualJacquet ActualShellOutput ActualShellNormalization
open KPExteriorUnitShellIntegrals
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))
def radialValue (g₂ : ℂ) (e : ℤ) : ℂ :=
  if e < 0 then 0 else if e % 3 = 0 then QPower F v (-((e / 3 : ℤ) : ℝ))
  else if e % 3 = 1 then QPower F v (-((e / 3 : ℤ) : ℝ) - (1 / 2 : ℝ)) * g₂ else 0
variable (inducingData : CanonicalFiniteInducingData F ζ hζ v)
variable (P : Polarization inducingData.heisenberg)
variable (μ : MeasureTheory.Measure (LocalField F v)) [μ.IsAddHaarMeasure]
variable (hμ : μ ((valuation (LocalField F v)).integer : Set (LocalField F v)) = 1)
variable [Fintype (IsLocalRing.ResidueField (valuation (LocalField F v)).integer)]
variable (ht : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3)
variable (hgood : valuation (LocalField F v) (6 : LocalField F v) = 1)
variable (π : (valuation (LocalField F v)).integer) (hπ : Irreducible π)
variable (ψ : AddChar (LocalField F v) ℂ)
variable (hψcont : Continuous ψ) (hψunitary : ∀ x, ‖ψ x‖ = 1)
variable (hcond : ConductorZero ψ π)
variable (χκ : MulChar (IsLocalRing.ResidueField (valuation (LocalField F v)).integer) ℂ)
variable (hactual : ∀ u, unitCharacter χκ u = arithmeticUnitCharacter F ζ hζ v hgood u)
variable (ψbar : AddChar (IsLocalRing.ResidueField (valuation (LocalField F v)).integer) ℂ)
variable (hbar : ∀ u : (valuation (LocalField F v)).integer,
  ψbar (IsLocalRing.residue _ u) = ψ ((π : LocalField F v)⁻¹ * (u : LocalField F v)))
variable (φ : Image F ζ hζ v inducingData P μ hμ)
variable (hφ : φ ∈ ImageFixed F ζ hζ v inducingData P μ hμ ht) (hne : φ ≠ 0)
include ht hgood hπ hψcont hψunitary hcond hactual hbar hφ hne in
 theorem nonnegative_values
    (L : Image F ζ hζ v inducingData P μ hμ →ₗ[ℂ] ℂ)
    (hL : IsWhittaker F ζ hζ v inducingData P μ hμ ψ L) (hLφ : L φ = 1) (e : ℕ) :
    L (ImageAction F ζ hζ v inducingData P μ hμ
      (KPPGLLocalCover.A F ζ hζ (Sum.inr v) (uniformizerUnit F v π hπ ^ (e : ℤ))) φ) =
      radialValue F v (g χκ ψbar 2) (e : ℤ) := by
  classical
  have hπval : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F v)
      (valuation (LocalField F v) (uniformizerUnit F v π hπ : LocalField F v)) =
        WithZero.exp (-1 : ℤ) := by
    simpa only [uniformizerUnit, Units.val_mk0, WithZero.exp] using
      LocalFieldTheory.valueGroupWithZeroIsoInt_of_integerRing_irreducible (LocalField F v) π hπ
  obtain ⟨Eφ, hEφ, _⟩ := exists_unique_coordinateEquiv F ζ hζ v inducingData P ht hgood
    (uniformizerUnit F v π hπ) hπval φ.val (fun k => congrArg Subtype.val (hφ k)) (by simpa using hne)
  letI : Module.Finite ℂ (VMinus F ζ hζ v inducingData P) := Module.Finite.equiv Eφ
  obtain ⟨N, hN⟩ := CompatibleFiniteNorm.exists_compatible (VMinus F ζ hζ v inducingData P)
  obtain ⟨J, hJ, _⟩ := exists_unique_stableJacquet F ζ hζ v inducingData P μ N hN hgood π hπ ψ
    hψcont hψunitary hcond
  have hLne : L ≠ 0 := by
    intro h
    have : L φ = 0 := by rw [h]; rfl
    exact one_ne_zero (hLφ.symm.trans this)
  have hn := normalizedWhittaker_eq_jacquet F ζ hζ v inducingData P μ hμ N hN ht hgood
    π hπ ψ hψcont hψunitary hcond J hJ φ hφ hne Eφ hEφ L hL hLne
    (KPPGLLocalCover.A F ζ hζ (Sum.inr v) (uniformizerUnit F v π hπ ^ (e : ℤ)))
  simp only [normalizedWhittaker, hLφ, div_one] at hn
  rw [hn]
  have hcoords := stableJacquet_spherical_coordinates F ζ hζ v inducingData P μ hμ N hN ht hgood
    π hπ ψ hψcont hψunitary hcond χκ hactual ψbar hbar J hJ φ.val
    (fun k => congrArg Subtype.val (hφ k)) (by simpa using hne) Eφ hEφ e
  change (Eφ.symm (J (sphericalTranslate F ζ hζ v inducingData P π hπ φ.val e))) 0 = _
  rw [hcoords]
  have hQ : 1 < (KPLocalPrincipalSeries.residueCardinality (LocalField F v) : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField
      (valuation (LocalField F v)).integer))
  obtain ⟨hχ, ψ₀, hψ₀ne, _, hψ₀, _, hg, _⟩ :=
    arithmetic_unit_shell_integrals F ζ hζ v hgood μ hμ π hπ ψ
      hψcont hψunitary hcond χκ hactual
  have hψeq : ψ₀ = ψbar := by
    ext x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective
      (R := (valuation (LocalField F v)).integer) x
    exact (hψ₀ a).trans (hbar a).symm
  rw [hψeq] at hg
  have hzero : KPThreeShell.shell
      (KPLocalPrincipalSeries.residueCardinality (LocalField F v) : ℝ)
      (g χκ ψbar 2) (g χκ ψbar 4) 0 (0 : Fin 3) = 1 := by
    rw [KPThreeShell.shell_zero _ hQ]
    norm_num [KPThreeShell.basis, Pi.add_apply, Pi.smul_apply]
  have hrem : e % 3 < 3 := Nat.mod_lt _ (by decide)
  have hdecomp : e = 3 * (e / 3) + e % 3 := by omega
  have hdiv : ((e : ℤ) / 3 : ℤ) = (e / 3 : ℕ) := by omega
  have hmod : ((e : ℤ) % 3 : ℤ) = (e % 3 : ℕ) := by omega
  rcases (show e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 by omega) with hr | hr | hr
  · have hd : e = 3 * (e / 3) := by omega
    conv_lhs => rw [hd, KPThreeShell.shell_three_mul _ hQ _ _ hg]
    simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_one, radialValue,
      Int.natCast_nonneg, not_lt_of_ge, ↓reduceIte, hdiv, hmod, hr,
      Nat.cast_zero, QPower, Int.cast_natCast]
  · have hd : e = 3 * (e / 3) + 1 := by omega
    conv_lhs => rw [hd, KPThreeShell.shell_three_mul_add_one _ hQ _ _ hg]
    simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_one, radialValue,
      Int.natCast_nonneg, not_lt_of_ge, ↓reduceIte, hdiv, hmod, hr,
      Nat.cast_one, one_ne_zero, QPower,
      Int.cast_natCast]
  · have hd : e = 3 * (e / 3) + 2 := by omega
    rw [hd, KPThreeShell.shell_three_mul_add_two _ hQ _ _ hg]
    simp [radialValue, hmod, hr]

end
end DedekindZetaZeroFree.ExteriorWhittakerValues.ActualShellValues

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Exterior.SphericalNormalization
section










noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
variable (N : MomentSources.TraceHaarTransport R)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "W" => MomentSources.actualLocal R (actualImageData R P C μ hμ)
local notation "V" => RestrictedTensorSimple.Core W (actualReference R P C μ hμ) (bad R.A P C)
local notation "dq" => KPWildKernelUpperBound.quotientHaar F
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open KPRankOneShellRepair KPLocalExceptionalConstruction KPLocalPrincipalSeries
open ExteriorWhittakerValues.ActualShellNormalization ExteriorWhittakerValues.ActualSpherical
open scoped ValuativeRel
open ValuativeRel

theorem actualReference_spherical (q : KPFinitePlace F) (hq : q ∉ C.exceptional) :
    actualReference R P C μ hμ (Sum.inr q) ∈
      ImageFixed F ζ hζ q (actualImageData R P C μ hμ q).inducing
        (C.polarization q) (μ q) (hμ q) (C.actual_compact q hq).choose := by
  let ht := (C.actual_compact q hq).choose
  intro k
  obtain ⟨k,hk⟩ := k
  obtain ⟨a,ha⟩ := hk
  subst k
  apply Subtype.ext
  change IMinus (C.canonical q).borel (C.polarization q)
      (actualGoodCompactSplit F ζ hζ q ht a)
      (actualCanonicalForwardLinear F ζ hζ q (C.canonical q) (C.polarization q)
        (μ q) (hμ q) (plusReference R.A P C (Sum.inr q))) = _
  rw [← actualCanonicalForwardLinear_intertwines]
  have hk : actualGoodCompactSplit F ζ hζ q ht a ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup := by
    change _ ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup :
      Subgroup (ActualCover F ζ hζ q))
    have hm : actualGoodCompactSplit F ζ hζ q ht a ∈
        (actualGoodCompactSplit F ζ hζ q ht).range := MonoidHom.mem_range.mpr ⟨a,rfl⟩
    exact Eq.mpr (congrArg (fun K : Subgroup (ActualCover F ζ hζ q) =>
      actualGoodCompactSplit F ζ hζ q ht a ∈ K) (C.actual_compact q hq).choose_spec) hm
  rw [plusReference_fixed R.A P C q hq ⟨_,hk⟩]
  rfl

theorem actualReference_normalized_whittaker (hC : C.exceptional = R.A.Sf)
    (p : ThetaBranch.ExteriorPrime R.A) :
    ∃ L : MomentSources.actualLocal R (actualImageData R P C μ hμ) (Sum.inr p.val) →ₗ[ℂ] ℂ,
      IsWhittaker F ζ hζ p.val (actualImageData R P C μ hμ p.val).inducing
        (C.polarization p.val) (μ p.val) (hμ p.val) (ExteriorWhittakerValues.ShellArithmetic.tracePsi p.val) L ∧
      L (actualReference R P C μ hμ (Sum.inr p.val)) = 1 := by
  classical
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (valuation (LocalField F p.val)).integer)
  have hp : p.val ∉ C.exceptional := by simpa only [hC] using p.property
  obtain ⟨π,hπ,_⟩ := ExteriorWhittakerValues.ShellArithmetic.allowedGenerator_integer_irreducible R p
  exact ResidualExteriorWhittaker.exists_normalized_whittaker F ζ hζ p.val
    (actualImageData R P C μ hμ p.val).inducing (C.polarization p.val)
    (μ p.val) (hμ p.val) (C.actual_compact p.val hp).choose (ExteriorWhittakerValues.exterior_good_six p)
    π hπ (ExteriorWhittakerValues.ShellArithmetic.tracePsi p.val)
    (ExteriorWhittakerValues.ShellArithmetic.tracePsi_continuous p.val)
    (ExteriorWhittakerValues.ShellArithmetic.tracePsi_unitary p.val)
    (ExteriorWhittakerValues.ShellArithmetic.tracePsi_conductorZero R p π hπ)
    (actualReference R P C μ hμ (Sum.inr p.val))
    (actualReference_spherical R P C μ hμ p.val hp)
    (actualReference_ne_zero R P C μ hμ hC (Sum.inr p.val)
      (by simpa only [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad,
        Finset.inr_mem_disjSum] using hp))
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SexticRadialValues
section








noncomputable section
open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain ValuativeRel
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ShellArithmetic
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem radialValue_eq_sextic (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A)
    [Fintype (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer)]
    (e : ℤ) :
    ActualShellValues.radialValue F p.val
      (KPExteriorUnitShellIntegrals.g (residueChi R p) (residuePsi R p) 2) e =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p)
        (MomentSources.Characters.psi R p) e := by
  let q : ℕ := Fintype.card (DHCubic.Residue F p.val)
  have hc : KPLocalPrincipalSeries.residueCardinality (p.val.adicCompletion F) = q := by
    change Nat.card (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer) = _
    rw [Nat.card_congr (residueEquiv R p).symm.toEquiv, Nat.card_eq_fintype_card]
  have hc' : Fintype.card (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer) = q := by
    rw [← Nat.card_eq_fintype_card]
    exact hc
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hint (n : ℤ) : ActualSpherical.QPower F p.val (n : ℝ) = (q : ℂ) ^ n := by
    unfold ActualSpherical.QPower
    rw [hc, Real.rpow_eq_pow, Real.rpow_intCast, Complex.ofReal_zpow]
    simp only [Complex.ofReal_natCast]
  have hhalf : ActualSpherical.QPower F p.val (-(1 / 2 : ℝ)) =
      (Real.sqrt (q : ℝ) : ℂ)⁻¹ := by
    unfold ActualSpherical.QPower
    rw [hc, Real.rpow_eq_pow, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have hadd (n : ℤ) : ActualSpherical.QPower F p.val (-(n : ℝ) - (1 / 2 : ℝ)) =
      (q : ℂ) ^ (-n) * (Real.sqrt (q : ℝ) : ℂ)⁻¹ := by
    have he : -(n : ℝ) - (1 / 2 : ℝ) = ((-n : ℤ) : ℝ) + -(1 / 2 : ℝ) := by push_cast; ring
    rw [he]
    change (Real.rpow _ (_ + _) : ℂ) = _
    rw [hc, Real.rpow_eq_pow, Real.rpow_add hq, Complex.ofReal_mul]
    rw [Real.rpow_intCast, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow,
      Complex.ofReal_zpow, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hg : KPExteriorUnitShellIntegrals.g (residueChi R p) (residuePsi R p) 2 =
      (Real.sqrt (q : ℝ) : ℂ)⁻¹ *
        gaussSum (ThetaBranch.residueCharacter R.A R.σ p ^ 2) (MomentSources.Characters.psi R p) := by
    unfold KPExteriorUnitShellIntegrals.g KPExteriorUnitShellIntegrals.qPower
    rw [hc', Real.rpow_eq_pow, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
    have hh : (residueChi R p) ^ (2 : ℤ) = (residueChi R p) ^ (2 : ℕ) := by norm_cast
    rw [hh, gauss_two_transport]
  unfold ActualShellValues.radialValue sexticSphericalCoefficient
  split_ifs with he h0 h1
  · rfl
  · simpa only [Int.cast_neg] using hint (-(e / 3))
  · rw [hadd, hg]
  · rfl

theorem negativeGenerator_value (R : PrincipalMellin.ActualRecipe S η)
    (hR : MomentSources.RootAligned R) {N : MomentSources.TraceHaarTransport R}
    (C : MomentSources.JointHaarFactorizedSources R N) (p : ThetaBranch.ExteriorPrime R.A) (e : ℕ) :
    ThetaExpansion.exteriorWhittakerValue R C p ((-ThetaExpansion.exteriorCompletionGenerator R p) ^ (e : ℤ)) =
      ThetaExpansion.exteriorWhittakerValue R C p (ThetaExpansion.exteriorCompletionGenerator R p ^ (e : ℤ)) := by
  let u : (p.val.adicCompletion F)ˣ := (-1) ^ e
  let t : 𝓞 F := (-1) ^ e
  have ht : ‖(u : p.val.adicCompletion F) -
      algebraMap (𝓞 F) (p.val.adicCompletion F) t‖ < 1 := by
    simp [u, t]
  have hu : valuation (p.val.adicCompletion F) (u : p.val.adicCompletion F) = 1 := by
    simp [u]
  have hh := ThetaExpansion.exterior_whittaker_value_unit_covariance R hR C p (e : ℤ) u t ht hu
  have hc : ThetaBranch.residueCharacter R.A R.σ p (Ideal.Quotient.mk p.val.asIdeal t) ^ (2 * (e : ℤ)) = 1 := by
    have hneg : ThetaBranch.residueCharacter R.A R.σ p (-1) ^ 2 = 1 := by
      rw [pow_two, ← map_mul]
      simp
    have hpow : (ThetaBranch.residueCharacter R.A R.σ p (-1) ^ e) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm e 2, pow_mul, hneg, one_pow]
    simp only [t, map_pow, map_neg, map_one]
    rw [zpow_mul, zpow_ofNat, hpow, one_zpow]
  rw [hc, mul_one] at hh
  have he : (-ThetaExpansion.exteriorCompletionGenerator R p) ^ (e : ℤ) =
      ThetaExpansion.exteriorCompletionGenerator R p ^ (e : ℤ) * u := by
    have hn : -ThetaExpansion.exteriorCompletionGenerator R p = (-1) * ThetaExpansion.exteriorCompletionGenerator R p := by
      apply Units.ext
      simp
    rw [hn, mul_zpow]
    simp only [zpow_natCast, u]
    exact mul_comm _ _
  rw [he]
  exact hh

end DedekindZetaZeroFree.ExteriorWhittakerValues.ShellArithmetic

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ReferenceSphericalShellValues
section






noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain ValuativeRel
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ActualStoredShells
open MomentSources ThetaExpansion ActualSpherical ActualJacquet ActualShellNormalization ActualShellValues
open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPExteriorUnitShellIntegrals
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem reference_fixed (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (p : ThetaBranch.ExteriorPrime R.A)
    (ht : ringChar (KPTameCompact.O F p.val ⧸ KPTameCompact.p F p.val) ≠ 3)
    (hn : ¬ KPAdelicCoverRestrictedProduct.Bad F p.val) :
    C.factorization.references (Sum.inr p.val) ∈
      ImageFixed F R.A.zeta12 R.A.primitive_zeta12 p.val
        (C.factorization.finiteData p.val).inducing
        (C.factorization.finiteData p.val).inducing.polarization
        (C.factorization.finiteData p.val).haar (C.factorization.finiteData p.val).haar_integer ht := by
  intro k
  obtain ⟨a, ha⟩ := k.property
  have hh := (C.factorization.spherical_reference p.val p.property).2
    (KPGoodCompactSplitting.kStar F R.A.zeta12 R.A.primitive_zeta12 p.val ht a) (by
      change _ ∈ KPAdelicCoverRestrictedProduct.finiteCompact F R.A.zeta12 R.A.primitive_zeta12 p.val
      rw [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hn]
      exact ⟨a, rfl⟩)
  change exteriorImageAction R C p k.val _ = _
  have hk : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
      (KPGoodCompactSplitting.kStar F R.A.zeta12 R.A.primitive_zeta12 p.val ht a) = k.val := ha
  simpa only [hk] using hh

theorem stored_nonnegative_values (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N) (hW : ExteriorWhittakerEquivariance R C)
    (p : ThetaBranch.ExteriorPrime R.A)
    [Fintype (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer)]
    (ht : ringChar (KPTameCompact.O F p.val ⧸ KPTameCompact.p F p.val) ≠ 3)
    (hn : ¬ KPAdelicCoverRestrictedProduct.Bad F p.val)
    (hgood : valuation (p.val.adicCompletion F) (6 : p.val.adicCompletion F) = 1)
    (π : (valuation (p.val.adicCompletion F)).integer) (hπ : Irreducible π)
    (ψ : AddChar (p.val.adicCompletion F) ℂ) (hψcont : Continuous ψ)
    (hψunitary : ∀ x, ‖ψ x‖ = 1) (hcond : ConductorZero ψ π)
    (hψ : ∀ x, ψ x = (ResidueTrace.localTraceCharacter p.val x : ℂ))
    (χκ : MulChar (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer) ℂ)
    (hactual : ∀ u, unitCharacter χκ u = arithmeticUnitCharacter F R.A.zeta12 R.A.primitive_zeta12 p.val hgood u)
    (ψbar : AddChar (IsLocalRing.ResidueField (valuation (p.val.adicCompletion F)).integer) ℂ)
    (hbar : ∀ u : (valuation (p.val.adicCompletion F)).integer,
      ψbar (IsLocalRing.residue _ u) = ψ ((π : p.val.adicCompletion F)⁻¹ * (u : p.val.adicCompletion F)))
    (e : ℕ) :
    exteriorWhittakerValue R C p (uniformizerUnit F p.val π hπ ^ (e : ℤ)) =
      radialValue F p.val (g χκ ψbar 2) (e : ℤ) := by
  let M := C.factorization.finiteData p.val
  have hL : IsWhittaker F R.A.zeta12 R.A.primitive_zeta12 p.val M.inducing
      M.inducing.polarization M.haar M.haar_integer ψ (C.factorization.ell (Sum.inr p.val)) := by
    intro t f
    have hu : (M.inducing.borel.upperRoot (Multiplicative.ofAdd t) :
        ActualCover F R.A.zeta12 R.A.primitive_zeta12 p.val) =
        KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) t :=
      (M.inducing.openCell M.inducing.polarization).upper_eq t
    exact (congrArg (fun g : ActualCover F R.A.zeta12 R.A.primitive_zeta12 p.val =>
      C.factorization.ell (Sum.inr p.val) (exteriorImageAction R C p g f)) hu).trans
        ((hW p t f).trans (congrArg (fun z : ℂ => z * C.factorization.ell (Sum.inr p.val) f)
          (hψ t).symm))
  unfold exteriorWhittakerValue
  rw [exterior_diagonal_eq_standard_lift]
  exact (nonnegative_values F R.A.zeta12 R.A.primitive_zeta12 p.val M.inducing M.inducing.polarization
      M.haar M.haar_integer ht hgood π hπ ψ hψcont hψunitary hcond χκ hactual ψbar hbar
      (C.factorization.references (Sum.inr p.val)) (reference_fixed R C p ht hn)
      (C.factorization.spherical_reference p.val p.property).1
      (C.factorization.ell (Sum.inr p.val)) hL (exterior_reference_value_eq_one R C p) e)

end DedekindZetaZeroFree.ExteriorWhittakerValues.ActualStoredShells

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TameNonnegativeShells
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem exterior_whittaker_value_generator_pow_nat (R : PrincipalMellin.ActualRecipe S η)
    (hR : RootAligned R) {N : TraceHaarTransport R} (C : JointHaarFactorizedSources R N)
    (hW : ExteriorWhittakerEquivariance R C) (p : ThetaBranch.ExteriorPrime R.A) (e : ℕ) :
    exteriorWhittakerValue R C p (exteriorCompletionGenerator R p ^ (e : ℤ)) =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p) (e : ℤ) := by
  letI : Fintype (IsLocalRing.ResidueField
      (ValuativeRel.valuation (p.val.adicCompletion F)).integer) := Fintype.ofFinite _
  obtain ⟨π, hπ, hp⟩ := ExteriorWhittakerValues.ShellArithmetic.negativeGenerator_integer_irreducible R p
  have hv := ExteriorWhittakerValues.ActualStoredShells.stored_nonnegative_values R C hW p
    (ExteriorWhittakerValues.ShellArithmetic.exterior_tame_char R p) (ExteriorWhittakerValues.exterior_not_bad p)
    (ExteriorWhittakerValues.exterior_good_six p) π hπ (ExteriorWhittakerValues.ShellArithmetic.tracePsi p.val)
    (ExteriorWhittakerValues.ShellArithmetic.tracePsi_continuous p.val)
    (ExteriorWhittakerValues.ShellArithmetic.tracePsi_unitary p.val)
    (ExteriorWhittakerValues.ShellArithmetic.tracePsi_conductorZero R p π hπ) (fun _ => rfl)
    (ExteriorWhittakerValues.ShellArithmetic.residueChi R p)
    (ExteriorWhittakerValues.ShellArithmetic.residueChi_unitCharacter R hR p)
    (ExteriorWhittakerValues.ShellArithmetic.residuePsi R p)
    (ExteriorWhittakerValues.ShellArithmetic.residuePsi_trace R p π hπ hp) e
  have hu : ExteriorWhittakerValues.ActualJacquet.uniformizerUnit F p.val π hπ = -exteriorCompletionGenerator R p :=
    Units.ext hp
  rw [hu, ExteriorWhittakerValues.ShellArithmetic.negativeGenerator_value R hR C p e,
    ExteriorWhittakerValues.ShellArithmetic.radialValue_eq_sextic R p] at hv
  exact hv

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RestrictedTensorIntegration
section







noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

local notation "dq" => KPWildKernelUpperBound.quotientHaar F
local notation "V" => RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C)
  (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C)

theorem core_period_integrable (z : V) (g : MomentSources.Group R) :
    Integrable (fun q : KPAdditiveQuotient F => LiteralSource.coreResidue R P C z
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g)*
      star (adelicTraceQuotientCharacter F q : ℂ)) dq :=
  (KPLiteralPeriod.haar_fourier_vanishing_forces_root_invariance F ζ hζ
    (PrincipalOfKP.standardCharacter F) (PrincipalOfKP.standardCharacter_nontrivial F)
    dq inferInstance _ (LiteralSource.coreResidue_raw_automorphic R P C z)).2.2.1 g

def corePeriod (g : MomentSources.Group R) : V →ₗ[ℂ] ℂ where
  toFun z := MomentSources.fourier R dq (LiteralSource.coreResidue R P C z) g
  map_add' z y := by
    simp only [MomentSources.fourier,map_add,Pi.add_apply,add_mul]
    exact integral_add (core_period_integrable R P C z g) (core_period_integrable R P C y g)
  map_smul' c z := by
    simp only [MomentSources.fourier,map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact integral_const_mul c _

def restrictedSlotPeriod
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) (g : MomentSources.Group R) :
    complexCore →ₗ[ℂ] ℂ :=
  (corePeriod R P C g).comp (restrictedSlotTensor R.A P C s x w hw)

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.FourierCompletion
section







noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open ThetaExpansion MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

open CurrentOutputExtension
local instance completedPeriodCoreAdd : AddCommGroup complexCore := Submodule.addCommGroup complexCore
local instance completedPeriodCoreModule : Module ℂ complexCore := Submodule.module complexCore
local instance completedPeriodCoreTopology : TopologicalSpace complexCore := instTopologicalSpaceSubtype
local instance completedPeriodPrincipalUniform : IsUniformAddGroup (PrincipalSeries negativeParameter) :=
  isUniformAddGroup_of_addCommGroup
local instance completedPeriodCoreUniform : IsUniformAddGroup complexCore :=
  complexCore.toAddSubgroup.isUniformAddGroup

variable (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
variable (x : ∀j : s.val,LiteralSource.Plus R.A P C j.val)
variable (w : InfinitePlace F) (hw : Sum.inl w∈s.val)
variable (g : MomentSources.Group R)
local notation "slot" => restrictedSlotTensor R.A P C s x w hw

local notation "dq" => KPWildKernelUpperBound.quotientHaar F

def originalFourierMap : C(KPAdditiveQuotient F,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫q,f q*star (adelicTraceQuotientCharacter F q : ℂ) ∂dq
  map_add' f h := by
    have hi (f : C(KPAdditiveQuotient F,ℂ)) :
        Integrable (fun q=>f q*star (adelicTraceQuotientCharacter F q : ℂ)) dq :=
      (f.continuous.mul trace_weight_continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [ContinuousMap.add_apply,add_mul]
    exact integral_add (hi f) (hi h)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
    exact integral_const_mul c _

theorem originalFourierMap_bound (f : C(KPAdditiveQuotient F,ℂ)) :
    ‖originalFourierMap (F:=F) f‖ ≤ ‖f‖ := by
  have hb : ∀ᵐq ∂dq,‖f q*star (adelicTraceQuotientCharacter F q : ℂ)‖≤‖f‖ := by
    filter_upwards [] with q
    rw [norm_mul,norm_star,Circle.norm_coe,mul_one]
    exact f.norm_coe_le_norm q
  simpa only [originalFourierMap,LinearMap.coe_mk,AddHom.coe_mk,Measure.real,
    measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (α:=KPAdditiveQuotient F) (μ:=dq)
        (f:=fun q:KPAdditiveQuotient F=>f q*star (adelicTraceQuotientCharacter F q : ℂ)) hb

def originalFourierCLM : C(KPAdditiveQuotient F,ℂ) →L[ℂ] ℂ :=
  (originalFourierMap (F:=F)).mkContinuous 1 (fun f=>by simpa using originalFourierMap_bound f)

def completedPeriod : PrincipalSeries negativeParameter →L[ℂ] ℂ :=
  originalFourierCLM.comp (completedObservation R N P C  s x w hw g)

theorem completedPeriod_core (v : complexCore) :
    completedPeriod R N P C  s x w hw g (smoothInclusion v)=
      restrictedSlotPeriod R P C s x w hw g v := by
  change originalFourierCLM (completedObservation R N P C  s x w hw g (smoothInclusion v))=_
  rw [completedObservation_core]
  rfl

theorem completedPeriod_integral (v : PrincipalSeries negativeParameter) :
    completedPeriod R N P C  s x w hw g v=
      ∫q:KPAdditiveQuotient F,
        canonicalOutput R N P C  s x w hw
          (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g) v*
          star (adelicTraceQuotientCharacter F q : ℂ) ∂dq := by
  change (∫q:KPAdditiveQuotient F,
    completedObservation R N P C  s x w hw g v q*
      star (adelicTraceQuotientCharacter F q : ℂ) ∂dq)=_
  apply integral_congr_ae
  filter_upwards [] with q
  rw [completedObservation_eq_output]

theorem corePeriod_left_root (z : RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C)
    (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C)) (a : KPAdeles F) :
    corePeriod R P C (KPGlobalTorusFunctionData.N F ζ hζ a*g) z=
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk a):ℂ)*corePeriod R P C g z := by
  apply ExteriorWhittakerValues.StoredWhittaker.fourier_left_root R dq _ ?_ a g
    (core_period_integrable R P C z g)
  intro t g
  rw [←KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact (LiteralSource.coreResidue_raw_automorphic R P C z).2.1 _ _

theorem completedPeriod_left_root (a : KPAdeles F) (v : PrincipalSeries negativeParameter) :
    completedPeriod R N P C  s x w hw
      (KPGlobalTorusFunctionData.N F ζ hζ a*g) v=
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk a):ℂ)*
        completedPeriod R N P C  s x w hw g v := by
  refine smoothInclusion_denseRange.induction_on v ?_ ?_
  · exact isClosed_eq (completedPeriod R N P C  s x w hw _).continuous
      (continuous_const.mul (completedPeriod R N P C  s x w hw g).continuous)
  · intro u
    rw [completedPeriod_core,completedPeriod_core]
    exact corePeriod_left_root R P C g (slot u) a
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorInsertionAndExtension
section






noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open LiteralSource MomentSources HCGeneration TensorActionSource KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def actualSlotTensor (s : RestrictedTensorSimple.Level E)
    (x : ∀j : s.val,W j.val) (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    complexCore →ₗ[ℂ] RestrictedTensorSimple.Core W e E :=
  (RestrictedTensorSimple.stageInclusion W e E s).comp
    ((PiTensorProduct.tprod ℂ).toLinearMap x ⟨Sum.inl w,hw⟩)

theorem actualSlot_source_lift (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level E) (x : ∀j : s.val,W j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃y : ∀j : s.val,Plus R.A P C j.val, ∀v : complexCore,
      actualCoreResidue R P C μ hμ N (actualSlotTensor R P C μ hμ s x w hw v) =
      coreResidue R P C (restrictedSlotTensor R.A P C s y w hw v) := by
  let y : ∀j : s.val,Plus R.A P C j.val := fun j =>
    Classical.choose (localImageQuotient_surjective R P C H j.val (x j))
  have hy : (fun j : s.val => localImageQuotient R P C H j.val (y j)) = x := by
    funext j
    exact Classical.choose_spec (localImageQuotient_surjective R P C H j.val (x j))
  refine ⟨y,?_⟩
  intro v
  have he : sourceStageQuotient R H s.val
      (PiTensorProduct.tprod ℂ (Function.update y ⟨Sum.inl w,hw⟩ (harmonicInverse v))) =
      PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ v) := by
    change stageImageQuotient R P C H s _ = _
    exact (stageImageQuotient_variable_slot R P C H s y w hw v).trans
      (congrArg (fun z : ∀j : s.val,W j.val =>
        PiTensorProduct.tprod ℂ (Function.update z ⟨Sum.inl w,hw⟩ v)) hy)
  have hh := actualCoreResidue_source_stage R P C μ hμ N s
    (PiTensorProduct.tprod ℂ (Function.update y ⟨Sum.inl w,hw⟩ (harmonicInverse v)))
  exact (congrArg (fun z : RestrictedTensorSimple.Stage W s.val =>
    actualCoreResidue R P C μ hμ N
      (RestrictedTensorSimple.stageInclusion W e E s z)) he.symm).trans hh

theorem actualSlot_period_lift (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level E) (x : ∀j : s.val,W j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃y : ∀j : s.val,Plus R.A P C j.val, ∀g : Group R, ∀v : complexCore,
      fourier R (KPWildKernelUpperBound.quotientHaar F)
        (actualCoreResidue R P C μ hμ N (actualSlotTensor R P C μ hμ s x w hw v)) g =
      restrictedSlotPeriod R P C s y w hw g v := by
  obtain ⟨y,hy⟩ := actualSlot_source_lift R P C μ hμ N s x w hw
  refine ⟨y,?_⟩
  intro g v
  exact congrArg (fun f => fourier R (KPWildKernelUpperBound.quotientHaar F) f g) (hy v)

end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.FiniteActionContinuity
section







noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField Filter
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance rawFiniteClosureDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem rawGlobal_continuous : Continuous (rawGlobal (R := R)) := by
  exact QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk

theorem raw_tame_kernel (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : ∀ p, a p ≠ 1 → ∃ q : KPFinitePlace F, p = Sum.inr q ∧
      Sum.inr q ∉ places W ∧ WildCurrentTameExterior.tameSlot (Sum.inr q))
    (z : AmbientTensor F W (fiber D.toTensorActions W))
    (hz : WildCurrentJointPeriod.period D.toTensorActions W s hW x z = 0) :
    fourier R D.sources.dq (globalMap D.toTensorActions W s hW x z) (rawGlobal (R := R) a) = 0 := by
  let f := fun a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 ↦
    fourier R D.sources.dq (globalMap D.toTensorActions W s hW x z) (rawGlobal (R := R) a)
  have hf : Continuous f :=
    (globalMap_fourier_continuous D.toTensorActions W s hW x z).comp rawGlobal_continuous
  have hlim := hf.continuousAt.tendsto.comp
    (WildRestrictedTruncation.tendsto_truncate _ (compact F R.A.zeta12 R.A.primitive_zeta12) a)
  have he : (fun t : Finset (KPHilbert.Place F) ↦ f
      (WildRestrictedTruncation.truncate _ (compact F R.A.zeta12 R.A.primitive_zeta12) a t)) =
      fun _ ↦ 0 := by
    funext t
    have hw := WildRestrictedTruncation.truncate_list _
      (compact F R.A.zeta12 R.A.primitive_zeta12) a t.toList t.nodup_toList
    rw [Finset.toList_toFinset] at hw
    rw [hw]
    change fourier R D.sources.dq (globalMap D.toTensorActions W s hW x z)
      (rawGlobal (R := R) (WildRestrictedTruncation.word _
        (compact F R.A.zeta12 R.A.primitive_zeta12) a t.toList)) = 0
    rw [← rawWord_eq]
    exact rawWord_kernel D W s hW x hx a ha t.toList z hz
  change Tendsto (fun t : Finset (KPHilbert.Place F) ↦ f
    (WildRestrictedTruncation.truncate _ (compact F R.A.zeta12 R.A.primitive_zeta12) a t))
      atTop (𝓝 (f a)) at hlim
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.BorelWordFourierAction
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance insideBorelDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

structure BorelAction (R : PrincipalMellin.ActualRecipe S η) (W : Finset (KPFinitePlace F)) where
  q : W
  raw : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)
  affine : KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) raw ∈
    KPKirillovGenuineSectionCharts.P F R.A.zeta12 R.A.primitive_zeta12 q.val

def insideSingle {W : Finset (KPFinitePlace F)} (a : BorelAction R W) :
    ProductAffine F R.A.zeta12 R.A.primitive_zeta12 W :=
  Function.update 1 a.q ⟨KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
    (Sum.inr a.q.val) a.raw, a.affine⟩

def insideAffine {W : Finset (KPFinitePlace F)} : List (BorelAction R W) →
    ProductAffine F R.A.zeta12 R.A.primitive_zeta12 W
  | [] => 1
  | a :: l => insideSingle a * insideAffine l

def insideGroup {W : Finset (KPFinitePlace F)} : List (BorelAction R W) → Group R
  | [] => 1
  | a :: l => scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr a.q.val) a.raw) * insideGroup l

theorem ambient_insideSingle (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (a : BorelAction R W) :
    ambientAction F R.A.zeta12 R.A.primitive_zeta12 W (fiber D W) (action D W) (insideSingle a) =
    slotMap D W a.q
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr a.q.val) a.raw) := by
  apply congrArg PiTensorProduct.map
  funext q
  by_cases hq : q = a.q
  · subst q
    simp only [insideSingle, Function.update_self]
  · simp only [insideSingle, Function.update_of_ne hq, Pi.one_apply, Subgroup.coe_one, map_one]
    rfl

theorem inside_single_fourier (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) (a : BorelAction R W)
    (z : AmbientTensor F W (fiber D W)) (g : Group R) :
    fourier R D.sources.dq (globalMap D W s hW x
      (ambientAction F R.A.zeta12 R.A.primitive_zeta12 W (fiber D W) (action D W) (insideSingle a) z)) g =
    fourier R D.sources.dq (globalMap D W s hW x z)
      (g * scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr a.q.val) a.raw)) := by
  rw [ambient_insideSingle]
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with u
  rw [globalMap_finite]
  simp only [mul_assoc]

theorem inside_word_fourier (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) (l : List (BorelAction R W))
    (z : AmbientTensor F W (fiber D W)) (g : Group R) :
    fourier R D.sources.dq (globalMap D W s hW x
      (ambientAction F R.A.zeta12 R.A.primitive_zeta12 W (fiber D W) (action D W) (insideAffine l) z)) g =
    fourier R D.sources.dq (globalMap D W s hW x z) (g * insideGroup l) := by
  induction l generalizing g with
  | nil => simp [insideAffine, insideGroup]
  | cons a l ih =>
    simp only [insideAffine, insideGroup, map_mul, Module.End.mul_apply]
    rw [inside_single_fourier, ih, mul_assoc]

theorem joint_kernel_raw_borel_word (D : TensorDetected R N)
    (W : Finset (KPFinitePlace F)) (s : RestrictedTensorSimple.Level D.bad)
    (hW : places W ⊆ s.val) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : ∀ p, a p ≠ 1 → ∃ q : KPFinitePlace F, p = Sum.inr q ∧
      Sum.inr q ∉ places W ∧ WildCurrentTameExterior.tameSlot (Sum.inr q))
    (l : List (BorelAction R W))
    (f : ∀ v, ScalarSections F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) v)
    (e : JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W (character W)
      (fiber D.toTensorActions W) (action D.toTensorActions W))
    (he : WildCurrentJointForm.jointForm D.toTensorActions W s hW x e = 0) :
    fourier R D.sources.dq (globalMap D.toTensorActions W s hW x
      (tensorEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
        (depth (R := R) W) (depth_valid (R := R) W) (character W)
        (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W)
        (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e)))
      (rawGlobal (R := R) a * insideGroup l) = 0 := by
  rw [← inside_word_fourier D.toTensorActions W s hW x l]
  apply raw_tame_kernel D W s hW x hx a ha
  exact WildCurrentJointForm.kernel_finite_borel D.toTensorActions W s hW x (insideAffine l) f e he
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.FiniteSupportDecomposition
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance finiteRawSplitDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

def insideRaw (W : Finset (KPFinitePlace F))
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) :=
  WildRestrictedTruncation.truncate _ (compact F R.A.zeta12 R.A.primitive_zeta12) a (places W)

def outsideRaw (W : Finset (KPFinitePlace F))
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) := a * (insideRaw (R := R) W a)⁻¹

def insideActions (W : Finset (KPFinitePlace F))
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : ∀ q : W, KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr q.val) (a (Sum.inr q.val)) ∈
      KPKirillovGenuineSectionCharts.P F R.A.zeta12 R.A.primitive_zeta12 q.val) :
    List (BorelAction R W) :=
  (Finset.univ.toList : List W).map (fun q ↦ ⟨q, a (Sum.inr q.val), ha q⟩)

theorem insideActions_group (W : Finset (KPFinitePlace F))
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : ∀ q : W, KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr q.val) (a (Sum.inr q.val)) ∈
      KPKirillovGenuineSectionCharts.P F R.A.zeta12 R.A.primitive_zeta12 q.val) :
    insideGroup (insideActions W a ha) = rawGlobal (R := R) (insideRaw W a) := by
  let e : W → KPHilbert.Place F := fun q ↦ Sum.inr q.val
  have hinj : Function.Injective e := by
    intro q r h
    exact Subtype.ext (Sum.inr_injective h)
  have hword (l : List W) :
      insideGroup (l.map (fun q ↦ (⟨q, a (Sum.inr q.val), ha q⟩ : BorelAction R W))) =
        rawWord (R := R) a (l.map e) := by
    induction l with
    | nil => rfl
    | cons q l ih => simpa only [List.map_cons, insideGroup, rawWord] using congrArg (fun z ↦
        scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) (a (Sum.inr q.val))) * z) ih
  have hn : ((Finset.univ.toList : List W).map e).Nodup :=
    (Finset.nodup_toList Finset.univ).map hinj
  have hs : ((Finset.univ.toList : List W).map e).toFinset = places W := by
    ext p
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    cases p with
    | inl w => simp [e, places]
    | inr q =>
      constructor
      · rintro ⟨r, hr⟩
        have he : r.val = q := Sum.inr_injective hr
        exact Finset.mem_image.mpr ⟨r.val, r.property, congrArg Sum.inr he⟩
      · intro hq
        have hq' : q ∈ W := by simpa [places] using hq
        exact ⟨⟨q, hq'⟩, rfl⟩
  rw [insideActions, hword, rawWord_eq]
  apply congrArg (rawGlobal (R := R))
  have ht := WildRestrictedTruncation.truncate_list _
    (compact F R.A.zeta12 R.A.primitive_zeta12) a _ hn
  rw [hs] at ht
  exact ht.symm

theorem outsideRaw_support (W : Finset (KPFinitePlace F))
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : ∀ w : InfinitePlace F, a (Sum.inl w) = 1)
    (ht : ∀ q : KPFinitePlace F, Sum.inr q ∉ places W →
      WildCurrentTameExterior.tameSlot (Sum.inr q)) :
    ∀ p, outsideRaw W a p ≠ 1 → ∃ q : KPFinitePlace F, p = Sum.inr q ∧
      Sum.inr q ∉ places W ∧ WildCurrentTameExterior.tameSlot (Sum.inr q) := by
  intro p hp
  have hout : p ∉ places W := by
    intro hm
    apply hp
    change a p * (if p ∈ places W then a p else 1)⁻¹ = 1
    rw [ite_eq_left hm, mul_inv_cancel]
  cases p with
  | inl w =>
    exfalso
    apply hp
    change a (Sum.inl w) * (if Sum.inl w ∈ places W then a (Sum.inl w) else 1)⁻¹ = 1
    rw [ite_eq_right hout, ha]
    simp
  | inr q => exact ⟨q, rfl, hout, ht q hout⟩

theorem raw_split (W : Finset (KPFinitePlace F))
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : ∀ q : W, KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr q.val) (a (Sum.inr q.val)) ∈
      KPKirillovGenuineSectionCharts.P F R.A.zeta12 R.A.primitive_zeta12 q.val) :
    rawGlobal (R := R) (outsideRaw W a) * insideGroup (insideActions W a ha) =
      rawGlobal (R := R) a := by
  rw [insideActions_group, ← map_mul]
  apply congrArg (rawGlobal (R := R))
  exact inv_mul_cancel_right a (insideRaw W a)
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.FiniteJointKernel
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance finiteRawKernelDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem joint_kernel_finite_raw (D : TensorDetected R N)
    (W : Finset (KPFinitePlace F)) (s : RestrictedTensorSimple.Level D.bad)
    (hW : places W ⊆ s.val) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (ht : ∀ q : KPFinitePlace F, Sum.inr q ∉ places W →
      WildCurrentTameExterior.tameSlot (Sum.inr q))
    (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (harch : ∀ w : InfinitePlace F, a (Sum.inl w) = 1)
    (hb : ∀ q : W, KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr q.val) (a (Sum.inr q.val)) ∈
      KPKirillovGenuineSectionCharts.P F R.A.zeta12 R.A.primitive_zeta12 q.val)
    (f : ∀ v, ScalarSections F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) v)
    (e : JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W (character W)
      (fiber D.toTensorActions W) (action D.toTensorActions W))
    (he : WildCurrentJointForm.jointForm D.toTensorActions W s hW x e = 0) :
    fourier R D.sources.dq (globalMap D.toTensorActions W s hW x
      (tensorEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
        (depth (R := R) W) (depth_valid (R := R) W) (character W)
        (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W)
        (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e))) (rawGlobal (R := R) a) = 0 := by
  have hzero := joint_kernel_raw_borel_word D W s hW x hx (outsideRaw W a)
    (outsideRaw_support W a harch ht) (insideActions W a hb) f e he
  let θ : Functions R := globalMap D.toTensorActions W s hW x
    (tensorEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (depth_valid (R := R) W) (character W)
      (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W)
      (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e))
  have hsame := congrArg (fourier R D.sources.dq θ) (raw_split (R := R) W a hb)
  exact hsame.symm.trans hzero
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.Borel.FiniteCoordinates
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem raw_borel_lower10 (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : rawGlobal (R := R) a ∈ KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12)
    (p : KPHilbert.Place F) : (a p).g 1 0 = 0 := by
  obtain ⟨A, hA, h10⟩ := ha
  let M := restrictedProjection F R.A.zeta12 R.A.primitive_zeta12 a
  change QuotientGroup.mk' (scalarSubgroup F) A = QuotientGroup.mk' (scalarSubgroup F) M at hA
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hA
  have hM : M = A * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) z = A⁻¹ * M at hz
    rw [hz]
    group
  have hm : M 1 0 = 0 := by
    rw [hM]
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar, h10]
  have hh := congrArg (adeleEval F p) hm
  cases p with
  | inl w => exact hh
  | inr q => exact hh

theorem raw_borel_finite (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (ha : rawGlobal (R := R) a ∈ KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12)
    (q : KPFinitePlace F) :
    KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (a (Sum.inr q)) ∈
      KPKirillovGenuineSectionCharts.P F R.A.zeta12 R.A.primitive_zeta12 q := by
  refine ⟨(a (Sum.inr q)).g, ?_, raw_borel_lower10 (R := R) a ha (Sum.inr q)⟩
  rfl

theorem exists_raw_borel (b : KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12) :
    ∃ a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12,
      rawGlobal (R := R) a = b.val ∧ ∀ q : KPFinitePlace F,
      KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (a (Sum.inr q)) ∈
        KPKirillovGenuineSectionCharts.P F R.A.zeta12 R.A.primitive_zeta12 q := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective b.val
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective g
  have he : rawGlobal (R := R) a = b.val := by
    change QuotientGroup.mk (QuotientGroup.mk a) = b.val
    rw [ha, hg]
  refine ⟨a, he, ?_⟩
  intro q
  exact raw_borel_finite (R := R) a (he.symm ▸ b.property) q
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.ArchimedeanExteriorTransport
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance archExteriorDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

def archPlaces : Finset (KPHilbert.Place F) := Finset.univ.image Sum.inl

def archRaw (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) :=
  WildRestrictedTruncation.truncate _ (compact F R.A.zeta12 R.A.primitive_zeta12) a (archPlaces (F := F))

def finiteRaw (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) := (archRaw (R := R) a)⁻¹ * a

theorem archRaw_finite (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (q : KPFinitePlace F) : archRaw (R := R) a (Sum.inr q) = 1 := by
  change (if Sum.inr q ∈ archPlaces (F := F) then a (Sum.inr q) else 1) = 1
  simp [archPlaces]

theorem finiteRaw_arch (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (w : InfinitePlace F) : finiteRaw (R := R) a (Sum.inl w) = 1 := by
  change (if Sum.inl w ∈ archPlaces (F := F) then a (Sum.inl w) else 1)⁻¹ * a (Sum.inl w) = 1
  simp [archPlaces]

theorem finiteRaw_finite (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (q : KPFinitePlace F) : finiteRaw (R := R) a (Sum.inr q) = a (Sum.inr q) := by
  change (archRaw (R := R) a (Sum.inr q))⁻¹ * a (Sum.inr q) = _
  rw [archRaw_finite, inv_one, one_mul]

theorem raw_arch_finite_split (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12) :
    rawGlobal (R := R) (archRaw a) * rawGlobal (R := R) (finiteRaw a) = rawGlobal (R := R) a := by
  rw [← map_mul]
  apply congrArg (rawGlobal (R := R))
  exact mul_inv_cancel_left (archRaw a) a

def JointArchExterior (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) : Prop :=
  ∀ h : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12,
    (∀ q : KPFinitePlace F, h (Sum.inr q) = 1) →
    ∀ (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12),
      (∀ w : InfinitePlace F, a (Sum.inl w) = 1) → ∃ c : ℂ,
      ∀ z : AmbientTensor F W (fiber D W),
        fourier R D.sources.dq (globalMap D W s hW x z)
          (rawGlobal (R := R) h * rawGlobal (R := R) a) =
        c * fourier R D.sources.dq (globalMap D W s hW x z) (rawGlobal (R := R) a)

theorem joint_kernel_all_borel_of_arch_exterior (D : TensorDetected R N)
    (W : Finset (KPFinitePlace F)) (s : RestrictedTensorSimple.Level D.bad)
    (hW : places W ⊆ s.val) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (ht : ∀ q : KPFinitePlace F, Sum.inr q ∉ places W →
      WildCurrentTameExterior.tameSlot (Sum.inr q))
    (H : JointArchExterior D.toTensorActions W s hW x)
    (f : ∀ v, ScalarSections F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) v)
    (e : JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W (character W)
      (fiber D.toTensorActions W) (action D.toTensorActions W))
    (he : WildCurrentJointForm.jointForm D.toTensorActions W s hW x e = 0)
    (b : KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12) :
    fourier R D.sources.dq (globalMap D.toTensorActions W s hW x
      (tensorEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
        (depth (R := R) W) (depth_valid (R := R) W) (character W)
        (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W)
        (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e))) b.val = 0 := by
  let u := tensorEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
    (depth (R := R) W) (depth_valid (R := R) W) (character W)
    (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W)
    (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e)
  let θ : Functions R := globalMap D.toTensorActions W s hW x u
  let a := Classical.choose (exists_raw_borel (R := R) b)
  have ha := (Classical.choose_spec (exists_raw_borel (R := R) b)).1
  have hb := (Classical.choose_spec (exists_raw_borel (R := R) b)).2
  let hfactor := H (archRaw (R := R) a) (archRaw_finite (R := R) a)
    (finiteRaw (R := R) a) (finiteRaw_arch (R := R) a)
  let c := Classical.choose hfactor
  have hc := Classical.choose_spec hfactor
  have hfinite := joint_kernel_finite_raw D W s hW x hx ht (finiteRaw (R := R) a)
    (finiteRaw_arch (R := R) a) (fun q ↦ by simpa only [finiteRaw_finite (R := R)] using hb q.val) f e he
  have hzero : fourier R D.sources.dq θ
      (rawGlobal (R := R) (archRaw a) * rawGlobal (R := R) (finiteRaw a)) = 0 := by
    exact (hc u).trans
      ((congrArg (fun t : ℂ ↦ c * t) hfinite).trans (mul_zero c))
  calc
    _ = fourier R D.sources.dq θ (rawGlobal (R := R) a) := congrArg (fourier R D.sources.dq θ) ha.symm
    _ = fourier R D.sources.dq θ
        (rawGlobal (R := R) (archRaw a) * rawGlobal (R := R) (finiteRaw a)) :=
      congrArg (fourier R D.sources.dq θ) (raw_arch_finite_split (R := R) a).symm
    _ = 0 := hzero
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.TensorGeneratorKernelVanishing
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance jointEliminationDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem linear_zero_of_tensor_generators {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    {A B : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]
    (L : ((⨂[ℂ] i, V i) ⊗[ℂ] A) →ₗ[ℂ] B)
    (h : ∀ f e, L (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e) = 0)
    (z : (⨂[ℂ] i, V i) ⊗[ℂ] A) : L z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact L.map_zero
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul f e =>
    induction f using PiTensorProduct.induction_on with
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_zero]
    | smul_tprod c f => simp only [← TensorProduct.smul_tmul', map_smul, h f e, smul_zero]

variable (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)

def jointImage (E : Submodule ℂ (JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W
      (character W) (fiber D.toTensorActions W) (action D.toTensorActions W))) :
    InducedTensor F R.A.zeta12 R.A.primitive_zeta12 W (depth (R := R) W)
      (character W) (fiber D.toTensorActions W) (action D.toTensorActions W) E →ₗ[ℂ] Functions R :=
  (globalMap D.toTensorActions W s hW x).comp
    (subspaceEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (depth_valid (R := R) W) (character W)
      (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W) E)

theorem induced_image_zero_of_arch_exterior
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (ht : ∀ q : KPFinitePlace F, Sum.inr q ∉ places W → WildCurrentTameExterior.tameSlot (Sum.inr q))
    (H : JointArchExterior D.toTensorActions W s hW x) (q : W)
    (E : Submodule ℂ (JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W
      (character W) (fiber D.toTensorActions W) (action D.toTensorActions W)))
    (hE : E ≤ (WildCurrentJointForm.jointForm D.toTensorActions W s hW x).ker)
    (z : InducedTensor F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) (fiber D.toTensorActions W) (action D.toTensorActions W) E) :
    jointImage D W s hW x E z = 0 := by
  let L := jointImage D W s hW x E
  change L z = 0
  have hp (f : ∀ v, ScalarSections F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) v) (e : E) :
      L (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e) = 0 := by
    apply globalMap_image_zero_of_all_borel D.toTensorActions W s hW x E q
      (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e)
    intro b
    exact joint_kernel_all_borel_of_arch_exterior D W s hW x hx ht H f e.val (hE e.property) b
  exact linear_zero_of_tensor_generators L hp z

end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.JointFormFaithfulness
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance jointFaithfulnessDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)

theorem detected_coordinates_nonzero
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0) :
    ∀ p, x p ≠ 0 := fun p hp ↦
  hx ((coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s).map_coord_zero p hp)

theorem globalMap_injective_detected
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0) :
    Function.Injective (globalMap D.toTensorActions W s hW x) :=
  (WildCurrentInsertion.insertion_injective D s x (detected_coordinates_nonzero D s x hx)
    (places W) hW).comp (reindex D.toTensorActions W).injective

theorem subspace_pure_fixedCoefficient
    (E : Submodule ℂ (JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W
      (character W) (fiber D.toTensorActions W) (action D.toTensorActions W)))
    (f : ∀ v, ScalarSections F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) v) (e : E) :
    subspaceEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (depth_valid (R := R) W) (character W)
      (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W) E
      (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e) =
    KPWildNormalizedCoefficientInsertion.fixedCoefficientMap F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (depth_valid (R := R) W) (character W)
      (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W) f e.val := rfl

theorem jointImage_apply
    (E : Submodule ℂ (JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W
      (character W) (fiber D.toTensorActions W) (action D.toTensorActions W)))
    (z : InducedTensor F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) (fiber D.toTensorActions W) (action D.toTensorActions W) E) :
    jointImage D W s hW x E z = globalMap D.toTensorActions W s hW x
      (subspaceEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
        (depth (R := R) W) (depth_valid (R := R) W) (character W)
        (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W) E z) := by
  dsimp only [jointImage, LinearMap.comp_apply]

theorem jointForm_injective_of_arch_exterior
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (ht : ∀ q : KPFinitePlace F, Sum.inr q ∉ places W → WildCurrentTameExterior.tameSlot (Sum.inr q))
    (H : JointArchExterior D.toTensorActions W s hW x) (q : W) :
    Function.Injective (WildCurrentJointForm.jointForm D.toTensorActions W s hW x) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro e he
  have hg := globalMap_injective_detected D W s hW x hx
  let f := Classical.choose (exists_fixed_injective D.toTensorActions W)
  have hi := (Classical.choose_spec (exists_fixed_injective D.toTensorActions W)).2
  let E := (WildCurrentJointForm.jointForm D.toTensorActions W s hW x).ker
  let eE : E := ⟨e, he⟩
  have hz := induced_image_zero_of_arch_exterior D W s hW x hx ht H q E le_rfl
    (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] eE)
  let j := KPWildNormalizedCoefficientInsertion.fixedCoefficientMap F R.A.zeta12 R.A.primitive_zeta12 W
    (depth (R := R) W) (depth_valid (R := R) W) (character W)
    (fiber D.toTensorActions W) (action D.toTensorActions W) (localData D.toTensorActions W) f
  have hgj : globalMap D.toTensorActions W s hW x (j e) = 0 := by
    have hpin := subspace_pure_fixedCoefficient D W E f eE
    have hzpin := jointImage_apply D W s hW x E (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] eE)
    exact (congrArg (globalMap D.toTensorActions W s hW x) hpin).symm.trans (hzpin.symm.trans hz)
  have hj : j e = 0 := hg (hgj.trans (map_zero _).symm)
  exact hi (hj.trans (map_zero j).symm)
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorTensorPeriods
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

local notation "V" => actualLocal R D.finiteData
local notation "Core" => RestrictedTensorSimple.Core V D.references D.bad

theorem tensor_period_integrable (x : Core) (g : Group R) :
    Integrable (fun q => D.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  exact FourierContinuation.sameResidue_period_integrable T (D.core_same_residue x) g

def tensorPeriod (g : Group R) : Core →ₗ[ℂ] ℂ where
  toFun x := fourier R Q.dq (D.coreMap x) g
  map_add' x y := by
    simp only [map_add, MomentSources.fourier, Pi.add_apply, add_mul]
    exact integral_add (tensor_period_integrable R D x g) (tensor_period_integrable R D y g)
  map_smul' c x := by
    simp only [map_smul, MomentSources.fourier, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _

def finitePeriodLift (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) : Group R :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)

def finiteSlotPeriod (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, V p) (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (g : Group R) : V (Sum.inr q) →ₗ[ℂ] ℂ :=
  (tensorPeriod R D g).comp
    ((RestrictedTensorSimple.stageInclusion V D.references D.bad s).comp
      ((PiTensorProduct.tprod ℂ).toLinearMap x ⟨Sum.inr q, hq⟩))

theorem tensor_finite_translate (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, V p) (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (g : Group R) :
    fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion V D.references D.bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
          (D.finiteData q).haar (D.finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩)))))) g =
    fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion V D.references D.bad s
      (PiTensorProduct.tprod ℂ x))) (g * finitePeriodLift R q a) := by
  have hi := tensor_period_integrable R D
    (RestrictedTensorSimple.stageInclusion V D.references D.bad s (PiTensorProduct.tprod ℂ x))
    (g * finitePeriodLift R q a)
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with t
  rw [D.finite_intertwining, mul_assoc]
  rfl

def exteriorTrace (q : KPFinitePlace F) : Multiplicative (q.adicCompletion F) →ₜ* ℂˣ where
  toFun t := Circle.toUnits (localFiniteCharacter F q t.toAdd)
  map_one' := by simp
  map_mul' := by intro x y; simp [AddChar.map_add_eq_mul]
  continuous_toFun := by
    have hc : Continuous (Circle.toUnits : Circle → ℂˣ) := by
      rw [Units.continuous_iff]
      constructor
      · exact continuous_subtype_val
      · change Continuous (fun z : Circle => (z : ℂ)⁻¹)
        exact continuous_subtype_val.inv₀ (fun z : Circle => Circle.coe_ne_zero z)
    exact hc.comp ((continuous_localFiniteCharacter F q).comp continuous_toAdd)

@[simp] theorem exteriorTrace_coe (q : KPFinitePlace F) (t : Multiplicative (q.adicCompletion F)) :
    (exteriorTrace (F := F) q t : ℂ) = (localFiniteCharacter F q t.toAdd : ℂ) := rfl

theorem exteriorTrace_ne_one (q : KPFinitePlace F) :
    (exteriorTrace (F := F) q).toMonoidHom ≠ 1 := by
  intro h
  apply one_ne_zero (α := q.adicCompletion F)
  apply (localFiniteCharacter_nondegenerate F q 1).mp
  intro z
  have he := congrArg (fun χ : Multiplicative (q.adicCompletion F) →* ℂˣ =>
    (χ (Multiplicative.ofAdd z) : ℂ)) h
  apply Subtype.ext
  change (localFiniteCharacter F q z : ℂ) = 1 at he
  simpa only [one_mul, Circle.coe_one] using he

theorem finiteSlotPeriod_root (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, V p) (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (g : Group R)
    (hg : ∀ t : q.adicCompletion F, Commute g (finitePeriodLift R q
      (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t)))
    (t : q.adicCompletion F) (b : V (Sum.inr q)) :
    finiteSlotPeriod R D s x q hq g
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b) =
      (localFiniteCharacter F q t : ℂ) * finiteSlotPeriod R D s x q hq g b := by
  let i : s.val := ⟨Sum.inr q, hq⟩
  let y := Function.update x i b
  let c := RestrictedTensorSimple.stageInclusion V D.references D.bad s (PiTensorProduct.tprod ℂ y)
  have he := tensor_finite_translate R D s y q hq
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) g
  have hu : Function.update y i
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) (y i)) =
      Function.update x i
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
          (D.finiteData q).haar (D.finiteData q).haar_integer
          (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b) := by
    simp [y]
  simp only [finiteSlotPeriod, LinearMap.comp_apply, tensorPeriod, LinearMap.coe_mk,
    AddHom.coe_mk, MultilinearMap.toLinearMap_apply]
  change MomentSources.fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion V
    D.references D.bad s (PiTensorProduct.tprod ℂ (Function.update x i
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b))))) g = _
  rw [← hu]
  unfold KPPGLLocalCover.N at he ⊢
  dsimp only [i] at hu ⊢
  rw [he, (hg t).eq]
  unfold finitePeriodLift
  rw [ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R]
  letI := Q.quotientHaar
  have h := ExteriorWhittakerValues.StoredWhittaker.fourier_left_root R Q.dq (D.coreMap c)
    (ExteriorWhittakerValues.StoredWhittaker.core_rational_root R D c)
    (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t) g
    (tensor_period_integrable R D c g)
  have ht : adelicTraceQuotientCharacter F (QuotientAddGroup.mk
      (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t)) = localFiniteCharacter F q t :=
    (adelicTraceQuotientCharacter_mk F _).trans (adelicTraceCharacter_finite_single F q t)
  rw [ht] at h
  exact h

theorem finiteSlotPeriod_exterior (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, V p) (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (htame : (3 : (ValuativeRel.valuation (q.adicCompletion F)).integer) ∉
      IsLocalRing.maximalIdeal (ValuativeRel.valuation (q.adicCompletion F)).integer)
    (href : D.ell (Sum.inr q) (D.references (Sum.inr q)) = 1)
    (g : Group R)
    (hg : ∀ t : q.adicCompletion F, Commute g (finitePeriodLift R q
      (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t)))
    (b : V (Sum.inr q)) :
    finiteSlotPeriod R D s x q hq g b = D.ell (Sum.inr q) b *
      finiteSlotPeriod R D s x q hq g (D.references (Sum.inr q)) := by
  let M := D.finiteData q
  let ρ := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    q M.inducing M.inducing.polarization M.haar M.haar_integer
  let W := RootEquivariantMaps ρ (KPLocalJacquetImage.root M.inducing.borel)
    (exteriorTrace (F := F) q).toMonoidHom ℂ
  have hroot (t : Multiplicative (q.adicCompletion F)) :
      KPLocalJacquetImage.root M.inducing.borel t =
        KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t.toAdd := by
    exact (M.inducing.openCell M.inducing.polarization).upper_eq t.toAdd
  have he : D.ell (Sum.inr q) ∈ W := by
    intro t v
    rw [hroot]
    change D.ell (Sum.inr q) (ρ
      (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t.toAdd) v) =
      (localFiniteCharacter F q t.toAdd : ℂ) * D.ell (Sum.inr q) v
    simpa only [CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter] using
      ExteriorWhittakerValues.StoredWhittaker.ell_finite_root R D q t.toAdd v
  have hl : finiteSlotPeriod R D s x q hq g ∈ W := by
    intro t v
    rw [hroot]
    exact finiteSlotPeriod_root R D s x q hq g hg t.toAdd v
  have hr : Module.rank ℂ W ≤ 1 := ExteriorWhittakerValues.ActualWhittaker.rank_le_one F R.A.zeta12
    R.A.primitive_zeta12 q M.inducing M.inducing.polarization M.haar M.haar_integer htame
    (exteriorTrace (F := F) q) (exteriorTrace_ne_one q)
  letI : Module.Finite ℂ W := Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.one_lt_aleph0)
  let e : W := ⟨D.ell (Sum.inr q), he⟩
  have hene : e ≠ 0 := by
    intro hz
    have h := congrArg (fun l : W => l.val (D.references (Sum.inr q))) hz
    change D.ell (Sum.inr q) (D.references (Sum.inr q)) = 0 at h
    rw [href] at h
    exact one_ne_zero h
  letI : Nontrivial W := ⟨⟨e, 0, hene⟩⟩
  have hdim : Module.finrank ℂ W = 1 := le_antisymm
    (Module.finrank_le_of_rank_le (by simpa using hr : Module.rank ℂ W ≤ (1 : ℕ)))
    (Module.finrank_pos (R := ℂ) (M := W))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hene
    (⟨finiteSlotPeriod R D s x q hq g, hl⟩ : W)
  have hh : c • D.ell (Sum.inr q) = finiteSlotPeriod R D s x q hq g := congrArg Subtype.val hc
  have hscalar : c = finiteSlotPeriod R D s x q hq g (D.references (Sum.inr q)) := by
    have h := LinearMap.congr_fun hh (D.references (Sum.inr q))
    simpa only [LinearMap.smul_apply, smul_eq_mul, href, mul_one] using h
  rw [← hh]
  simp only [LinearMap.smul_apply, smul_eq_mul, href, mul_one]
  exact mul_comm _ _

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Residues.ExteriorFourierDetection
section









noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
variable (N : MomentSources.TraceHaarTransport R)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "W" => MomentSources.actualLocal R (actualImageData R P C μ hμ)
local notation "V" => RestrictedTensorSimple.Core W (actualReference R P C μ hμ) (bad R.A P C)
local notation "dq" => KPWildKernelUpperBound.quotientHaar F
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

open ExteriorWhittakerValues.ActualShellNormalization
open scoped ValuativeRel
open ValuativeRel

theorem exterior_whittaker_comparison (p : ThetaBranch.ExteriorPrime R.A)
    (ell L : W (Sum.inr p.val) →ₗ[ℂ] ℂ)
    (hell : IsWhittaker F ζ hζ p.val (actualImageData R P C μ hμ p.val).inducing
      (C.polarization p.val) (μ p.val) (hμ p.val) (ExteriorWhittakerValues.ShellArithmetic.tracePsi p.val) ell)
    (hL : IsWhittaker F ζ hζ p.val (actualImageData R P C μ hμ p.val).inducing
      (C.polarization p.val) (μ p.val) (hμ p.val) (ExteriorWhittakerValues.ShellArithmetic.tracePsi p.val) L)
    (href : ell (actualReference R P C μ hμ (Sum.inr p.val)) = 1) :
    L = (L (actualReference R P C μ hμ (Sum.inr p.val))) • ell := by
  classical
  let M := actualImageData R P C μ hμ p.val
  let ρ := KPRankOneShellRepair.actualCanonicalImageRepresentation F ζ hζ p.val
    M.inducing M.inducing.polarization M.haar M.haar_integer
  let S₀ := RootEquivariantMaps ρ (KPLocalJacquetImage.root M.inducing.borel)
    (OrbitExpansion.exteriorTrace (F := F) p.val).toMonoidHom ℂ
  have hmem (l : W (Sum.inr p.val) →ₗ[ℂ] ℂ)
      (hl : IsWhittaker F ζ hζ p.val M.inducing M.inducing.polarization
        M.haar M.haar_integer (ExteriorWhittakerValues.ShellArithmetic.tracePsi p.val) l) : l ∈ S₀ := by
    intro t v
    change l (ImageAction F ζ hζ p.val M.inducing M.inducing.polarization M.haar M.haar_integer
      (M.inducing.borel.upperRoot t) v) = (localFiniteCharacter F p.val t.toAdd : ℂ) * l v
    convert hl t.toAdd v using 1
    · rfl
    · simp only [ExteriorWhittakerValues.ShellArithmetic.tracePsi, AddChar.coe_mk,
        CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter]
      rfl
  have h6 : IsUnit (6 : (valuation (p.val.adicCompletion F)).integer) :=
    (Valuation.integer.integers (valuation (p.val.adicCompletion F))).isUnit_iff_valuation_eq_one.mpr
      (by simpa only [map_ofNat] using ExteriorWhittakerValues.exterior_good_six p)
  have h3 : IsUnit (3 : (valuation (p.val.adicCompletion F)).integer) := by
    apply isUnit_of_mul_isUnit_right (x := (2 : (valuation (p.val.adicCompletion F)).integer))
    convert h6 using 1 <;> norm_num
  have ht3 : (3 : (valuation (p.val.adicCompletion F)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (p.val.adicCompletion F)).integer := by
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h3
  have hr : Module.rank ℂ S₀ ≤ 1 := ExteriorWhittakerValues.ActualWhittaker.rank_le_one F ζ hζ p.val
    M.inducing M.inducing.polarization M.haar M.haar_integer ht3
    (OrbitExpansion.exteriorTrace (F := F) p.val) (OrbitExpansion.exteriorTrace_ne_one p.val)
  letI : Module.Finite ℂ S₀ := Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.one_lt_aleph0)
  let e : S₀ := ⟨ell,hmem ell hell⟩
  have he : e ≠ 0 := by
    intro hz
    have hz' := congrArg (fun f : S₀ => f.val (actualReference R P C μ hμ (Sum.inr p.val))) hz
    change ell (actualReference R P C μ hμ (Sum.inr p.val)) = 0 at hz'
    rw [href] at hz'
    exact one_ne_zero hz'
  letI : Nontrivial S₀ := ⟨⟨e,0,he⟩⟩
  have hd : Module.finrank ℂ S₀ = 1 := le_antisymm
    (Module.finrank_le_of_rank_le (by simpa using hr : Module.rank ℂ S₀ ≤ (1:ℕ)))
    (Module.finrank_pos (R := ℂ) (M := S₀))
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd he (⟨L,hmem L hL⟩ : S₀)
  have hh : c • ell = L := congrArg Subtype.val hc
  have hv := LinearMap.congr_fun hh (actualReference R P C μ hμ (Sum.inr p.val))
  simp only [LinearMap.smul_apply,smul_eq_mul,href,mul_one] at hv
  rw [← hv]
  exact hh.symm

def actualSlotPeriod (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j:t.val, W j.val) (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val) :
    W (Sum.inr q) →ₗ[ℂ] ℂ :=
  (KPFrozenDetection.stagePeriod W (actualReference R P C μ hμ) (bad R.A P C)
    (actualCoreFourier R P C μ hμ N 1) t).toLinearMap x ⟨Sum.inr q,hq⟩

theorem actualSlotPeriod_whittaker (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j:t.val, W j.val) (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val) :
    IsWhittaker F ζ hζ q (actualImageData R P C μ hμ q).inducing
      (C.polarization q) (μ q) (hμ q) (ExteriorWhittakerValues.ShellArithmetic.tracePsi q)
      (actualSlotPeriod R P C μ hμ N t x q hq) := by
  intro z b
  let M := actualImageData R P C μ hμ q
  have hr := (M.inducing.openCell M.inducing.polarization).upper_eq z
  change actualSlotPeriod R P C μ hμ N t x q hq
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F ζ hζ q M.inducing
      M.inducing.polarization (μ q) (hμ q) (M.inducing.borel.upperRoot (Multiplicative.ofAdd z)) b) = _
  rw [hr]
  have he := actualCoreFourier_stage_upper R P C μ hμ N t q hq z
    (Function.update x ⟨Sum.inr q,hq⟩ b)
  simp only [Function.update_self,Function.update_idem] at he
  change actualCoreFourier R P C μ hμ N 1
    (RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ) (bad R.A P C) t
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F ζ hζ q M.inducing
          M.inducing.polarization (μ q) (hμ q) (KPPGLLocalCover.N F ζ hζ (Sum.inr q) z) b)))) = _
  rw [he]
  congr 1
  change (adelicTraceQuotientCharacter F (QuotientAddGroup.mk
    (KPRationalAdelicSplitting.localAdele F (Sum.inr q) z)) : ℂ) = _
  exact congrArg (fun a : Circle => (a:ℂ))
    (((adelicTraceQuotientCharacter_mk F _).trans
      (adelicTraceCharacter_finite_single F q z)).trans
      (congrArg (fun c : AddChar (q.adicCompletion F) Circle => c z)
        (CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter q)).symm)

def actualExteriorEll (hC : C.exceptional = R.A.Sf) (v : KPHilbert.Place F) : W v →ₗ[ℂ] ℂ :=
  match v with
  | Sum.inl _ => 0
  | Sum.inr q => if h : q ∉ R.A.Sf then
      (actualReference_normalized_whittaker R P C μ hμ hC ⟨q,h⟩).choose else 0

theorem actualExteriorEll_normalized (hC : C.exceptional = R.A.Sf)
    (v : KPHilbert.Place F) (hv : v ∉ bad R.A P C) :
    actualExteriorEll R P C μ hμ hC v (actualReference R P C μ hμ v) = 1 := by
  cases v with
  | inl q => exact False.elim (hv (by simp [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad]))
  | inr q =>
    have hq : q ∉ R.A.Sf := by
      simpa only [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad,
        Finset.inr_mem_disjSum,hC] using hv
    simp only [actualExteriorEll,dif_pos hq]
    exact (actualReference_normalized_whittaker R P C μ hμ hC ⟨q,hq⟩).choose_spec.2

theorem actualExteriorEll_slot (hC : C.exceptional = R.A.Sf)
    (t : RestrictedTensorSimple.Level (bad R.A P C)) (j : t.val)
    (hj : j.val ∉ bad R.A P C) (x : ∀ i:t.val, W i.val) (a : W j.val) :
    KPFrozenDetection.stagePeriod W (actualReference R P C μ hμ) (bad R.A P C)
      (actualCoreFourier R P C μ hμ N 1) t (Function.update x j a) =
    KPFrozenDetection.stagePeriod W (actualReference R P C μ hμ) (bad R.A P C)
      (actualCoreFourier R P C μ hμ N 1) t
      (Function.update x j (actualReference R P C μ hμ j.val)) *
      actualExteriorEll R P C μ hμ hC j.val a := by
  rcases j with ⟨v,hv⟩
  cases v with
  | inl q => exact False.elim (hj (by simp [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad]))
  | inr q =>
    have hq : q ∉ R.A.Sf := by
      simpa only [bad,KPGlobalResidualConstruction.ScalarAbsorption.fullBad,
        Finset.inr_mem_disjSum,hC] using hj
    have hell := (actualReference_normalized_whittaker R P C μ hμ hC ⟨q,hq⟩).choose_spec.1
    have hc := exterior_whittaker_comparison R P C μ hμ ⟨q,hq⟩
      (actualExteriorEll R P C μ hμ hC (Sum.inr q))
      (actualSlotPeriod R P C μ hμ N t x q hv)
      (by simpa only [actualExteriorEll,dif_pos hq] using hell)
      (actualSlotPeriod_whittaker R P C μ hμ N t x q hv)
      (actualExteriorEll_normalized R P C μ hμ hC (Sum.inr q) hj)
    exact LinearMap.congr_fun hc a

theorem actualCoreFourier_detected_initial (hC : C.exceptional = R.A.Sf)
    (z : V) (hz : actualCoreFourier R P C μ hμ N 1 z ≠ 0) :
    ∃ x : ∀ j : bad R.A P C, W j.val,
      actualCoreFourier R P C μ hμ N 1
        (RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ)
          (bad R.A P C) ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ x)) ≠ 0 := by
  exact KPFrozenDetection.detected_initial_of_exterior_comparison W
    (actualReference R P C μ hμ) (bad R.A P C) (actualCoreFourier R P C μ hμ N 1)
    (actualExteriorEll R P C μ hμ hC) (actualExteriorEll_normalized R P C μ hμ hC)
    (by
      intro s j hj x a
      convert actualExteriorEll_slot R P C μ hμ N hC s j hj x a using 1 <;> congr 4 <;> exact Subsingleton.elim _ _) z hz
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Nonvanishing.CoreFourierCoefficient
section







noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
variable (N : MomentSources.TraceHaarTransport R)
set_option backward.isDefEq.respectTransparency false

theorem exists_initial_actualCoreFourier_ne_zero (hC : C.exceptional = R.A.Sf) :
    ∃ x : ∀ j : bad R.A P C, MomentSources.actualLocal R (actualImageData R P C μ hμ) j.val,
      actualCoreFourier R P C μ hμ N 1
        (RestrictedTensorSimple.stageInclusion
          (MomentSources.actualLocal R (actualImageData R P C μ hμ)) (actualReference R P C μ hμ)
          (bad R.A P C) ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ x)) ≠ 0 := by
  obtain ⟨z,hz⟩ := exists_actualCoreFourier_one_ne_zero R P C μ hμ N
  exact actualCoreFourier_detected_initial R P C μ hμ N hC z hz
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Nonvanishing.PlusSectionFourierCoefficient
section






noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
variable (N : MomentSources.TraceHaarTransport R)
set_option backward.isDefEq.respectTransparency false

include μ hμ N in
theorem exists_initial_plus_fourier_ne_zero (hC : C.exceptional = R.A.Sf) :
    ∃ x : ∀ j : bad R.A P C, Plus R.A P C j.val,
      MomentSources.fourier R (KPWildKernelUpperBound.quotientHaar F)
        (coreResidue R P C (RestrictedTensorSimple.stageInclusion
          (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
          ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ x))) 1 ≠ 0 := by
  obtain ⟨y,hy⟩ := exists_initial_actualCoreFourier_ne_zero R P C μ hμ N hC
  choose x hx using fun j : bad R.A P C =>
    TensorActionSource.sourceQuotient_surjective R (actualImageData R P C μ hμ) j.val (y j)
  refine ⟨x, ?_⟩
  have he : TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ)
      (bad R.A P C) (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ y := by
    rw [TensorActionSource.sourceStageQuotient, PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext hx)
  change MomentSources.fourier R (KPWildKernelUpperBound.quotientHaar F)
    (actualCoreResidue R P C μ hμ N _) 1 ≠ 0 at hy
  rw [← he, actualCoreResidue_source_stage] at hy
  exact hy
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Nonvanishing.NormalizedFourierCoefficient
section






noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem exists_initial_plus_fourier_ne_zero_normalized (N : MomentSources.TraceHaarTransport R)
    (hC : C.exceptional = R.A.Sf) :
    ∃ x : ∀ j : bad R.A P C, Plus R.A P C j.val,
      MomentSources.fourier R (KPWildKernelUpperBound.quotientHaar F)
        (coreResidue R P C (RestrictedTensorSimple.stageInclusion
          (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
          ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ x))) 1 ≠ 0 := by
  let μ := fun q : KPFinitePlace F => Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  letI : ∀ q, (μ q).IsAddHaarMeasure := fun q => inferInstance
  exact exists_initial_plus_fourier_ne_zero R P C μ
    (fun _ => Measure.addHaarMeasure_self) N hC
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RepeatedTensorSourcesAndFiniteLevel
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming refinedLevel → refinedLevel
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming refinedLevel_le → refinedLevel_le
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

theorem coreFlatInsertion_common_level (x : V) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12,
      ∀ z g u, u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 J →
        (coreFlatInsertion R P C x).val z (g * u) = (coreFlatInsertion R P C x).val z g := by
  obtain ⟨J,hJ⟩ := quotientCoreValue_uniform_level R.A P C x
  refine ⟨refinedLevel R P C J, ?_⟩
  intro z g u hu
  change Complex.exp _ * quotientCoreEvaluator R.A P C x (g * u) =
    Complex.exp _ * quotientCoreEvaluator R.A P C x g
  rw [height_compact R g ⟨u,refinedLevel_le R P C J hu⟩,
    hJ g u (Subgroup.map_mono inf_le_left hu)]

def repeatedCoreSources (x : V)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C x).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C x).val z g) : AdmissibleFlatSources R where
  K := fullProductCompact R
  iwasawa := full_product_compact_iwasawa R
  flat := fun _ => asLiteralFlat (coreFlatInsertion R P C x)
  finite_companions := by
    letI := SArithmeticData.sunitSixthPowerQuotient_finite F R.A
    exact Finite.of_equiv (PowerQuotient R.A.Rˣ 6)
      (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv R.A.U R.A.Rˣ 6 R.A.unitEquiv).symm.toEquiv
  level := (coreFlatInsertion_common_level R P C x).choose
  common_level := fun _ => (coreFlatInsertion_common_level R P C x).choose_spec
  ordinary := fun _ z => induced_ordinary_central_covariance R z _
    ((coreFlatInsertion R P C x).property.1 z)
  exterior_spherical := fun _ => hspherical
  dq := KPWildKernelUpperBound.quotientHaar F
  quotientHaar := inferInstance
  probability := by
    exact Measure.addHaarMeasure_self (K₀ := ⊤)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RepeatedCorePeriod
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

theorem exists_repeated_core_period_source
    (hR : RootAligned R) (N : TraceHaarTransport R) (x : V)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C x).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C x).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x) 1 ≠ 0) :
    ∃ D : NonDegenerate.PeriodSource R N,
      (∀ v, D.realization.theta v = coreResidue R P C x) ∧
      (∀ v, (D.sources.flat v).val = (coreFlatInsertion R P C x).val) := by
  let Q := repeatedCoreSources R P C x hspherical
  let B : JointRootAlignedSources R N := ⟨hR,N,rfl,Q⟩
  obtain ⟨T⟩ := SharedSource.selected_realization_exists  R B
  have hp : ∀ v, T.theta v = coreResidue R P C x := by
    intro v
    exact ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).residue_selected T v).symm
  let D : NonDegenerate.PeriodSource R N := {
    toJointRealizedFlatSources := ⟨B,T⟩
    probe := 1
    coefficient := fourier R Q.dq (T.theta 1) 1
    coefficient_ne := by rw [hp]; exact hx
    period_limit := fourier_residue_tendsto T 1 1 }
  exact ⟨D,hp,fun _ => rfl⟩
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Sources.FaithfulConstruction
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

include μ hμ in
theorem exists_faithful_from_initial_plus
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0) :
    Nonempty (NonDegenerate.Faithful R N) := by
  let t : RestrictedTensorSimple.Level (bad R.A P C) := ⟨bad R.A P C,le_rfl⟩
  let x := RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
    (bad R.A P C) t (PiTensorProduct.tprod ℂ u)
  obtain ⟨D,hD,hflat⟩ := exists_repeated_core_period_source R P C  hR N x hspherical hx
  let y : ∀ j : t.val, MomentSources.actualLocal R (actualImageData R P C μ hμ) j.val :=
    fun j => TensorActionSource.sourceQuotient R (actualImageData R P C μ hμ) j.val (u j)
  have hy : TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ)
      t.val (PiTensorProduct.tprod ℂ u) = PiTensorProduct.tprod ℂ y :=
    PiTensorProduct.map_tprod _ u
  refine ⟨{
    toDictionary := {
      toPeriodSource := D
      finiteData := actualImageData R P C μ hμ
      references := actualReference R P C μ hμ
      bad := bad R.A P C
      bad_exact := ?_
      scalarSlot := TensorSeedSource.scalarSlot R
      coreMap := actualCoreResidue R P C μ hμ N
      selected := fun _ => RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ y)
      selected_eq := ?_
      selected_frozen_stage := fun _ => ⟨t,y,rfl,rfl⟩ }
    core_injective := actualCoreResidue_injective R P C μ hμ N hC
    regular := actualCoreResidue_regular R P C μ hμ N }⟩
  · intro p
    cases p <;> simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad,hC]
  · intro v
    rw [← hy,actualCoreResidue_source_stage]
    exact (hD v).symm
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Sources.GeneratedConstruction
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

include μ hμ in
theorem exists_generated_from_initial_plus
    (hR : RootAligned R) (N : TraceHaarTransport R) (hC : C.exceptional = R.A.Sf)
    (u : ∀ j : bad R.A P C, Plus R.A P C j.val)
    (hspherical : ∀ z (p : KPFinitePlace F), p ∉ R.A.Sf →
      ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p),
        k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) →
      ∀ g, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))).val z g)
    (hx : fourier R (KPWildKernelUpperBound.quotientHaar F)
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _
        ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u))) 1 ≠ 0) :
    Nonempty (NonDegenerate.Generated R N) := by
  let t : RestrictedTensorSimple.Level (bad R.A P C) := ⟨bad R.A P C,le_rfl⟩
  let x := RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
    (bad R.A P C) t (PiTensorProduct.tprod ℂ u)
  obtain ⟨D,hD,hflat⟩ := exists_repeated_core_period_source R P C  hR N x hspherical hx
  let y : ∀ j : t.val, MomentSources.actualLocal R (actualImageData R P C μ hμ) j.val :=
    fun j => TensorActionSource.sourceQuotient R (actualImageData R P C μ hμ) j.val (u j)
  have hy : TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ)
      t.val (PiTensorProduct.tprod ℂ u) = PiTensorProduct.tprod ℂ y :=
    PiTensorProduct.map_tprod _ u
  let B : NonDegenerate.Faithful R N := {
    toDictionary := {
      toPeriodSource := D
      finiteData := actualImageData R P C μ hμ
      references := actualReference R P C μ hμ
      bad := bad R.A P C
      bad_exact := by
        intro p
        cases p <;> simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad,hC]
      scalarSlot := TensorSeedSource.scalarSlot R
      coreMap := actualCoreResidue R P C μ hμ N
      selected := fun _ => RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ y)
      selected_eq := by
        intro v
        rw [← hy,actualCoreResidue_source_stage]
        exact (hD v).symm
      selected_frozen_stage := fun _ => ⟨t,y,rfl,rfl⟩ }
    core_injective := actualCoreResidue_injective R P C μ hμ N hC
    regular := actualCoreResidue_regular R P C μ hμ N }
  have hn : HCGeneration.NativeSlotComparisons B :=
    actualCoreResidue_native_slots R P C μ hμ N
  exact ⟨HCGeneration.faithfulGeneratedOfNativeSlots B hn⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.SourceExistence
section








noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem current_period_source_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) : Nonempty (NonDegenerate.PeriodSource R N) := by
  obtain ⟨P,C,hP,hC⟩ := EisensteinReferenceSections.FrozenFibers.exists_model_fibers R.A R.classKilled
  obtain ⟨u,hu⟩ := exists_initial_plus_fourier_ne_zero_normalized R P C N hC
  let x := RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
    (bad R.A P C) ⟨bad R.A P C,le_rfl⟩ (PiTensorProduct.tprod ℂ u)
  obtain ⟨D,hD,hflat⟩ := exists_repeated_core_period_source R P C  hR N x
    (coreFlatInsertion_initial_exterior_spherical R P C hC (PiTensorProduct.tprod ℂ u)) hu
  exact ⟨D⟩
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Sources.FaithfulExistence
section








noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem current_faithful_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) : Nonempty (NonDegenerate.Faithful R N) := by
  obtain ⟨P,C,hP,hC⟩ := EisensteinReferenceSections.FrozenFibers.exists_model_fibers R.A R.classKilled
  obtain ⟨u,hu⟩ := exists_initial_plus_fourier_ne_zero_normalized R P C N hC
  let μ := fun q : KPFinitePlace F => Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  letI : ∀ q, (μ q).IsAddHaarMeasure := fun q => inferInstance
  exact exists_faithful_from_initial_plus R P C μ
    (fun _ => Measure.addHaarMeasure_self)  hR N hC u
    (coreFlatInsertion_initial_exterior_spherical R P C hC (PiTensorProduct.tprod ℂ u)) hu

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Sources.GeneratedExistence
section








noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem current_generated_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) : Nonempty (NonDegenerate.Generated R N) := by
  obtain ⟨P,C,hP,hC⟩ := EisensteinReferenceSections.FrozenFibers.exists_model_fibers R.A R.classKilled
  obtain ⟨u,hu⟩ := exists_initial_plus_fourier_ne_zero_normalized R P C N hC
  let μ := fun q : KPFinitePlace F => Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
  letI : ∀ q, (μ q).IsAddHaarMeasure := fun q => inferInstance
  exact exists_generated_from_initial_plus R P C μ
    (fun _ => Measure.addHaarMeasure_self)  hR N hC u
    (coreFlatInsertion_initial_exterior_spherical R P C hC (PiTensorProduct.tprod ℂ u)) hu

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RepeatedScalarRealization
section








noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open FourierContinuation
open FourierContinuation.LiteralSource MomentSources FourierContinuation.HCGeneration TensorActionSource KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actual_initial_repeated_realization
    (N : TraceHaarTransport R)
    (hR : RootAligned R) (hC : C.exceptional=R.A.Sf)
    (x : ∀j:E,W j.val) :
    ∃Q:AdmissibleFlatSources R, ∃T:Realization R Q, ∀v,
      T.theta v=actualCoreResidue R P C μ hμ N
        (RestrictedTensorSimple.stageInclusion W e E ⟨E,le_rfl⟩ (PiTensorProduct.tprod ℂ x)) := by
  choose u hu using fun j:E =>
    sourceQuotient_surjective R H j.val (x j)
  have he : sourceStageQuotient R H E (PiTensorProduct.tprod ℂ u)=PiTensorProduct.tprod ℂ x := by
    rw [sourceStageQuotient,PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext hu)
  let y := RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
    E ⟨E,le_rfl⟩ (PiTensorProduct.tprod ℂ u)
  let Q := repeatedCoreSources R P C y
    (coreFlatInsertion_initial_exterior_spherical R P C hC (PiTensorProduct.tprod ℂ u))
  let B : JointRootAlignedSources R N := ⟨hR,N,rfl,Q⟩
  obtain ⟨T⟩ := SharedSource.selected_realization_exists  R B
  refine ⟨Q,T,?_⟩
  intro v
  rw [←he,actualCoreResidue_source_stage]
  exact ((ownedLiteralResidueFamily (ThetaExpansion.full_product_compact_iwasawa R)).residue_selected T v).symm
end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NonzeroTensor.LieWordGeneration
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation.NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detected_hc_generated_dictionary_exists
    (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
    (prior : Nonempty (Faithful R N)) :
    ∃ D : Generated R N, D.coreMap (D.selected D.probe) ≠ 0 := by
  suffices h : Nonempty (Generated R N) by
    obtain ⟨D⟩ := h
    exact ⟨D, D.toDictionary.image_ne⟩
  obtain ⟨D⟩ := prior
  exact FourierContinuation.LiteralSource.current_generated_nonempty  R D.aligned N

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NonzeroTensor.ScalarInjectivityAndRegularity
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation.NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detected_faithful_dictionary_exists
    (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
    (prior : Nonempty (Dictionary R N)) :
    ∃ D : Faithful R N, D.coreMap (D.selected D.probe) ≠ 0 := by
  suffices h : Nonempty (Faithful R N) by
    obtain ⟨D⟩ := h
    exact ⟨D, D.toDictionary.image_ne⟩
  obtain ⟨D⟩ := prior
  exact FourierContinuation.LiteralSource.current_faithful_nonempty  R D.aligned N

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.PositiveTraceCoefficient
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation.NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem detected_period_source_exists
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (JointRealizedFlatSources R N)) :
    ∃ D : PeriodSource R N,
      fourier R D.sources.dq (D.realization.theta D.probe) 1 ≠ 0 ∧
      (D.sources.flat D.probe).val 0 ≠ 0 := by
  suffices h : Nonempty (PeriodSource R N) by
    obtain ⟨D⟩ := h
    exact ⟨D, D.detected, D.flat_ne⟩
  exact FourierContinuation.LiteralSource.current_period_source_nonempty  R hR N

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FirstRootSphericalSeedData
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure FirstRootSphericalSeed (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) where
  base : JointExteriorCoefficientSources R N
  neighborhood : ∀ p : R.A.Sf, Set (p.val.adicCompletion F)ˣ
  open_neighborhood : ∀ p, IsOpen (neighborhood p)
  one_neighborhood : ∀ p, (1 : (p.val.adicCompletion F)ˣ) ∈ neighborhood p
  spherical_near : ∀ v y, (∀ p, y.2 p ∈ neighborhood p) →
    fourier R base.sources.dq (base.realization.theta v) (diagonal R y) =
      firstRootSphericalProduct R y

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.Data
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem FirstRootCutoffs.shrink {R : PrincipalMellin.ActualRecipe S η}
    (B : FirstRootCutoffs R) (V : ∀ p : R.A.Sf, Set (p.val.adicCompletion F)ˣ)
    (hV : ∀ p, IsOpen (V p)) (h1 : ∀ p, (1 : (p.val.adicCompletion F)ˣ) ∈ V p) :
    ∃ B' : FirstRootCutoffs R, B'.exponent = B.exponent ∧
      (∀ p, B'.cutoff p ≤ B.cutoff p) ∧ (∀ p, (B'.cutoff p : Set _) ⊆ V p) := by
  have h p := ThetaFiniteCutoff.PhaseSublevels.small_sixth_power_congruence F p.val
    ((B.cutoff p : Set _) ∩ V p) ((B.open_cutoff p).inter (hV p))
    ⟨(B.cutoff p).one_mem, h1 p⟩
  choose H U hHc hHo hUc hUo hsub hsix hint hmem using h
  let B' : FirstRootCutoffs R := {
    exponent := B.exponent
    sign := B.sign
    cutoff := U
    open_cutoff := hUo
    compact_cutoff := hUc
    sixth := fun p z hz => hsix p hz
    congruence := H
    open_congruence := hHo
    compact_congruence := hHc
    congruence_exact := hmem
    branch_exact := fun v y hy => B.branch_exact v y (fun p => (hsub p (hy p)).1) }
  exact ⟨B', rfl, fun p z hz => (hsub p hz).1, fun p z hz => (hsub p hz).2⟩

structure FirstRootProjected (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R) where
  cutoffs : FirstRootCutoffs R
  exponent_exact : cutoffs.exponent = B.exponent
  cutoff_le : ∀ p, cutoffs.cutoff p ≤ B.cutoff p
  cutoff_neighborhood : ∀ p, (cutoffs.cutoff p : Set _) ⊆ A.neighborhood p
  base : JointExteriorCoefficientSources R N
  radial : ∀ v y, fourier R base.sources.dq (base.realization.theta v) (diagonal R y) =
    firstRootRadialProfile R cutoffs y

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RootDerivativeAutomorphyAndIntegrability
section










noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem smooth_add (f h : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hh : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 h) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (f + h) := by
  obtain ⟨U, hU⟩ := hf.2.2
  obtain ⟨V, hV⟩ := hh.2.2
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  let W : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12 :=
    ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
  refine ⟨hf.1.add hh.1, fun g => (hf.2.1 g).add (hh.2.1 g), W, ?_⟩
  intro g u hu
  obtain ⟨a, ha, heu⟩ := hu
  have huU : u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U :=
    ⟨a, ha.1, heu⟩
  have huV : u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 V :=
    ⟨a, ha.2, heu⟩
  simp only [Pi.add_apply, hU g u huU, hV g u huV]

theorem smooth_smul (c : ℂ) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (c • f) := by
  obtain ⟨U, hU⟩ := hf.2.2
  exact ⟨continuous_const.smul hf.1, fun g => contDiffOn_const.smul (hf.2.1 g),
    U, fun g u hu => by simp only [Pi.smul_apply, hU g u hu]⟩

theorem upperLieDerivative_left_invariant (w : InfinitePlace F) (b : Bool)
    (f : Functions R) (a : Group R) (ha : ∀ g, f (a * g) = f g) :
    ∀ g, upperLieDerivative R w b f (a * g) = upperLieDerivative R w b f g := by
  intro g
  change deriv (fun t => f ((a * g) * upperCurve R w b t)) 0 =
    deriv (fun t => f (g * upperCurve R w b t)) 0
  simp_rw [mul_assoc, ha]

theorem firstRootLocalDerivative_smooth (w : InfinitePlace F) (e : ℤ) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (firstRootLocalDerivative R w e f) := by
  exact smooth_smul R _ _ (smooth_add R _ _ (upperLieDerivative_smooth R w false f hf)
    (smooth_smul R _ _ (upperLieDerivative_smooth R w true f hf)))

theorem firstRootLocalDerivative_left_invariant (w : InfinitePlace F) (e : ℤ)
    (f : Functions R) (a : Group R) (ha : ∀ g, f (a * g) = f g) :
    ∀ g, firstRootLocalDerivative R w e f (a * g) = firstRootLocalDerivative R w e f g := by
  intro g
  simp only [firstRootLocalDerivative, Pi.smul_apply, Pi.add_apply,
    upperLieDerivative_left_invariant R w false f a ha g,
    upperLieDerivative_left_invariant R w true f a ha g]

theorem firstRootList_regular (B : FirstRootCutoffs R) (l : List (InfinitePlace F))
    (f : Functions R) (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g) :
    let h := l.foldr (fun w h => firstRootLocalDerivative R w (B.exponent w) h) f
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 h ∧
      ∀ γ g, h (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = h g := by
  induction l with
  | nil => exact ⟨hf, hr⟩
  | cons w l ih =>
    exact ⟨firstRootLocalDerivative_smooth R w _ _ ih.1,
      fun γ => firstRootLocalDerivative_left_invariant R w _ _ _ (ih.2 γ)⟩

theorem integrand_mk (f : Functions R)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (x : KPAdeles F) (g : Group R) :
    f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (QuotientAddGroup.mk x : KPAdditiveQuotient F)) * g) =
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) := by
  obtain ⟨r, he⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) x
  obtain ⟨t, ht⟩ := r.property
  rw [he, ← ht, add_comm, KPGlobalTorusFunctionData.N_add, mul_assoc,
    ← KPLiteralExceptionalResidue.rationalLift_unipotent, hr]

theorem integrand_continuous (f : Functions R) (hf : Continuous f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (g : Group R) : Continuous (fun q : KPAdditiveQuotient F =>
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  apply (QuotientAddGroup.isQuotientMap_mk (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
  convert hf.comp
    ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F R.A.zeta12 R.A.primitive_zeta12).mul continuous_const) using 1
  funext x
  exact integrand_mk R f hr x g

theorem fourier_integrable (dq : Measure (KPAdditiveQuotient F)) (hprob : dq Set.univ = 1)
    (f : Functions R) (hf : Continuous f)
    (hr : ∀ γ g, f (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) = f g)
    (g : Group R) : Integrable (fun q =>
      f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) dq := by
  letI : IsProbabilityMeasure dq := ⟨hprob⟩
  have hc := (integrand_continuous R f hf hr g).mul
    (continuous_star.comp (continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)))
  have hi := hc.continuousOn.integrableOn_compact' (μ := dq) isCompact_univ MeasurableSet.univ
  rw [integrableOn_univ] at hi
  exact hi

theorem firstRootDerivatives_integrable (N : TraceHaarTransport R)
    (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R) (J : FirstRootProjected R N A B)
    (v : R.A.UnitQuotient) (g : Group R) :
    Integrable (fun q => firstRootDerivatives R J.cutoffs (J.base.realization.theta v)
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) J.base.sources.dq := by
  have ha := J.base.realization.automorphic v
  have h := firstRootList_regular R J.cutoffs (Finset.univ : Finset (InfinitePlace F)).toList
    (J.base.realization.theta v) ha.1 ha.2.1
  exact fourier_integrable R _ J.base.sources.probability _ h.1.1 h.2 g

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.CutoffPreparation
section






noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}

theorem prepare_cutoffs {N : TraceHaarTransport R}
    (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R) :
    ∃ C : FirstRootCutoffs R,
      C.exponent = B.exponent ∧
      (∀ p, C.cutoff p ≤ B.cutoff p) ∧
      (∀ p, (C.cutoff p : Set _) ⊆ A.neighborhood p) ∧
      ∀ v y,
        (if ∀ p : R.A.Sf, y.2 p ∈ C.cutoff p then (1 : ℂ) else 0) *
          MomentSources.fourier R A.base.sources.dq (A.base.realization.theta v) (diagonal R y) =
        firstRootRadialProfile R C y := by
  obtain ⟨C, he, hle, hsub⟩ := B.shrink A.neighborhood
    A.open_neighborhood A.one_neighborhood
  refine ⟨C, he, hle, hsub, ?_⟩
  intro v y
  by_cases hy : ∀ p : R.A.Sf, y.2 p ∈ C.cutoff p
  · rw [if_pos hy, A.spherical_near v y (fun p => hsub p (hy p))]
    rw [firstRootRadialProfile, if_pos hy]
  · simp only [if_neg hy, zero_mul, firstRootRadialProfile]

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end
