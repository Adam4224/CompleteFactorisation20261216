-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0323
public import DZ436.P0701
public import DZ436.P0338
public import DZ436.P0299

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.WildCompactProjectorsAndTrivialization
section







section

noncomputable section

set_option maxHeartbeats 200000

set_option maxRecDepth 4096

namespace DedekindZetaZeroFree.KPWildCompactProjectorKirillov.GlobalEvaluation

open scoped NumberField Topology Classical

open NumberField IsDedekindDomain KPKirillovGenuineSectionCharts

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (𝓞 F))
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F v m)
  (ψ : Multiplicative (K F v) →* ℂˣ) (hψ : IsLocallyConstant ψ)

local notation "topology" => KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ v m

def evaluationMap :
    letI := topology
    ∀ (lift : (K F v)ˣ → P F ζ hζ v), Continuous lift →
      (∀ t, slope F ζ hζ v (lift t) = t) →
      Sections F ζ hζ v m ψ ℂ →ₗ[ℂ] CompactFunctions (K F v)ˣ ℂ := by
  letI := topology
  intro lift hlift hslope
  let T := compactLCEquiv F ζ hζ v m hm ψ hψ ℂ
  let q := quotientHomeomorph F ζ hζ v m hm
  refine { toFun := fun f => ⟨fun t => sectionValue F ζ hζ v m ψ f (lift t), ?_⟩
           map_add' := ?_
           map_smul' := ?_ }
  · constructor
    · have h := (T f).property.1.comp_continuous hlift
      have he : (fun t => (T f).val (lift t)) =
          (fun t => sectionValue F ζ hζ v m ψ f (lift t)) := by
        funext t
        exact compactLCEquiv_value F ζ hζ v m hm ψ hψ f (lift t)
      change IsLocallyConstant (fun t => (T f).val (lift t)) at h
      rwa [he] at h
    · let S := closure ((Quotient.mk (QuotientGroup.rightRel (H F ζ hζ v))) ''
          Function.support (T f).val)
      have hc : IsCompact S := (T f).property.2.1
      have hcq : IsCompact (q '' S) := hc.image q.continuous
      have hsub : Function.support (fun t => sectionValue F ζ hζ v m ψ f (lift t)) ⊆
          q '' S := by
        intro t ht
        refine ⟨Quotient.mk (QuotientGroup.rightRel (H F ζ hζ v)) (lift t), ?_, ?_⟩
        · apply subset_closure
          refine ⟨lift t, ?_, rfl⟩
          rw [Function.mem_support, compactLCEquiv_value]
          exact ht
        · exact (quotientHomeomorph_mk F ζ hζ v m hm (lift t)).trans (hslope t)
      exact hcq.of_isClosed_subset isClosed_closure (closure_minimal hsub hcq.isClosed)
  · intro f g
    apply Subtype.ext
    rfl
  · intro c f
    apply Subtype.ext
    rfl

@[simp] theorem evaluationMap_value :
    letI := topology
    ∀ (lift : (K F v)ˣ → P F ζ hζ v) (hlift : Continuous lift)
      (hslope : ∀ t, slope F ζ hζ v (lift t) = t)
      (f : Sections F ζ hζ v m ψ ℂ) (t : (K F v)ˣ),
      (evaluationMap F ζ hζ v m hm ψ hψ lift hlift hslope f).val t =
        sectionValue F ζ hζ v m ψ f (lift t) := by
  intros
  rfl

end DedekindZetaZeroFree.KPWildCompactProjectorKirillov.GlobalEvaluation

end

end

section

noncomputable section

set_option maxHeartbeats 1000000

set_option maxRecDepth 4096

namespace DedekindZetaZeroFree.KPWildCompactProjectorKirillov.GlobalEvaluation

open scoped NumberField Topology Classical

open NumberField IsDedekindDomain KPKirillovGenuineSectionCharts

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F v m)
  (ψ : Multiplicative (K F v) →* ℂˣ) (hψ : IsLocallyConstant ψ)

noncomputable instance scalarSectionsAddCommGroup :
    AddCommGroup (Sections F ζ hζ v m ψ ℂ) :=
  Module.addCommMonoidToAddCommGroup ℂ

end DedekindZetaZeroFree.KPWildCompactProjectorKirillov.GlobalEvaluation

end

end

section

noncomputable section

set_option maxHeartbeats 200000

set_option maxRecDepth 4096

namespace DedekindZetaZeroFree.KPWildCompactProjectorKirillov

open scoped NumberField TensorProduct Classical

open NumberField IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

variable (v : HeightOneSpectrum (RingOfIntegers F))

abbrev standardCharacter := KPKirillovOrbitMapFaithful.ψ F v

end DedekindZetaZeroFree.KPWildCompactProjectorKirillov

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.BorelJointKernel
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildJointBorelKernel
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
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096

theorem evaluation_pure_sections (f : ∀ v, ScalarSections F ζ hζ W m ψ v)
    (e : JacquetTensor F ζ hζ W ψ V ρ) :
    tensorEvaluation F ζ hζ W m ψ V ρ (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e) =
      (∏ v, sectionValue F ζ hζ v.val (m v) (ψ v) (f v) 1) • e := by
  have hp (x : ∀ v, Jacquet F ζ hζ W ψ V ρ v) :
      tensorEvaluation F ζ hζ W m ψ V ρ
        (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ x) =
      (∏ v, sectionValue F ζ hζ v.val (m v) (ψ v) (f v) 1) • PiTensorProduct.tprod ℂ x := by
    change PiTensorProduct.map (localEvaluation F ζ hζ W m ψ V ρ)
      (tensorShuffle F ζ hζ W m ψ V ρ
        (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ x)) = _
    calc
      _ = PiTensorProduct.map (localEvaluation F ζ hζ W m ψ V ρ)
          (PiTensorProduct.tprod ℂ (fun v => f v ⊗ₜ[ℂ] x v)) :=
        congrArg (PiTensorProduct.map (localEvaluation F ζ hζ W m ψ V ρ))
          (tensorShuffle_tmul F ζ hζ W m ψ V ρ f x)
      _ = PiTensorProduct.tprod ℂ (fun v =>
          sectionValue F ζ hζ v.val (m v) (ψ v) (f v) 1 • x v) :=
        PiTensorProduct.map_tprod _ _
      _ = _ := (PiTensorProduct.tprod ℂ).map_smul_univ _ _
  induction e using PiTensorProduct.induction_on with
  | add e d he hd => simp only [TensorProduct.tmul_add,map_add,he,hd,smul_add]
  | smul_tprod c e =>
    simp only [TensorProduct.tmul_smul,map_smul,hp]
    exact smul_comm _ _ _

theorem translated_quotient (a : ProductAffine F ζ hζ W)
    (f : ∀ v, ScalarSections F ζ hζ W m ψ v)
    (e : JacquetTensor F ζ hζ W ψ V ρ) :
    tensorQuotient F ζ hζ W ψ V ρ
      (ambientAction F ζ hζ W V ρ a
        (tensorEmbedding F ζ hζ W m hm ψ V ρ D (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e))) =
      (∏ v, sectionValue F ζ hζ v.val (m v) (ψ v)
        (rightAction F ζ hζ v.val (m v) (hm v) (ψ v) ℂ (a v) (f v)) 1) • e := by
  let y := PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e
  let b := inducedAction F ζ hζ W m hm ψ (JacquetTensor F ζ hζ W ψ V ρ) a y
  calc
    _ = tensorQuotient F ζ hζ W ψ V ρ
        (tensorEmbedding F ζ hζ W m hm ψ V ρ D b) :=
      congrArg (tensorQuotient F ζ hζ W ψ V ρ)
        (tensorEmbedding_equivariant F ζ hζ W m hm ψ V ρ D a y).symm
    _ = tensorEvaluation F ζ hζ W m ψ V ρ b :=
      LinearMap.congr_fun (tensor_evaluation_square F ζ hζ W m hm ψ V ρ D) b
    _ = tensorEvaluation F ζ hζ W m ψ V ρ
        (PiTensorProduct.tprod ℂ (fun v =>
          rightAction F ζ hζ v.val (m v) (hm v) (ψ v) ℂ (a v) (f v)) ⊗ₜ[ℂ] e) := by
      congr 1
      simp only [b,y,inducedAction,MonoidHom.coe_mk,OneHom.coe_mk,TensorProduct.map_tmul,
        PiTensorProduct.map_tprod,LinearMap.id_apply]
    _ = _ := evaluation_pure_sections F ζ hζ W m ψ V ρ _ e

theorem full_borel_kernel_zero
    (L : AmbientTensor F W V →ₗ[ℂ] ℂ)
    (l : JacquetTensor F ζ hζ W ψ V ρ →ₗ[ℂ] ℂ)
    (hL : l.comp (tensorQuotient F ζ hζ W ψ V ρ) = L)
    (a : ProductAffine F ζ hζ W) (f : ∀ v, ScalarSections F ζ hζ W m ψ v)
    (e : JacquetTensor F ζ hζ W ψ V ρ) (he : l e = 0) :
    L (ambientAction F ζ hζ W V ρ a
      (tensorEmbedding F ζ hζ W m hm ψ V ρ D (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e))) = 0 := by
  have hp := LinearMap.congr_fun hL
    (ambientAction F ζ hζ W V ρ a
      (tensorEmbedding F ζ hζ W m hm ψ V ρ D (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e)))
  calc
    _ = l (tensorQuotient F ζ hζ W ψ V ρ
        (ambientAction F ζ hζ W V ρ a
          (tensorEmbedding F ζ hζ W m hm ψ V ρ D (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e)))) := hp.symm
    _ = l ((∏ v, sectionValue F ζ hζ v.val (m v) (ψ v)
        (rightAction F ζ hζ v.val (m v) (hm v) (ψ v) ℂ (a v) (f v)) 1) • e) :=
      congrArg l (translated_quotient F ζ hζ W m hm ψ V ρ D a f e)
    _ = _ • l e := l.map_smul _ e
    _ = _ • (0 : ℂ) := congrArg (fun z : ℂ =>
      (∏ v, sectionValue F ζ hζ v.val (m v) (ψ v)
        (rightAction F ζ hζ v.val (m v) (hm v) (ψ v) ℂ (a v) (f v)) 1) • z) he
    _ = 0 := smul_zero _

end DedekindZetaZeroFree.FourierContinuation.WildJointBorelKernel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.IntrinsicKernelCoinvariants
section








noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
namespace DedekindZetaZeroFree.KPWildCompactProjectorKirillov.Intrinsic
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain
open KPKirillovGenuineSectionCharts KPKirillovProjectorGerms
open KPKirillovFiniteBallProjectors KPKirillovOrbitMapFaithful
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (v : HeightOneSpectrum (𝓞 F))
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ v) V)
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F v m)
  (hρ : IsSmooth F ζ hζ v m ρ)
  (hgen : KPLocalSmoothRepresentation.genuine F ζ hζ v ρ)
  (hψ : IsLocallyConstant (ψ F v))

def kernelEquiv : (Sections F ζ hζ v m (ψ F v) ℂ ⊗[ℂ] J F ζ hζ v ρ) ≃ₗ[ℂ]
    ordinaryKernel F ζ hζ v ρ :=
  (sectionsTensorEquiv F ζ hζ v m hm (ψ F v) hψ (J F ζ hζ v ρ)).trans
    (KPKirillovOrbitMapSurjective.orbitEquiv F ζ hζ v ρ m hm hρ hgen).symm

def embedding : (Sections F ζ hζ v m (ψ F v) ℂ ⊗[ℂ] J F ζ hζ v ρ) →ₗ[ℂ] V :=
  (ordinaryKernel F ζ hζ v ρ).subtype.comp
    (kernelEquiv F ζ hζ v ρ m hm hρ hgen hψ).toLinearMap

theorem embedding_injective : Function.Injective (embedding F ζ hζ v ρ m hm hρ hgen hψ) :=
  Subtype.val_injective.comp (kernelEquiv F ζ hζ v ρ m hm hρ hgen hψ).injective

theorem embedding_equivariant (p : P F ζ hζ v)
    (x : Sections F ζ hζ v m (ψ F v) ℂ ⊗[ℂ] J F ζ hζ v ρ) :
    embedding F ζ hζ v ρ m hm hρ hgen hψ
      (TensorProduct.map (rightAction F ζ hζ v m hm (ψ F v) ℂ p) LinearMap.id x) =
    ρ p.val (embedding F ζ hζ v ρ m hm hρ hgen hψ x) := by
  unfold embedding kernelEquiv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
    LinearEquiv.trans_apply]
  let T := sectionsTensorEquiv F ζ hζ v m hm (ψ F v) hψ (J F ζ hζ v ρ)
  let O := KPKirillovOrbitMapSurjective.orbitEquiv F ζ hζ v ρ m hm hρ hgen
  have ht := sectionsTensorEquiv_equivariant F ζ hζ v m hm (ψ F v) hψ p x
  have ho := KPKirillovOrbitMapSurjective.orbitEquiv_symm_intertwines
    F ζ hζ v ρ m hm hρ hgen p (T x)
  exact (congrArg (fun f => (O.symm f).val) ht).trans (congrArg Subtype.val ho)

theorem embedding_evaluation
    (s : Sections F ζ hζ v m (ψ F v) ℂ) (e : J F ζ hζ v ρ) :
    rootCoinvariantsMk ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ v) (ψ F v)
      (embedding F ζ hζ v ρ m hm hρ hgen hψ (s ⊗ₜ[ℂ] e)) =
    sectionValue F ζ hζ v m (ψ F v) s 1 • e := by
  unfold embedding kernelEquiv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
    LinearEquiv.trans_apply]
  change quotientMap F ζ hζ v ρ 1 _ = _
  rw [KPKirillovOrbitMapSurjective.orbitEquiv_symm_quotient]
  exact sectionsTensorEquiv_tmul F ζ hζ v m hm (ψ F v) hψ s e 1

def rootHom : Multiplicative (K F v) →* P F ζ hζ v where
  toFun b := n F ζ hζ v b.toAdd
  map_one' := by
    apply Subtype.ext
    exact (KPLocalSmoothRepresentation.upperRoot F ζ hζ v).map_one
  map_mul' a b := by
    apply Subtype.ext
    exact (KPLocalSmoothRepresentation.upperRoot F ζ hζ v).map_mul a b

end DedekindZetaZeroFree.KPWildCompactProjectorKirillov.Intrinsic

end

end
