-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0583
public import DZ436.P0556
public import DZ436.P0526
public import DZ436.P0558
public import DZ436.P0537
public import DZ436.P0560
public import DZ436.P0541
public import DZ436.P0468
public import DZ436.P0470
public import DZ436.P0381
public import DZ436.P0548
public import DZ436.P0586
public import DZ436.P0567
public import DZ436.P0386
public import DZ436.P0572
public import DZ436.P0394
public import DZ436.P0595
public import DZ436.P0523
public import DZ436.P0535
public import DZ436.P0484
public import DZ436.P0442
public import DZ436.P0549
public import DZ436.P0460
public import DZ436.P0228
public import DZ436.P0422
public import DZ436.P0379
public import DZ436.P0385

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Chambers.LocalParameterValues
section








noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages FaithfulSource.RepairedInducing
open KPLocalPrincipalSeries KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def rootCoordinate (y : KPAdeles F) : (p : KPHilbert.Place F) → FaithfulSource.RootPoint R p
  | .inl w => InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w) (y.1 w)
  | .inr q => y.2 q

theorem chamber_parameterValue_finite (q : KPFinitePlace F) (y : KPAdeles F)
    (a : Raw R) (z : ℂ) (f : Plus R N P C (.inr q)) :
    parameterValue R N P C (chamberRaw F ζ hζ y * a) z (.inr q) f =
      parameterKernel R N P C (fullCompact R P C) (.inr q) (a (.inr q)) z
        (rootCoordinate R y (.inr q)) f := by
  rw [parameterValue_finite]
  let h := finiteParameterInput R N P C q (fullCompact R P C q) z f
  have hg : KPPGLLocalCover.coverQuotient F ζ hζ (.inr q)
      ((chamberRaw F ζ hζ y * a) (.inr q)) =
      KPPGLLocalCover.W F ζ hζ (.inr q) *
        ((C.canonical q).borel.upperRoot (Multiplicative.ofAdd (y.2 q)) *
          KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (a (.inr q))) := by
    simp only [chamberRaw, RestrictedProduct.mul_apply,
      KPRationalAdelicSplitting.WTuple_eval, KPGlobalTorusFunctionData.rootTuple, map_mul]
    rw [KPForwardHomRepair.canonicalUpperRoot_eq F ζ hζ q (C.canonical q) (C.polarization q)]
    exact mul_assoc _ _ _
  rw [hg]
  change h.val (KPPGLLocalCover.W F ζ hζ (.inr q) * _) =
    h.val ((C.canonical q).borel.liftedW⁻¹ * (C.canonical q).borel.upperRoot
      (Multiplicative.ofAdd (y.2 q)) * _)
  rw [mul_assoc]
  exact LocalSignedChamber.section_unsigned_eq_signed F ζ hζ q
    (C.canonical q) (C.polarization q) z h _

theorem chamber_parameterValue_complex (w : InfinitePlace F) (y : KPAdeles F)
    (a : Raw R) (z : ℂ) (f : Plus R N P C (.inl w)) :
    parameterValue R N P C (chamberRaw F ζ hζ y * a) z (.inl w) f =
      parameterKernel R N P C (fullCompact R P C) (.inl w) (a (.inl w)) z
        (rootCoordinate R y (.inl w)) f := by
  rw [parameterValue_complex]
  have he : ((chamberRaw F ζ hζ y * a) (.inl w)).epsilon = (a (.inl w)).epsilon := by
    simp [RestrictedProduct.mul_apply, KPLocalCover.mul_epsilon,
      chamberRaw_arch_epsilon R, KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      KPHilbert.B3, KPHilbert.B6_infinite]
  rw [he]
  apply congrArg (fun g => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ
    (a (.inl w)).epsilon : ℂ) *
      KPComplexIntertwinerParameterMajorant.forwardSection z (complexInput f.val) g)
  change LiteralSource.complexMatrix R.A w ((chamberRaw F ζ hζ y * a) (.inl w)) = _
  simp only [RestrictedProduct.mul_apply, LiteralSource.complexMatrix, KPLocalCover.mul_g, map_mul]
  change LiteralSource.complexMatrix R.A w (chamberRaw F ζ hζ y (.inl w)) * _ = _
  rw [chamberRaw_complexMatrix R]
  rfl

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Chambers.ParameterEvaluation
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages FaithfulSource.RepairedInducing
open KPLocalPrincipalSeries KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem chamber_parameterValue (p : KPHilbert.Place F) (y : KPAdeles F)
    (a : Raw R) (z : ℂ) :
    parameterValue R N P C (chamberRaw F ζ hζ y * a) z p =
      parameterKernel R N P C (fullCompact R P C) p (a p) z (rootCoordinate R y p) := by
  apply LinearMap.ext
  intro f
  cases p with
  | inl w => exact chamber_parameterValue_complex R N P C w y a z f
  | inr q => exact chamber_parameterValue_finite R N P C q y a z f

theorem current_chamber_stage
    (s : RestrictedTensorSimple.Level (bad R P C)) (y : KPAdeles F) (a : Raw R)
    (hval : ∀ p, p ∉ s.val → localValue R N P C p ((chamberRaw F ζ hζ y * a) p)
      (plusReference R N P C p) = reference R P C p)
    (hlog : ∀ p, p ∉ s.val → localLog R P C (chamberRaw F ζ hζ y * a) p = 0)
    (z : ℂ) (v : RestrictedTensorSimple.Stage (Plus R N P C) s.val) :
    (LiteralSource.coreFlatInsertion R P C
      (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))).val z
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (chamberRaw F ζ hζ y * a))) =
      parameterStageIntegrand R N P C (fullCompact R P C) s a 1 z v
        (fun j => rootCoordinate R y j.val) := by
  rw [← sourceFlat_value_eq, sourceFlat_parameter_raw R N P C s _ hval hlog]
  have hm : (fun j : s.val => parameterValue R N P C (chamberRaw F ζ hζ y * a) z j.val) =
      (fun j : s.val => parameterKernel R N P C (fullCompact R P C) j.val
        (a j.val) z (rootCoordinate R y j.val)) := by
    funext j
    exact chamber_parameterValue R N P C j.val y a z
  rw [hm]
  rfl

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ParameterBoxes.CompactTailFactorization
section









noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages FaithfulSource.RepairedInducing
open KPLocalPrincipalSeries KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber KPAdelicCoverRestrictedProduct KPLocalExceptionalConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem compact_split_tail (K : Set (FaithfulSource.RepairedInducing.Raw R)) (hK : IsCompact K)
    (E : Finset (KPFinitePlace F)) :
    ∃ Q : Finset (KPFinitePlace F), E ⊆ Q ∧ C.exceptional ⊆ Q ∧
      ∀ a ∈ K, ∀ q, q ∉ Q →
        KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (a (.inr q)) ∈
          (C.canonical q).iwasawa.compact.toOpenSubgroup := by
  obtain ⟨T,hT⟩ := LiteralSource.exists_uniform_compact_tail R.A K hK
  let Q := E ∪ C.exceptional ∪ T ∪ (bad_finite F).toFinset
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro a ha q hq
    have hqC : q ∉ C.exceptional := by intro h; exact hq (by simp [Q,h])
    have hqT : q ∉ T := by intro h; exact hq (by simp [Q,h])
    have hqB : ¬ Bad F q := by intro h; exact hq (by simp [Q,h])
    have hk := hT a ha q hqT
    simp only [finiteCompact, dite_eq_right hqB, MonoidHom.mem_range] at hk
    obtain ⟨k,hk⟩ := hk
    obtain ⟨ht,hc⟩ := C.actual_compact q hqC
    change _ ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q))
    rw [hc]
    refine ⟨k, ?_⟩
    rw [← hk]
    rfl

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ParameterBoxes.ReferenceAndLogarithmicTails
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages FaithfulSource.RepairedInducing
open KPLocalPrincipalSeries KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber KPAdelicCoverRestrictedProduct KPLocalExceptionalConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def fullLevel (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q) :
    RestrictedTensorSimple.Level (bad R P C) :=
  ⟨(LiteralSource.cofactorSourceLevel R P C Q hQ).val, by
    rw [show bad R P C = LiteralSource.bad R.A P C from
      PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet_eq_fullBad F ζ hζ P C]
    exact (LiteralSource.cofactorSourceLevel R P C Q hQ).property⟩

theorem box_right_reference_tail
    (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (y : KPAdeles F) (hy : y ∈ TraceBox.adelicBox F Q) (a : FaithfulSource.RepairedInducing.Raw R)
    (ha : ∀ q, q ∉ Q → KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (a (.inr q)) ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup) :
    ∀ p, p ∉ (fullLevel R P C Q hQ).val →
      localValue R N P C p ((chamberRaw F ζ hζ y * a) p)
        (plusReference R N P C p) = reference R P C p := by
  intro p hp
  cases p with
  | inl w => exact False.elim (hp (by simp [fullLevel,LiteralSource.cofactorSourceLevel]))
  | inr q =>
    have hq : q ∉ Q := by simpa [fullLevel,LiteralSource.cofactorSourceLevel] using hp
    have hb : Sum.inr q ∉ bad R P C := fun h => hp ((fullLevel R P C Q hQ).property h)
    have h := exterior_parameter_compact R N P C q hb 0
      (KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (chamberRaw F ζ hζ y (.inr q)))
      ⟨_,ha q hq⟩
    have hf0 : finiteParameterInput R N P C q (fullCompact R P C q) 0
        (plusReference R N P C (.inr q)) = plusReference R N P C (.inr q) := by
      apply Subtype.ext
      funext g
      simpa only [zero_mul,Complex.exp_zero,one_smul] using
        finiteParameterInput_displacement R N P C q (fullCompact R P C q) 0
          (plusReference R N P C (.inr q)) g
    rw [hf0] at h
    change (plusReference R N P C (.inr q)).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) ((chamberRaw F ζ hζ y * a) (.inr q))) = _
    simp only [RestrictedProduct.mul_apply,map_mul]
    exact h.trans (chamber_raw_tail R P C Q hQ y hy (.inr q) hp)

theorem box_right_log_tail
    (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (y : KPAdeles F) (hy : y ∈ TraceBox.adelicBox F Q) (a : FaithfulSource.RepairedInducing.Raw R)
    (ha : ∀ q, q ∉ Q → KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (a (.inr q)) ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup) :
    ∀ p, p ∉ (fullLevel R P C Q hQ).val → localLog R P C (chamberRaw F ζ hζ y * a) p = 0 := by
  intro p hp
  cases p with
  | inl w => exact False.elim (hp (by simp [fullLevel,LiteralSource.cofactorSourceLevel]))
  | inr q =>
    have hq : q ∉ Q := by simpa [fullLevel,LiteralSource.cofactorSourceLevel] using hp
    have hqC : q ∉ C.exceptional := fun h => hq (hQ h)
    have h := LocalCompactChange.forwardAbs_mul_compact F ζ hζ q (C.canonical q)
      (fullCompact R P C q)
      (KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (chamberRaw F ζ hζ y (.inr q)))
      ⟨_,good_compact_le_full R P C q hqC (ha q hq)⟩
    simp only [localLog,RestrictedProduct.mul_apply,map_mul,h]
    exact chamber_log_tail R P C Q hQ y hy (.inr q) hp

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ParameterBoxes.CompactLevel
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages FaithfulSource.RepairedInducing
open KPLocalPrincipalSeries KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber KPAdelicCoverRestrictedProduct KPLocalExceptionalConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem sourceStage_le_fullLevel
    (s : RestrictedTensorSimple.Level (bad R P C))
    (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q) (hs : s.val.toRight ⊆ Q) :
    s ≤ fullLevel R P C Q hQ := by
  intro p hp
  cases p with
  | inl w => simp [fullLevel,LiteralSource.cofactorSourceLevel]
  | inr q =>
    simpa [fullLevel,LiteralSource.cofactorSourceLevel] using hs (Finset.mem_toRight.mpr hp)

theorem compact_box_stage
    (s : RestrictedTensorSimple.Level (bad R P C))
    (K : Set (FaithfulSource.RepairedInducing.Raw R)) (hK : IsCompact K) :
    ∃ E : Finset (KPFinitePlace F), ∃ hsE : s.val.toRight ⊆ E, ∃ hCE : C.exceptional ⊆ E,
      ∀ Q (hEQ : E ⊆ Q), ∀ a ∈ K, ∀ y ∈ TraceBox.adelicBox F Q, ∀ z : ℂ,
      ∀ v : RestrictedTensorSimple.Stage (Plus R N P C) s.val,
        (LiteralSource.coreFlatInsertion R P C
          (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))).val z
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ (chamberRaw F ζ hζ y * a))) =
        parameterStageIntegrand R N P C (fullCompact R P C)
          (fullLevel R P C Q (hCE.trans hEQ)) a 1 z
          (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C) (bad R P C)
            s (fullLevel R P C Q (hCE.trans hEQ))
            (sourceStage_le_fullLevel R P C s Q _ (hsE.trans hEQ)) v)
          (fun j => rootCoordinate R y j.val) := by
  obtain ⟨E,hsE,hCE,hKtail⟩ := compact_split_tail R P C K hK s.val.toRight
  refine ⟨E,hsE,hCE,?_⟩
  intro Q hEQ a ha y hy z v
  have hCQ : C.exceptional ⊆ Q := hCE.trans hEQ
  have hsQ : s.val.toRight ⊆ Q := hsE.trans hEQ
  let t := fullLevel R P C Q hCQ
  have hst : s ≤ t := sourceStage_le_fullLevel R P C s Q hCQ hsQ
  have hat : ∀ q, q ∉ Q → KPPGLLocalCover.coverQuotient F ζ hζ (.inr q) (a (.inr q)) ∈
      (C.canonical q).iwasawa.compact.toOpenSubgroup := by
    intro q hq
    exact hKtail a ha q (fun h => hq (hEQ h))
  have h := current_chamber_stage R N P C t y a
    (box_right_reference_tail R N P C Q hCQ y hy a hat)
    (box_right_log_tail R P C Q hCQ y hy a hat) z
    (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C) (bad R P C) s t hst v)
  have he : RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C)
      (bad R P C) t (RestrictedTensorSimple.transition _ _ _ s t hst v) =
      RestrictedTensorSimple.stageInclusion _ _ _ s v := Module.DirectLimit.of_f
  rw [he] at h
  exact h

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CuspidalCenterVanishing
section







noncomputable section
open scoped Classical NumberField Topology
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.CuspidalCancellation

open MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions

private theorem projection_center_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (Q : E →L[ℂ] E) (hQ : IsSelfAdjoint Q) (hQQ : Q * Q = Q)
    (h z : E) (a : ℂ) (hz : z = a • Q h)
    (hpair : inner ℂ z h = 0) : z = 0 := by
  have hQz : Q z = z := by
    rw [hz, map_smul]
    have hp := congrArg (fun A : E →L[ℂ] E => A h) hQQ
    simpa only [mul_apply_eq_comp] using congrArg (fun x : E => a • x) hp
  have h' : inner ℂ z (Q h) = 0 := by
    have hsym : inner ℂ (Q z) h = inner ℂ z (Q h) := hQ.isSymmetric z h
    rw [hQz, hpair] at hsym
    exact hsym.symm
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    inner ℂ z z = inner ℂ z (a • Q h) := congrArg (inner ℂ z) hz
    _ = a * inner ℂ z (Q h) := inner_smul_right _ _ _
    _ = 0 := by rw [h', mul_zero]

 theorem cleared_center_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (v w w' : ℂ → E) (c : ℂ) (r r' : ℝ)
    (hr : 0 < r) (hr' : 0 < r')
    (hw : DifferentiableOn ℂ w (Metric.ball c r))
    (hw' : DifferentiableOn ℂ w' (Metric.ball c r'))
    (he : ∀ s ∈ Metric.ball c r, s ≠ c → w s = (s - c) • v s)
    (he' : ∀ s ∈ Metric.ball c r', s ≠ c → w' s = (s - c) • v s) :
    w c = w' c := by
  have hwc := hw.continuousOn.continuousAt (Metric.ball_mem_nhds c hr)
  have hwc' := hw'.continuousOn.continuousAt (Metric.ball_mem_nhds c hr')
  have heq : w =ᶠ[𝓝[≠] c] w' := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hr),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hr'),
      self_mem_nhdsWithin] with s hs hs' hne
    exact (he s hs (by simpa using hne)).trans (he' s hs' (by simpa using hne)).symm
  exact ((hwc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hwc').mp heq).eq_of_nhds

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

include realization hι hf buffer

theorem smooth_center_eq_zero
    (V : ℂ → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
    (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain)
    (r : ℝ) (hr : 0 < r) (hb : Metric.ball c r ⊆ KPContinuation.spectralDomain)
    (hi : Metric.ball c r ∩ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl realization KPContinuation.spectralDomain ⊆ {c})
    (w : ℂ → KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hw : DifferentiableOn ℂ w (Metric.ball c r))
    (he : ∀ s ∈ Metric.ball c r, s ≠ c → w s = (s - c) •
      KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U
        R.adelicHaar R.adelic_isHaar rfl realization ι buffer
        KPContinuation.spectralDomain f χ source s)
    (N : KPContActualCutoffPlusClearedGerm.ClearedNumerator F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl ι KPContinuation.spectralDomain f χ
      realization buffer source V c r w)
    (hmean : IncomingFiberOrthogonality.AllCuspMeanZero F ζ hζ C R P H U (N.W c)) :
    N.W c = 0 := by
  let v := KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U
    R.adelicHaar R.adelic_isHaar rfl realization ι buffer
    KPContinuation.spectralDomain f χ source
  let a := KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)
  let B := KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ
    (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
    R.adelicHaar R.adelic_isHaar rfl realization
  have hg := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U
    R.adelicHaar R.adelic_isHaar rfl realization ι hι
    (stageConclusions F ζ hζ C R P H U ι hι)
    KPContinuation.spectralDomain KPContinuation.spectralDomain_isOpen
    (fun _ hs => hs) f hf buffer χ source
  obtain ⟨r', hr', hb', hi', w', hw', he', hcenter', houtside'⟩ := hg.simple_germs c hc
  have hcentereq : w c = w' c :=
    cleared_center_unique v w w' c r r' hr hr' hw hw' he he'
  have hrep := N.represents c (Metric.mem_ball_self hr)
  have hae : ((w c).val : KPContActualAllCuspSource.Covered F ζ hζ C R P H U → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F ζ hζ C R P H U]
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (N.W c) := by
    obtain ⟨hm, heq⟩ := hrep
    have hs : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (N.W c).val).val =
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (N.W c) := by
      rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
      rfl
    rw [← hs, ← heq]
    exact hm.coeFn_toLp
  have hpair : inner ℂ (w c) (source.h c) = 0 :=
    SourceCuspidalOrthogonality.source_inner_eq_zero F ζ hζ C R P H U
      ι buffer KPContinuation.spectralDomain f χ source (N.W c) (w c) hae hmean c hc
  have hzero : w c = 0 := by
    by_cases hp : c ∈ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U
        R.adelicHaar R.adelic_isHaar rfl realization KPContinuation.spectralDomain
    · obtain ⟨μ, hμ, heig, hcoord⟩ := hp.2
      let Q := KPBelowThresholdResolvent.poleProjection B μ
      have hQ : IsSelfAdjoint Q :=
        isSelfAdjoint_starProjection (KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹))
      have hQQ : Q * Q = Q := by
        apply ContinuousLinearMap.ext
        intro x
        change (KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹)).starProjection
          ((KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹)).starProjection x) = _
        exact Submodule.starProjection_eq_self_iff.mpr
          (Submodule.starProjection_apply_mem _ _)
      exact projection_center_zero Q hQ hQQ (source.h c) (w c) ((deriv a c)⁻¹)
        (hcentereq.trans (hcenter' hp μ hcoord)) hpair
    · exact hcentereq.trans (houtside' hp)
  have hzrep : KPContActualSmoothLineGluing.Represents F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
      (0 : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U).val (w c) := by
    rw [hzero]
    have hs : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
        (0 : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U).val).val = 0 := by
      rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
      change ((KPContSectorScalarLineAlgebra.S F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm 0).val = 0
      exact congrArg Subtype.val (LinearEquiv.map_zero
        (KPContSectorScalarLineAlgebra.S F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm)
    refine ⟨hs ▸ (MemLp.zero : MemLp
      (0 : KPContActualAllCuspSource.Covered F ζ hζ C R P H U → ℂ)
      2 (KPContActualAllCuspSource.measure F ζ hζ C R P H U)), ?_⟩
    simp only [hs, MemLp.toLp_zero]
    rfl
  exact (N.unique c (Metric.mem_ball_self hr) 0 hzrep).symm

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.CuspidalCancellation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SourceCuspidalOrthogonality
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.CuspidalCancellation renaming cleared_center_unique → cleared_center_unique
open _root_.DedekindZetaZeroFree.KPBelowThresholdResolvent renaming eigen_nonneg → eigen_nonneg
open KPGlobalResidualConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

include realization hι hf buffer in
theorem actual_cleared_center_orthogonal_cusp_eigentest
    (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain)
    (r : ℝ) (hr : 0 < r) (hb : Metric.ball c r ⊆ KPContinuation.spectralDomain)
    (w : ℂ → KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hw : DifferentiableOn ℂ w (Metric.ball c r))
    (he : ∀ s ∈ Metric.ball c r, s ≠ c → w s = (s-c) •
      KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U
        R.adelicHaar R.adelic_isHaar rfl realization ι buffer
        KPContinuation.spectralDomain f χ source s)
    (test : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
    (t : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hrep : KPContActualSmoothLineGluing.Represents F ζ hζ level R P H test.val t)
    (hmean : IncomingFiberOrthogonality.AllCuspMeanZero F ζ hζ C R P H U test)
    (ht : (t, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • t) ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ level R P H
        R.adelicHaar R.adelic_isHaar rfl realization).graph) :
    inner ℂ t (w c) = 0 := by
  let v := KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U
    R.adelicHaar R.adelic_isHaar rfl realization ι buffer
    KPContinuation.spectralDomain f χ source
  let B := KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ level R P H
    R.adelicHaar R.adelic_isHaar rfl realization
  let Δ := KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ level R P H
    R.adelicHaar R.adelic_isHaar rfl realization
  have hs := kp_cont_actual_sector_friedrichs_synthesis F ζ hζ
    R.adelicHaar R.adelic_isHaar level R rfl P H realization
  have hg := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U
    R.adelicHaar R.adelic_isHaar rfl realization ι hι
    (stageConclusions F ζ hζ C R P H U ι hι)
    KPContinuation.spectralDomain KPContinuation.spectralDomain_isOpen
    (fun _ hs => hs) f hf buffer χ source
  obtain ⟨r',hr',hb',hi',w',hw',he',hcenter',houtside'⟩ := hg.simple_germs c hc
  have heq : w c = w' c := cleared_center_unique v w w' c r r' hr hr' hw hw' he he'
  have hae : (t.val : KPContActualAllCuspSource.Covered F ζ hζ C R P H U → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F ζ hζ C R P H U]
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U test := by
    obtain ⟨hm, hrep⟩ := hrep
    have he : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H test.val).val =
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U test := by
      rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
      rfl
    rw [← he, ← hrep]
    exact hm.coeFn_toLp
  have hpair : inner ℂ t (source.h c) = 0 :=
    SourceCuspidalOrthogonality.source_inner_eq_zero F ζ hζ C R P H U
      ι buffer KPContinuation.spectralDomain f χ source test t hae hmean c hc
  rw [heq]
  by_cases hp : c ∈ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl realization KPContinuation.spectralDomain
  · obtain ⟨μ,hμ,heigen,hcoord⟩ := hp.2
    have hnonneg : 0 ≤ μ := eigen_nonneg Δ hs.laplacian_nonnegative μ heigen
    have htest : (t, (μ : ℂ) • t) ∈ Δ.graph := by simpa only [hcoord] using ht
    exact projected_source_orthogonal_eigentest Δ B hs.genuine_inverse μ hnonneg
      t (source.h c) (w' c) _ htest (hcenter' hp μ hcoord) hpair
  · rw [houtside' hp, inner_zero_right]

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.ResidueCenter.L2Integrability
section







noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

theorem center_memLp_original
    (Z : Smooth) (z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ level R P H Z.val z) :
    MemLp (fun x => KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U Z
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ level x)) 2 R.quotientHaar := by
  obtain ⟨hm, he⟩ := hz
  have hs : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H Z.val).val =
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U Z := by
    rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
    rfl
  rw [hs] at hm
  have hp : MeasurePreserving (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ level)
      R.quotientHaar (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R level) :=
    ⟨(KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ level).measurable, rfl⟩
  exact hm.comp_measurePreserving hp

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.ResidueCenter.ClosedEigenEquation
section






noncomputable section
open Filter Topology
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

theorem closed_cleared_center_eigen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : E →ₗ.[ℂ] E) (hD : D.IsClosed)
    (a : ℂ → ℂ) (v h w : ℂ → E) (c : ℂ)
    (ha : ContinuousAt a c) (hh : ContinuousAt h c) (hw : ContinuousAt w c)
    (he : ∀ᶠ s in 𝓝[≠] c, ∃ hv : v s ∈ D.domain,
      D ⟨v s, hv⟩ - a s • v s = -(h s))
    (hclear : ∀ᶠ s in 𝓝[≠] c, w s = (s-c) • v s) :
    (w c, a c • w c) ∈ D.graph := by
  have hg : ∀ᶠ s in 𝓝[≠] c, (w s, a s • w s - (s-c) • h s) ∈ D.graph := by
    filter_upwards [he, hclear] with s hs hws
    obtain ⟨hv, heq⟩ := hs
    have hm := D.graph.smul_mem (s-c) (D.mem_graph ⟨v s, hv⟩)
    have hvEq : D ⟨v s, hv⟩ = -(h s) + a s • v s := sub_eq_iff_eq_add.mp heq
    simpa only [Prod.smul_mk, hws, hvEq, smul_add, smul_neg, smul_smul,
      mul_comm, sub_eq_add_neg, add_comm] using hm
  have ht : Tendsto (fun s => (w s, a s • w s - (s-c) • h s)) (𝓝[≠] c)
      (𝓝 (w c, a c • w c)) := by
    have hc : ContinuousAt (fun s => (w s, a s • w s - (s-c) • h s)) c := hw.prodMk ((ha.smul hw).sub ((continuousAt_id.sub continuousAt_const).smul hh))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hD.mem_of_tendsto ht hg

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.LaplacianEigenCenters
section








noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

def sourceLaplacian := KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ level R P H R.adelicHaar R.adelic_isHaar rfl canonicalRealization

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.CuspidalOrthogonalCenters
section







noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

def CuspEigentestOrthogonal (c : ℂ)
    (z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U) : Prop :=
  ∀ (test : Smooth) (t : KPContActualAllCuspSource.Sector F ζ hζ C R P H U),
    KPContActualSmoothLineGluing.Represents F ζ hζ level R P H test.val t →
    KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
      F ζ hζ C R P H U test →
    (t, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • t) ∈
      (sourceLaplacian F ζ hζ C R P H U).graph → inner ℂ t z = 0

theorem spherical_scalar_hilbert_orthogonal_centers
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U) (hv : v ≠ 0) :
    ∃ Z : ℂ → Smooth,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g : G,
        groupScalar F ζ hζ C R P H U (Z s) g =
          ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * g)) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → Smooth,
            SmoothTaylorData F ζ hζ C R P H U (Metric.ball c r) N ∧
            (∀ s ∈ Metric.ball c r, s ≠ c →
              groupScalar F ζ hζ C R P H U (N s) =
                (s - c) • groupScalar F ζ hζ C R P H U (Z s)) ∧
            (∃ z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U,
              KPContActualSmoothLineGluing.Represents F ζ hζ level R P H (N c).val z ∧
              (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • z) ∈
                (sourceLaplacian F ζ hζ C R P H U).graph ∧
              CuspEigentestOrthogonal F ζ hζ C R P H U c z) ∧
            (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
              F ζ hζ C R P H U (N c) → N c = 0) := by
  let ι : ℂ →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U :=
    LinearMap.toSpanSingleton ℂ _ v
  have hι : Function.Injective ι := by
    intro a b hab
    exact (smul_left_injective ℂ (m := v) hv) hab
  let realization : KPContActualFixedSectorRealization.LevelRealization
      F ζ hζ level R P H := canonicalRealization
  let T : ℝ := (H.atlas level).threshold + 1
  have hT : (H.atlas level).threshold < T := by dsimp [T]; linarith
  let χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T := fun _ => cutoff T
  have hf : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) KPContinuation.spectralDomain :=
    differentiableOn_const _
  obtain ⟨buffer, source, domain, W, hW, ⟨formula⟩⟩ :=
    kp_cont_actual_chamber_formula_equality F ζ hζ C R.adelicHaar R.adelic_isHaar R rfl
      P H U realization ι hι (fun _ => 1) hf T hT χ
  let Z : ℂ → Smooth := E F ζ hζ C R P H U KPContinuation.spectralDomain
    (KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl realization KPContinuation.spectralDomain)
    source.descent.cutoff W
  refine ⟨Z, ?_, ?_⟩
  · intro s hs g
    rw [formula.group_equal s hs g]
    unfold KPContActualChamberNormalSeries.E
    congr 1
    funext q
    unfold KPContActualChamberNormalSeries.term KPContActualSphericalFlatStage.L
      KPContFlatCommonLevelKernel.L
    simp [ι, lift_eq]
  · have hStage := stageConclusions F ζ hζ C R P H U ι hι
    have hHilb := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl realization ι hι hStage
      KPContinuation.spectralDomain KPContinuation.spectralDomain_isOpen Set.Subset.rfl
      (fun _ => 1) hf buffer χ source
    intro c hc
    obtain ⟨r, hr, hb, hi, w, hw, he, _⟩ := hHilb.simple_germs c hc
    obtain ⟨N⟩ := hW.continuation.every_germ c hc r hr hb hi w hw he
    refine ⟨r, hr, hb, numerator F ζ hζ C R P H U source.descent.cutoff c N.W,
      N.numerator_data, N.punctured_group, ?_, ?_⟩
    · refine ⟨w c, ?_, ?_, ?_⟩
      · simpa only [numerator_at_center] using N.represents c (Metric.mem_ball_self hr)
      · let Δ := sourceLaplacian F ζ hζ C R P H U
        let a := KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)
        let v := KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U
          R.adelicHaar R.adelic_isHaar rfl realization ι buffer
          KPContinuation.spectralDomain (fun _ => 1) χ source
        have hD := (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ
          R.adelicHaar R.adelic_isHaar level R rfl P H realization).laplacian_closed
        have hh : ContinuousAt source.h c :=
          source.hilbert_holomorphic.continuousOn.continuousAt
            (KPContinuation.spectralDomain_isOpen.mem_nhds hc)
        have hwc : ContinuousAt w c :=
          hw.continuousOn.continuousAt (Metric.ball_mem_nhds c hr)
        have ha : ContinuousAt a c :=
          (KPContinuation.spectralCoordinate_hasDerivAt ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c).continuousAt
        apply closed_cleared_center_eigen Δ hD a v source.h w c ha hh hwc
        · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin]
            with s hs hne
          have hn : s ∉ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U
              R.adelicHaar R.adelic_isHaar rfl realization KPContinuation.spectralDomain := by
            intro hp
            exact hne (hi ⟨hs, hp⟩)
          exact hHilb.domain_equation s ⟨hb hs, hn⟩
        · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin]
            with s hs hne
          exact he s hs hne
      · intro test t hrep hmean ht
        exact actual_cleared_center_orthogonal_cusp_eigentest F ζ hζ C R P H U
          realization ι hι (fun _ => 1) hf buffer χ source c hc r hr hb
          w hw he test t hrep hmean ht
    · intro hmean
      have hmean' : KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
          F ζ hζ C R P H U (N.W c) := by
        simpa only [numerator_at_center] using hmean
      have hz := KPGlobalResidualConstruction.CommonSphericalDisk.CuspidalCancellation.smooth_center_eq_zero
        F ζ hζ C R P H U realization ι hι (fun _ => 1) hf buffer χ source
        W c hc r hr hb hi w hw he N hmean'
      simpa only [numerator_at_center] using hz

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ResidueGerms.FirstGraphEquation
section






noncomputable section
open Filter Topology MeasureTheory
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

theorem closed_cleared_first_graph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : E →ₗ.[ℂ] E) (hD : D.IsClosed)
    (a : ℂ → ℂ) (v h w : ℂ → E) (c : ℂ)
    (da : ℂ) (dh dw : E)
    (ha : HasDerivAt a da c) (hh : HasDerivAt h dh c) (hw : HasDerivAt w dw c)
    (he : ∀ᶠ s in 𝓝[≠] c, ∃ hv : v s ∈ D.domain,
      D ⟨v s, hv⟩ - a s • v s = -(h s))
    (hclear : ∀ᶠ s in 𝓝[≠] c, w s = (s-c) • v s) :
    (dw, a c • dw + da • w c - h c) ∈ D.graph := by
  have h0 := closed_cleared_center_eigen D hD a v h w c
    ha.continuousAt hh.continuousAt hw.continuousAt he hclear
  let q : ℂ → E × E := fun s => (w s, a s • w s - (s-c) • h s)
  have hq0 : q c ∈ D.graph := by simpa [q] using h0
  have hq : ∀ᶠ s in 𝓝[≠] c, q s ∈ D.graph := by
    filter_upwards [he, hclear] with s hs hws
    obtain ⟨hv, heq⟩ := hs
    have hm := D.graph.smul_mem (s-c) (D.mem_graph ⟨v s, hv⟩)
    have hvEq : D ⟨v s, hv⟩ = -(h s) + a s • v s := sub_eq_iff_eq_add.mp heq
    simpa only [q, Prod.smul_mk, hws, hvEq, smul_add, smul_neg, smul_smul,
      mul_comm, sub_eq_add_neg, add_comm] using hm
  have hd : HasDerivAt q (dw, a c • dw + da • w c - h c) c := by
    have he := hw.prodMk ((ha.smul hw).sub (((hasDerivAt_id c).sub_const c).smul hh))
    simpa [q] using he
  apply hD.mem_of_tendsto hd.tendsto_slope
  filter_upwards [hq] with s hs
  exact D.graph.smul_mem (s-c)⁻¹ (D.graph.sub_mem hs hq0)

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

namespace DedekindZetaZeroFree.KPContActualHilbertSimpleGerms

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Hactual" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U
local notation "d" => (Module.finrank ℚ F / 2 : ℕ)
local notation "a" => KPContinuation.spectralCoordinate (d : ℤ)

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)

local notation "Bactual" => KPContActualSectorFriedrichsSynthesis.B_U
  F ζ hζ level R P H μG hμG hR realization
local notation "Δactual" => KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ level R P H μG hμG hR realization

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
theorem actual_simple_germs_first_graph
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (hΩopen : IsOpen Ω) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (hf : DifferentiableOn ℂ f Ω) (c : ℂ) (hc : c ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ Ω ∧
      ∃ w : ℂ → Hactual, DifferentiableOn ℂ w (Metric.ball c r) ∧
        (∀ s ∈ Metric.ball c r, s ≠ c →
          w s = (s-c) • v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s) ∧
        (deriv w c, a c • deriv w c + deriv a c • w c - source.h c) ∈ (Δactual).graph := by
  have h := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U
    μG hμG hR realization ι hι hStage Ω hΩopen hΩ f hf buffer χ source
  obtain ⟨r, hr, hb, hi, w, hw, he, hp, hn⟩ := h.simple_germs c hc
  refine ⟨r, hr, hb, w, hw, he, ?_⟩
  have hD := (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ
    μG hμG level R hR P H realization).laplacian_closed
  have ha : HasDerivAt a (deriv a c) c :=
    (KPContinuation.spectralCoordinate_hasDerivAt (d : ℤ) c).differentiableAt.hasDerivAt
  have hh := (source.hilbert_holomorphic.differentiableAt (hΩopen.mem_nhds hc)).hasDerivAt
  have hwc := (hw.differentiableAt (Metric.ball_mem_nhds c hr)).hasDerivAt
  apply FourierContinuation.ResidualHilbertCenters.closed_cleared_first_graph Δactual hD a
    (v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source)
    source.h w c (deriv a c) (deriv source.h c) (deriv w c) ha hh hwc
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin]
      with s hs hne
    have hn : s ∉ Sigma F ζ hζ C R P H U μG hμG hR realization Ω := by
      intro hp
      exact hne (hi ⟨hs,hp⟩)
    exact h.domain_equation s ⟨hb hs, hn⟩
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin]
      with s hs hne
    exact he s hs hne
end DedekindZetaZeroFree.KPContActualHilbertSimpleGerms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.EigentestPairing
section






noncomputable section
open Filter Topology MeasureTheory
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
theorem first_graph_eigentest_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : E →ₗ.[ℂ] E) (hD : IsSelfAdjoint D)
    (lam : ℝ) (da : ℂ) (t w dw h : E)
    (ht : (t, (lam : ℂ) • t) ∈ D.graph)
    (hw : (dw, (lam : ℂ) • dw + da • w - h) ∈ D.graph) :
    inner ℂ t h = da * inner ℂ t w := by
  have hf := LinearPMap.adjoint_isFormalAdjoint hD.dense_domain
  rw [LinearPMap.isSelfAdjoint_def] at hD
  rw [hD] at hf
  obtain ⟨td, htt, hte⟩ := D.mem_graph_iff.mp ht
  obtain ⟨wd, hww, hwe⟩ := D.mem_graph_iff.mp hw
  have hp := hf td wd
  rw [htt, hte, hww, hwe] at hp
  simp only [inner_smul_left, inner_smul_right, inner_sub_right, inner_add_right,
    Complex.conj_ofReal] at hp
  linear_combination hp
end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
namespace DedekindZetaZeroFree.KPContActualHilbertSimpleGerms

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Hactual" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U
local notation "d" => (Module.finrank ℚ F / 2 : ℕ)
local notation "a" => KPContinuation.spectralCoordinate (d : ℤ)

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)

local notation "Bactual" => KPContActualSectorFriedrichsSynthesis.B_U
  F ζ hζ level R P H μG hμG hR realization
local notation "Δactual" => KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ level R P H μG hμG hR realization

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
theorem actual_simple_germs_zero_eigentest_pairing
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (hΩopen : IsOpen Ω) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (hf : DifferentiableOn ℂ f Ω) (hc : (0 : ℂ) ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ Ω ∧
      ∃ w : ℂ → Hactual, DifferentiableOn ℂ w (Metric.ball 0 r) ∧
        (∀ s ∈ Metric.ball 0 r, s ≠ 0 →
          w s = s • v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s) ∧
        (∀ t : Hactual, (t, a 0 • t) ∈ (Δactual).graph →
          inner ℂ t (source.h 0) = deriv a 0 * inner ℂ t (w 0)) := by
  obtain ⟨r, hr, hb, w, hw, he, hg⟩ :=
    actual_simple_germs_first_graph F ζ hζ C R P H U μG hμG hR realization
      ι buffer Ω f χ source hι hStage hΩopen hΩ hf 0 hc
  refine ⟨r,hr,hb,w,hw,?_,?_⟩
  · simpa only [sub_zero] using he
  · intro t ht
    have hs := (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ
      μG hμG level R hR P H realization).laplacian_selfadjoint
    have ha : a 0 = ((8 * (d : ℝ) / 9 : ℝ) : ℂ) := by
      rw [KPContinuation.spectralCoordinate_zero]
      push_cast
      rfl
    rw [ha] at ht hg
    exact FourierContinuation.ResidualHilbertCenters.first_graph_eigentest_pairing
      Δactual hs (8 * (d : ℝ) / 9) (deriv a 0) t (w 0) (deriv w 0) (source.h 0) ht hg
end DedekindZetaZeroFree.KPContActualHilbertSimpleGerms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.RegularizedCenterSource
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CommonSphericalDisk.CuspidalCancellation renaming cleared_center_unique → cleared_center_unique
open _root_.DedekindZetaZeroFree.KPBelowThresholdResolvent renaming eigen_nonneg → eigen_nonneg
open KPGlobalResidualConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

include realization hι hf buffer in
theorem actual_cleared_center_source_eigentest_pairing
    (r : ℝ) (hr : 0 < r) (_hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (w : ℂ → KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hw : DifferentiableOn ℂ w (Metric.ball 0 r))
    (he : ∀ s ∈ Metric.ball 0 r, s ≠ 0 → w s = s •
      KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U
        R.adelicHaar R.adelic_isHaar rfl realization ι buffer
        KPContinuation.spectralDomain f χ source s)
    (t : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (ht : (t, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • t) ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ level R P H
        R.adelicHaar R.adelic_isHaar rfl realization).graph) :
    inner ℂ t (source.h 0) =
      deriv (KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)) 0 *
        inner ℂ t (w 0) := by
  obtain ⟨r',hr',hb',w',hw',he',hp⟩ :=
    KPContActualHilbertSimpleGerms.actual_simple_germs_zero_eigentest_pairing
      F ζ hζ C R P H U R.adelicHaar R.adelic_isHaar rfl realization
      ι buffer KPContinuation.spectralDomain f χ source hι
      (stageConclusions F ζ hζ C R P H U ι hι)
      KPContinuation.spectralDomain_isOpen (fun _ hs => hs) hf
      (by norm_num [KPContinuation.spectralDomain])
  have heq : w 0 = w' 0 := cleared_center_unique
    (KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U
      R.adelicHaar R.adelic_isHaar rfl realization ι buffer
      KPContinuation.spectralDomain f χ source)
    w w' 0 r r' hr hr' hw hw' (by simpa only [sub_zero] using he)
      (by simpa only [sub_zero] using he')
  rw [heq]
  exact hp t ht

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.StandardIntegralConvergence
section








noncomputable section
open scoped Classical NumberField ENNReal DedekindZetaZeroFree.KPAdditiveFundamentalDomain
open MeasureTheory NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable {T : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ T D R P H)
local notation "V" => KPMsRationalCompactCrossPairing.Vplus F ζ hζ D
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
local notation "Adeles" => KPGlobalTorusFunctionData.Adeles F
local notation "W" => KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (KPCubicCoverConstruction.adelicW F ζ hζ)
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming rational → rational
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming scalar_rational_borel_invariant → scalar_rational_borel_invariant
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming compatible_unipotent → compatible_unipotent
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming section_signed_weyl → section_signed_weyl
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming literal_compact_majorants → literal_compact_majorants
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming actual_sourceFlat_continuous → actual_sourceFlat_continuous
private theorem actual_upper_root_continuous : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
  letI : ∀ v : KPHilbert.Place F, TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI : TopologicalSpace (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) :=
    KPAdelicCoverRestrictedProduct.restrictedTopology F ζ hζ
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hcoord (v : KPHilbert.Place F) :
      Continuous (fun x : KPGlobalTorusFunctionData.Adeles F =>
        KPStandardLocalRootLifts.N F ζ hζ v
          (KPAdelicCoverRestrictedProduct.adeleEval F v x)) := by
    cases v with
    | inl w =>
      exact (KPStandardLocalRootLifts.complex_N_continuous F ζ hζ w).comp
        ((continuous_apply w).comp continuous_fst)
    | inr q =>
      exact (KPStandardLocalRootLifts.finite_N_continuous F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).comp
        ((RestrictedProduct.continuous_eval q).comp continuous_snd)
  let U : Set (KPGlobalTorusFunctionData.Adeles F) :=
    {x | ∀ q, ¬ KPAdelicCoverRestrictedProduct.Bad F q →
      x.2 q ∈ q.adicCompletionIntegers F}
  have hU : IsOpen U :=
    (RestrictedProduct.isOpen_forall_imp_mem
      (fun q : HeightOneSpectrum (𝓞 F) => Valued.isOpen_valuationSubring
        (q.adicCompletion F))).preimage continuous_snd
  have h0 : (0 : KPGlobalTorusFunctionData.Adeles F) ∈ U := by
    intro q hq
    exact zero_mem _
  let S : Set (KPHilbert.Place F) :=
    {v | match v with | .inl _ => True | .inr q => ¬ KPAdelicCoverRestrictedProduct.Bad F q}
  have hS : Filter.cofinite ≤ Filter.principal S := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ v in Filter.cofinite, v ∈ S
    rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
    exact ⟨Set.toFinite _, by simpa [S] using KPAdelicCoverRestrictedProduct.bad_finite F⟩
  have hmem (x : U) (v : KPHilbert.Place F) (hv : v ∈ S) :
      KPStandardLocalRootLifts.N F ζ hζ v
        (KPAdelicCoverRestrictedProduct.adeleEval F v x) ∈
          KPAdelicCoverRestrictedProduct.compact F ζ hζ v := by
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q =>
      have hi (t : q.adicCompletion F) :
          t ∈ KPTameCompact.O F q ↔ t ∈ q.adicCompletionIntegers F := by
        letI : ValuativeRel (q.adicCompletion F) :=
          ClassFieldTheory.finitePlaceCompletionValuativeRel F q
        change (ValuativeRel.valuation (q.adicCompletion F)) t ≤ 1 ↔ Valued.v t ≤ 1
        rw [← Valuation.vle_one_iff]
        letI : Valued.v.Compatible := Valuation.Compatible.ofValuation
          (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))
        exact Valuation.vle_one_iff Valued.v
      have hx : x.val.2 q ∈ KPTameCompact.O F q := (hi _).mpr (x.property q hv)
      simp only [KPAdelicCoverRestrictedProduct.compact,
        KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hv]
      refine ⟨KPStandardLocalRootLifts.integralN F q ⟨_, hx⟩, ?_⟩
      exact (KPStandardLocalRootLifts.N_eq_compact F ζ hζ q
        (fun h3 => hv (Or.inr h3)) ⟨_, hx⟩).symm
  let f : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _))
      (Filter.principal S) :=
    fun x => ⟨fun v => KPStandardLocalRootLifts.N F ζ hζ v
      (KPAdelicCoverRestrictedProduct.adeleEval F v x), hmem x⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi (fun v => (hcoord v).comp continuous_subtype_val))
  have hrt : ContinuousAt (KPGlobalTorusFunctionData.rootTuple F ζ hζ) 0 := by
    have hr : Continuous (U.domRestrict (KPGlobalTorusFunctionData.rootTuple F ζ hζ)) :=
      (RestrictedProduct.continuous_inclusion hS).comp hf
    exact (continuousOn_iff_continuous_restrict.mpr hr).continuousAt (hU.mem_nhds h0)
  have hN : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
    have hh : Continuous (KPGlobalTorusFunctionData.Nhom F ζ hζ) := by
      apply continuous_of_continuousAt_one
      exact QuotientGroup.continuous_mk.continuousAt.comp
        (QuotientGroup.continuous_mk.continuousAt.comp hrt)
    exact hh
  exact hN

private theorem rationalLift_eq (γ : Matrix.ProjGenLinGroup (Fin 2) F) :
    KPLiteralRaw.rationalLift F ζ hζ γ = rational F ζ hζ γ := by
  have hm : Matrix.ProjGenLinGroup.mk (Quotient.out γ) = γ := Quotient.out_eq' γ
  calc
    KPLiteralRaw.rationalLift F ζ hζ γ = rational F ζ hζ
        (Matrix.ProjGenLinGroup.mk (Quotient.out γ)) := rfl
    _ = rational F ζ hζ γ := congrArg (rational F ζ hζ) hm

private theorem open_cell_term (s : ℂ) (v : V) (g : G) (t : F) (x : Adeles) :
    (A.sourceFlat s v).val
      (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out (KPChamberBruhatTwoCells.cellIndex F (some t))) *
        (KPGlobalTorusFunctionData.N F ζ hζ x * g)) =
    (A.sourceFlat s v).val
      (W * KPGlobalTorusFunctionData.N F ζ hζ
        (algebraMap F Adeles t + x) * g) := by
  let v' := A.sourceFlat s v
  change v'.val _ = v'.val _
  rw [rationalLift_eq]
  change KPChamberBruhatTwoCells.rationalTerm F (rational F ζ hζ)
    v'.val (KPGlobalTorusFunctionData.N F ζ hζ x * g)
    (KPChamberBruhatTwoCells.cellIndex F (some t)) = _
  simp only [KPChamberBruhatTwoCells.cellIndex]
  rw [KPChamberBruhatTwoCells.rationalTerm_eq F _ _
    (scalar_rational_borel_invariant F ζ hζ s v')]
  have h := KPChamberBruhatTwoCells.open_cell_translate F (rational F ζ hζ)
    (KPGlobalTorusFunctionData.Nhom F ζ hζ) (compatible_unipotent F ζ hζ)
    v'.val t x g
  change v'.val (_ * (KPGlobalTorusFunctionData.N F ζ hζ x * g)) = _
  dsimp only [KPGlobalTorusFunctionData.Nhom, MonoidHom.coe_mk, OneHom.coe_mk] at h
  simp only [toAdd_ofAdd] at h
  rw [← mul_assoc, h]
  simpa only [mul_assoc] using section_signed_weyl F ζ hζ s v'
    (KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F Adeles t + x) * g)

 theorem actual_standard_integrable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ) (μ : Measure Adeles) [μ.IsAddHaarMeasure]
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (v : V) (g : G) :
    KPGlobalEisensteinData.IntertwinerIntegrable μ
      (W)
      (KPGlobalTorusFunctionData.N F ζ hζ) (A.sourceFlat s v).val g := by
  have :=  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let D := KPAdditiveFundamentalDomain.domain F
  let K : Set Adeles := closure (KPAdditiveFundamentalDomain.archParallelepiped F) ×ˢ
    (KPAdelicTopology.integralAdeles F : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
  have hK : IsCompact K := KPAdditiveFundamentalDomain.compact_closed_cover F
  have hDK : D ⊆ K := by
    intro x hx
    exact ⟨subset_closure hx.1, hx.2⟩
  let C := (fun x : Adeles => KPGlobalTorusFunctionData.N F ζ hζ x * g) '' K
  have hN := actual_upper_root_continuous F ζ hζ
  have hA : IsCompact C := hK.image (hN.mul continuous_const)
  obtain ⟨b, hb, hbound⟩ := literal_compact_majorants F ζ hζ A U s hs v C hA
  let h : Adeles → ℂ := fun x => (A.sourceFlat s v).val
    (W * KPGlobalTorusFunctionData.N F ζ hζ x * g)
  have hh : Measurable h := by
    have hc := actual_sourceFlat_continuous A U s v
    exact (hc.comp ((continuous_const.mul hN).mul continuous_const)).measurable
  have hsum_bound : ∀ x ∈ D,
      (∑' t : F, ENNReal.ofReal ‖h (algebraMap F Adeles t + x)‖) ≤
        ∑' q, ENNReal.ofReal (b q) := by
    intro x hx
    let e : F → KPChamberBruhatTwoCells.RationalQuotient F :=
      fun t => KPChamberBruhatTwoCells.cellIndex F (some t)
    have he : Function.Injective e :=
      (KPChamberBruhatTwoCells.cellIndex_bijective F).1.comp (Option.some_injective F)
    have ht : ∀ t, ‖h (algebraMap F Adeles t + x)‖ ≤ b (e t) := by
      intro t
      have hq := hbound (e t) (KPGlobalTorusFunctionData.N F ζ hζ x * g)
        ⟨x, hDK hx, rfl⟩
      simpa only [e, open_cell_term, h] using hq
    exact (ENNReal.tsum_le_tsum (fun t => ENNReal.ofReal_le_ofReal (ht t))).trans
      (ENNReal.tsum_comp_le_tsum_of_injective he (fun q => ENNReal.ofReal (b q)))
  have : MeasurableConstVAdd F Adeles := ⟨fun t =>
    (measurable_const.add measurable_id : Measurable (fun x : Adeles => algebraMap F Adeles t + x))⟩
  have : VAddInvariantMeasure F Adeles μ := ⟨fun t S hS => by
    have hp := measurePreserving_add_left μ (algebraMap F Adeles t)
    exact hp.measure_preimage hS.nullMeasurableSet⟩
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hfd := KPAdditiveFundamentalDomain.isAddFundamentalDomain F μ
  have hfinite : (∫⁻ x : Adeles, ENNReal.ofReal ‖h x‖ ∂μ) < ⊤ := by
    rw [hfd.lintegral_eq_tsum'']
    rw [← lintegral_tsum]
    · have hle : (∫⁻ x in D, ∑' t : F, ENNReal.ofReal ‖h (algebraMap F Adeles t + x)‖
          ∂μ) ≤ ∫⁻ _ in D, ∑' q, ENNReal.ofReal (b q) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (KPAdditiveFundamentalDomain.domain_measurableSet F)] with x hx
        exact hsum_bound x hx
      apply lt_of_le_of_lt hle
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      apply ENNReal.mul_lt_top _ (KPAdditiveFundamentalDomain.domain_mass F μ).2
      have he : ∑' q, ENNReal.ofReal (b q) = ∑' q, ENNReal.ofReal (max (b q) 0) := by
        congr 1; funext q; simp
      have hpos : Summable (fun q => max (b q) 0) :=
        Summable.of_nonneg_of_le (fun q => le_max_right (b q) 0)
          (fun q => by
            change max (b q) 0 ≤ |b q|
            exact max_le (le_abs_self (b q)) (abs_nonneg (b q))) hb.norm
      rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun q => le_max_right _ _) hpos]
      exact ENNReal.ofReal_ne_top.lt_top
    · intro t
      exact (hh.comp (measurable_const.add measurable_id)).norm.ennreal_ofReal.aemeasurable
  exact ⟨hh.aestronglyMeasurable, by simpa only [HasFiniteIntegral, ofReal_norm] using hfinite⟩

end DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ChamberIntegrals.AdelicBoxExhaustion
section







noncomputable section
open scoped NumberField Classical Topology
open MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.FullSourceExhaustion
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "W" => KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
  (KPCubicCoverConstruction.adelicW F ζ hζ)
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming actual_standard_integrable → actual_standard_integrable
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming section_signed_weyl → section_signed_weyl
open _root_.DedekindZetaZeroFree.KPGlobalResidualKernel.ChamberNorm.Actual renaming rational → rational

theorem adelicBox_monotone : Monotone (TraceBox.adelicBox F) := by
  intro S T hST a ha
  change a.2 ∈ Set.range (KPAdditiveHaar.chartMap F S) at ha
  change a.2 ∈ Set.range (KPAdditiveHaar.chartMap F T)
  rw [KPAdditiveHaar.chartMap_range] at ha ⊢
  intro q hq
  exact ha q (fun h => hq (hST h))

theorem adelicBox_iUnion : (⋃ E, TraceBox.adelicBox F E) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  have hfin : {q | ¬ a.2 q ∈ q.adicCompletionIntegers F}.Finite :=
    Filter.eventually_cofinite.mp a.2.property
  apply Set.mem_iUnion.mpr
  refine ⟨hfin.toFinset, ?_⟩
  change a.2 ∈ Set.range (KPAdditiveHaar.chartMap F hfin.toFinset)
  rw [KPAdditiveHaar.chartMap_range]
  intro q hq
  by_contra hbad
  exact hq ((Set.Finite.mem_toFinset hfin).mpr hbad)

theorem adelicBox_measurable (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
    MeasurableSet (TraceBox.adelicBox F E) := by
  have ho := (KPAdditiveHaar.chartMap_isOpenEmbedding F E).isOpen_range
  have hc : Continuous (fun a : A F => a.2) := continuous_snd
  have hb : IsOpen (TraceBox.adelicBox F E) := ho.preimage hc
  exact hb.measurableSet

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.FullSourceExhaustion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.BoxFiberIntegral
section








noncomputable section
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming adelic_measure_box → adelic_measure_box
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming finite_measure_sigmaFinite → finite_measure_sigmaFinite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming arch_measure_sigmaFinite → arch_measure_sigmaFinite
local instance cofactorArchMeasurable (F : Type) [Field F] [NumberField F] : MeasurableSpace (NumberField.InfiniteAdeleRing F) := borel _
local instance cofactorArchBorel (F : Type) [Field F] [NumberField F] : BorelSpace (NumberField.InfiniteAdeleRing F) := ⟨rfl⟩
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming forwardSection_real_formula → forwardSection_real_formula
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem box_fiber_integral (E Q : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (hEQ : E ⊆ Q) (hD : localDifferentSupport F ⊆ (Q : Set _))
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (z : ℂ) (hz : KPRankOneShellContinuation.convergenceHalfPlane .plus z)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    (∫ x : KPGlobalTorusFunctionData.Adeles F,
      (coreFlatFiber R P C (cofactorSourceCore R P C E hE φ) z
        (chamberRaw F ζ hζ x)).val.val t
        ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
      (∫ u : ∀ q : Q, LocalField F q.val,
        ActualCofactor.rationalChamberIntegrand F ζ hζ P C Q (hE.trans hEQ)
          (ExteriorTensorHaar.enlargedProfiles F ζ hζ P C E Q hE φ z) t z u
          ∂Measure.pi (fun q : Q => localNormalizedHaar F q.val)) *
      ∏ _w : InfinitePlace F, ∫ u : ℂ, TraceBox.complexIntegrand z u
        ∂((2 : ENNReal) • KPCplxCharacterHaar.euclideanArea) := by
  let ψ := ExteriorTensorHaar.enlargedProfiles F ζ hζ P C E Q hE φ z
  let f := ActualCofactor.rationalChamberIntegrand F ζ hζ P C Q (hE.trans hEQ) ψ t z
  have hpin : (∫ x : KPGlobalTorusFunctionData.Adeles F,
      (coreFlatFiber R P C (cofactorSourceCore R P C E hE φ) z
        (chamberRaw F ζ hζ x)).val.val t
        ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
      ∫ x : KPGlobalTorusFunctionData.Adeles F, TraceBox.archCylinder F z x.1 *
        f (fun q => x.2 q.val)
        ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (FullSourceExhaustion.adelicBox_measurable F Q)] with x hx
    exact box_fiber_cylinder R P C E Q hE hEQ φ x hx z t
  rw [hpin]
  let := finite_measure_sigmaFinite F
  let := arch_measure_sigmaFinite F
  let e : (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ≃ₜ
      KPGlobalTorusFunctionData.Adeles F := Homeomorph.refl _
  have he : @MeasurableEmbedding (InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (KPGlobalTorusFunctionData.Adeles F)
      inferInstance inferInstance (fun a => a) := e.measurableEmbedding
  rw [adelic_measure_box F Q, he.integral_map]
  change (∫ x : InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F,
    TraceBox.archCylinder F z x.1 * f (fun q => x.2 q.val) ∂_) = _
  rw [integral_prod_mul (TraceBox.archCylinder F z)
    (fun a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F => f (fun q => a q.val)), KPAdditiveHaar.finiteMeasure_chart F Q hD,
    (KPAdditiveHaar.chartMap_isOpenEmbedding F Q).measurableEmbedding.integral_map]
  have hc : (fun b : KPAdditiveHaar.Chart F Q =>
      f (fun q => KPAdditiveHaar.chartMap F Q b q.val)) = fun b => f b.1 := by
    funext b
    apply congrArg f
    funext q
    change (if h : q.val ∈ Q then b.1 ⟨q.val,h⟩ else _) = b.1 q
    rw [dite_eq_left q.property]
  rw [hc, ChamberReferenceInsertion.rational_chamber_chart_integral F ζ hζ P C Q
    (hE.trans hEQ) ψ t z hz, ChamberReferenceInsertion.arch_chamber_integral F ζ hζ]
  rw [← (ActualCofactor.rational_finite_chamber_integral F ζ hζ P C Q (hE.trans hEQ) ψ t z hz).2]
  exact mul_comm _ _

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicBoxProductIntegration
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming adelic_measure_box → adelic_measure_box
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming finite_measure_sigmaFinite → finite_measure_sigmaFinite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming arch_measure_sigmaFinite → arch_measure_sigmaFinite
local instance currentArchMeasurable (F : Type) [Field F] [NumberField F] : MeasurableSpace (InfiniteAdeleRing F) := borel _
local instance currentArchBorel (F : Type) [Field F] [NumberField F] : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩
namespace DedekindZetaZeroFree.FourierContinuation.CurrentBoxProductHaar
open KPLocalPrincipalSeries KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable (F : Type) [Field F] [NumberField F]
set_option backward.isDefEq.respectTransparency false

theorem chart_integral (Q : Finset (KPFinitePlace F))
    (f : (∀ q : Q, q.val.adicCompletion F) → ℂ) :
    (∫ x : KPAdditiveHaar.Chart F Q, f x.1 ∂KPAdditiveHaar.chartMeasure F Q) =
      ∫ x, f x ∂Measure.pi (fun q : Q => localNormalizedHaar F q.val) := by
  let : ∀ q : {q : KPFinitePlace F // q ∉ Q},
      IsProbabilityMeasure (KPAdditiveHaar.integerProbabilityMeasure F q.val) :=
    fun q => KPAdditiveHaar.integerProbabilityMeasure_isProbabilityMeasure F q.val
  have h := integral_fun_fst
    (μ := Measure.pi (fun q : Q => localNormalizedHaar F q.val))
    (ν := Measure.infinitePi (fun q : {q : KPFinitePlace F // q ∉ Q} =>
      KPAdditiveHaar.integerProbabilityMeasure F q.val)) f
  simpa only [KPAdditiveHaar.chartMeasure, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h

theorem box_product_integral (Q : Finset (KPFinitePlace F))
    (hD : localDifferentSupport F ⊆ (Q : Set _))
    (f : InfiniteAdeleRing F → ℂ) (g : (∀ q : Q, q.val.adicCompletion F) → ℂ) :
    (∫ x : KPGlobalTorusFunctionData.Adeles F, f x.1 * g (fun q => x.2 q.val)
      ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
      (∫ x, f x ∂KPAdditiveHaar.archMeasure F) *
      (∫ y, g y ∂Measure.pi (fun q : Q => localNormalizedHaar F q.val)) := by
  let := finite_measure_sigmaFinite F
  let := arch_measure_sigmaFinite F
  let e : (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ≃ₜ
      KPGlobalTorusFunctionData.Adeles F := Homeomorph.refl _
  have he : @MeasurableEmbedding (InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (KPGlobalTorusFunctionData.Adeles F)
      inferInstance inferInstance (fun a => a) := e.measurableEmbedding
  rw [adelic_measure_box F Q, he.integral_map]
  change (∫ x : InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F,
    f x.1 * g (fun q => x.2 q.val) ∂_) = _
  rw [integral_prod_mul f (fun a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F => g (fun q => a q.val)),
    KPAdditiveHaar.finiteMeasure_chart F Q hD,
    (KPAdditiveHaar.chartMap_isOpenEmbedding F Q).measurableEmbedding.integral_map]
  have hc : (fun b : KPAdditiveHaar.Chart F Q =>
      g (fun q => KPAdditiveHaar.chartMap F Q b q.val)) = fun b => g b.1 := by
    funext b
    apply congrArg g
    funext q
    change (if h : q.val ∈ Q then b.1 ⟨q.val,h⟩ else _) = b.1 q
    rw [dite_eq_left q.property]
  rw [hc, chart_integral]

theorem finite_head_integrable (Q : Finset (KPFinitePlace F))
    (hD : localDifferentSupport F ⊆ (Q : Set _))
    (g : (∀ q : Q, q.val.adicCompletion F) → ℂ)
    (hg : Integrable g (Measure.pi (fun q : Q => localNormalizedHaar F q.val))) :
    Integrable (fun a : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F => g (fun q => a q.val))
      ((KPAdditiveHaar.finiteMeasure F).restrict (Set.range (KPAdditiveHaar.chartMap F Q))) := by
  rw [KPAdditiveHaar.finiteMeasure_chart F Q hD,
    (KPAdditiveHaar.chartMap_isOpenEmbedding F Q).measurableEmbedding.integrable_map_iff]
  have hc : (fun b : KPAdditiveHaar.Chart F Q =>
      g (fun q => KPAdditiveHaar.chartMap F Q b q.val)) = fun b => g b.1 := by
    funext b
    apply congrArg g
    funext q
    change (if h : q.val ∈ Q then b.1 ⟨q.val,h⟩ else _) = b.1 q
    rw [dite_eq_left q.property]
  change Integrable (fun b => g (fun q => KPAdditiveHaar.chartMap F Q b q.val)) _
  rw [hc]
  let : ∀ q : {q : KPFinitePlace F // q ∉ Q},
      IsProbabilityMeasure (KPAdditiveHaar.integerProbabilityMeasure F q.val) :=
    fun q => KPAdditiveHaar.integerProbabilityMeasure_isProbabilityMeasure F q.val
  exact hg.comp_fst _

theorem box_product_integrable (Q : Finset (KPFinitePlace F))
    (hD : localDifferentSupport F ⊆ (Q : Set _))
    (f : InfiniteAdeleRing F → ℂ) (g : (∀ q : Q, q.val.adicCompletion F) → ℂ)
    (hf : Integrable f (KPAdditiveHaar.archMeasure F))
    (hg : Integrable g (Measure.pi (fun q : Q => localNormalizedHaar F q.val))) :
    Integrable (fun x : KPGlobalTorusFunctionData.Adeles F => f x.1 * g (fun q => x.2 q.val))
      ((KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) := by
  let := finite_measure_sigmaFinite F
  let := arch_measure_sigmaFinite F
  let e : (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ≃ₜ
      KPGlobalTorusFunctionData.Adeles F := Homeomorph.refl _
  have he : @MeasurableEmbedding (InfiniteAdeleRing F ×
      IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) (KPGlobalTorusFunctionData.Adeles F)
      inferInstance inferInstance (fun a => a) := e.measurableEmbedding
  rw [adelic_measure_box F Q, he.integrable_map_iff]
  exact hf.mul_prod (finite_head_integrable F Q hD g hg)

end DedekindZetaZeroFree.FourierContinuation.CurrentBoxProductHaar

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ArchimedeanProductIntegration
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
local instance currentArchProductMeasurable (F : Type) [Field F] [NumberField F] : MeasurableSpace (InfiniteAdeleRing F) := borel _
local instance currentArchProductBorel (F : Type) [Field F] [NumberField F] : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩
namespace DedekindZetaZeroFree.FourierContinuation.CurrentArchProductHaar
variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
set_option backward.isDefEq.respectTransparency false

def coordinate (w : InfinitePlace F) (x : InfiniteAdeleRing F) : ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (NumberField.IsTotallyComplex.isComplex w) (x w)

theorem arch_product_integral (f : InfinitePlace F → ℂ → ℂ) :
    (∫ x : InfiniteAdeleRing F, ∏ w, f w (coordinate F w x)
      ∂KPAdditiveHaar.archMeasure F) =
    ∏ w, ∫ z : ℂ, f w z ∂((2 : ENNReal) • KPCplxCharacterHaar.euclideanArea) := by
  let e : InfinitePlace F ≃ {w : InfinitePlace F // w.IsComplex} :=
    { toFun := fun w => ⟨w, NumberField.IsTotallyComplex.isComplex w⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hp (x : InfiniteAdeleRing F) :
      (∏ w, f w (coordinate F w x)) =
        TateTensorProfile.archTensor F (fun w => f w.val) (PoissonArch.infiniteAdeleToSpace F x) := by
    rw [TateTensorProfile.archTensor, PoissonArch.infiniteAdeleToSpace_coordinates]
    rw [← e.prod_comp]
    apply Finset.prod_congr rfl
    intro w _
    simp [coordinate, e, InfiniteAdeleRing.ringEquiv_mixedSpace_apply, InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  simp_rw [hp]
  have he : MeasurableEmbedding ((PoissonArch.infiniteAdeleToSpace F).symm :
      PoissonArch.Space F → InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.measurableEmbedding
  rw [KPAdditiveHaar.archMeasure, he.integral_map]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [TateTensorProfile.archTensor_integral]
  rw [← e.prod_comp (fun w => ∫ z : ℂ, f w.val z)]
  simp only [integral_smul_measure, ENNReal.toReal_ofNat, RCLike.real_smul_eq_coe_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  simp [PoissonArch.haarScalar, InfinitePlace.nrComplexPlaces]
  rw [Fintype.card_congr e.symm]

theorem arch_product_integrable (f : InfinitePlace F → ℂ → ℂ)
    (hf : ∀ w, Integrable (f w) ((2 : ENNReal) • KPCplxCharacterHaar.euclideanArea)) :
    Integrable (fun x : InfiniteAdeleRing F => ∏ w, f w (coordinate F w x))
      (KPAdditiveHaar.archMeasure F) := by
  let e : InfinitePlace F ≃ {w : InfinitePlace F // w.IsComplex} :=
    { toFun := fun w => ⟨w, NumberField.IsTotallyComplex.isComplex w⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hp (x : InfiniteAdeleRing F) :
      (∏ w, f w (coordinate F w x)) =
        TateTensorProfile.archTensor F (fun w => f w.val) (PoissonArch.infiniteAdeleToSpace F x) := by
    rw [TateTensorProfile.archTensor, PoissonArch.infiniteAdeleToSpace_coordinates]
    rw [← e.prod_comp]
    apply Finset.prod_congr rfl
    intro w _
    simp [coordinate, e, InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
      InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  simp_rw [hp]
  have he : MeasurableEmbedding ((PoissonArch.infiniteAdeleToSpace F).symm :
      PoissonArch.Space F → InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).symm.toHomeomorph.measurableEmbedding
  rw [KPAdditiveHaar.archMeasure, he.integrable_map_iff]
  change Integrable (fun x => TateTensorProfile.archTensor F (fun w => f w.val)
    ((PoissonArch.infiniteAdeleToSpace F) ((PoissonArch.infiniteAdeleToSpace F).symm x))) _
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  apply TateTensorProfile.archTensor_integrable_of_factors
  intro w
  exact (integrable_smul_measure (by norm_num : (2 : ENNReal) ≠ 0)
    (by norm_num : (2 : ENNReal) ≠ ⊤)).mp (hf w.val)

end DedekindZetaZeroFree.FourierContinuation.CurrentArchProductHaar

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RootBoxCoordinates
section







noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentBoxCoordinateHaar
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
variable (Q : Finset (KPFinitePlace F))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def Root : InfinitePlace F ⊕ Q → Type
  | .inl _ => ℂ
  | .inr q => q.val.adicCompletion F
instance rootMeasurable : ∀ i, MeasurableSpace (Root F Q i)
  | .inl _ => inferInstanceAs (MeasurableSpace ℂ)
  | .inr q => inferInstanceAs (MeasurableSpace (q.val.adicCompletion F))
def rootMeasure : ∀ i, Measure (Root F Q i)
  | .inl _ => (2 : ENNReal) • KPCplxCharacterHaar.euclideanArea
  | .inr q => localNormalizedHaar F q.val
def coordinate (y : KPGlobalTorusFunctionData.Adeles F) : ∀ i, Root F Q i
  | .inl w => CurrentArchProductHaar.coordinate F w y.1
  | .inr q => y.2 q.val

theorem product_integral (hD : localDifferentSupport F ⊆ (Q : Set _))
    (f : ∀ i, Root F Q i → ℂ) :
    (∫ y : KPGlobalTorusFunctionData.Adeles F, ∏ i, f i (coordinate F Q y i)
      ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
      ∏ i, ∫ x, f i x ∂rootMeasure F Q i := by
  simp only [Fintype.prod_sum_type]
  change (∫ y : KPGlobalTorusFunctionData.Adeles F,
    (∏ w, f (.inl w) (CurrentArchProductHaar.coordinate F w y.1)) *
    (∏ q : Q, f (.inr q) (y.2 q.val)) ∂_) = _
  have h := CurrentBoxProductHaar.box_product_integral F Q hD
    (fun x => ∏ w, f (.inl w) (CurrentArchProductHaar.coordinate F w x))
    (fun x => ∏ q : Q, f (.inr q) (x q))
  refine h.trans ?_
  rw [CurrentArchProductHaar.arch_product_integral]
  have hp := integral_fintype_prod_eq_prod (fun q : Q => f (.inr q))
    (μ := fun q : Q => localNormalizedHaar F q.val)
  exact congrArg (fun x => (∏ w, ∫ z, f (.inl w) z
    ∂((2 : ENNReal) • KPCplxCharacterHaar.euclideanArea)) * x) hp

theorem product_integrable (hD : localDifferentSupport F ⊆ (Q : Set _))
    (f : ∀ i, Root F Q i → ℂ)
    (hf : ∀ i, Integrable (f i) (rootMeasure F Q i)) :
    Integrable (fun y : KPGlobalTorusFunctionData.Adeles F => ∏ i, f i (coordinate F Q y i))
      ((KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) := by
  simp only [Fintype.prod_sum_type]
  change Integrable (fun y : KPGlobalTorusFunctionData.Adeles F =>
    (∏ w, f (.inl w) (CurrentArchProductHaar.coordinate F w y.1)) *
    (∏ q : Q, f (.inr q) (y.2 q.val))) _
  exact CurrentBoxProductHaar.box_product_integrable F Q hD
    (fun x => ∏ w, f (.inl w) (CurrentArchProductHaar.coordinate F w x))
    (fun x => ∏ q : Q, f (.inr q) (x q))
    (CurrentArchProductHaar.arch_product_integrable F _ (fun w => hf (.inl w)))
    (Integrable.fintype_prod_dep (fun q => hf (.inr q)))

end DedekindZetaZeroFree.FourierContinuation.CurrentBoxCoordinateHaar

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LevelProfiles.ProductIntegration
section








noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def fullIndex (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q) :
    InfinitePlace F ⊕ Q ≃ (fullLevel R P C Q hQ).val where
  toFun
    | .inl w => ⟨.inl w, by simp [fullLevel, LiteralSource.cofactorSourceLevel]⟩
    | .inr q => ⟨.inr q.val, by simpa [fullLevel, LiteralSource.cofactorSourceLevel] using q.property⟩
  invFun j := by
    rcases j with ⟨j,hj⟩
    cases j with
    | inl w => exact .inl w
    | inr q => exact .inr ⟨q, by simpa [fullLevel, LiteralSource.cofactorSourceLevel] using hj⟩
  left_inv j := by cases j <;> rfl
  right_inv j := by rcases j with ⟨j,hj⟩; cases j <;> rfl

def fullProfile (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (f : ∀ j : (fullLevel R P C Q hQ).val, RootPoint R j.val → ℂ) :
    ∀ i, CurrentBoxCoordinateHaar.Root F Q i → ℂ
  | .inl w => f (fullIndex R P C Q hQ (.inl w))
  | .inr q => f (fullIndex R P C Q hQ (.inr q))

theorem fullProfile_product (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (f : ∀ j : (fullLevel R P C Q hQ).val, RootPoint R j.val → ℂ)
    (y : KPGlobalTorusFunctionData.Adeles F) :
    (∏ j, f j (rootCoordinate R y j.val)) =
      ∏ i, fullProfile R P C Q hQ f i
        (@CurrentBoxCoordinateHaar.coordinate F _ _
          (primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12) Q y i) := by
  rw [← (fullIndex R P C Q hQ).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  cases i <;> rfl

theorem fullProfile_integral (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (f : ∀ j : (fullLevel R P C Q hQ).val, RootPoint R j.val → ℂ)
    (i : InfinitePlace F ⊕ Q) :
    (∫ x, fullProfile R P C Q hQ f i x ∂CurrentBoxCoordinateHaar.rootMeasure F Q i) =
      ∫ x, f (fullIndex R P C Q hQ i) x
        ∂arithmeticRootMeasure R N (fullIndex R P C Q hQ i).val := by
  cases i with
  | inl w => rfl
  | inr q =>
    change (∫ x, f (fullIndex R P C Q hQ (.inr q)) x ∂localNormalizedHaar F q.val) =
      ∫ x, f (fullIndex R P C Q hQ (.inr q)) x ∂N.finiteHaar q.val
    rw [CurrentFiniteHaarBinding.finiteHaar_eq N q.val]

theorem full_product_integral (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (hD : localDifferentSupport F ⊆ (Q : Set _))
    (f : ∀ j : (fullLevel R P C Q hQ).val, RootPoint R j.val → ℂ) :
    (∫ y : KPGlobalTorusFunctionData.Adeles F, ∏ j, f j (rootCoordinate R y j.val)
      ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
      ∏ j, ∫ x, f j x ∂arithmeticRootMeasure R N j.val := by
  letI := primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  simp_rw [fullProfile_product R P C Q hQ f]
  rw [CurrentBoxCoordinateHaar.product_integral F Q hD]
  simp_rw [fullProfile_integral R N P C Q hQ f]
  exact (fullIndex R P C Q hQ).prod_comp (fun j => ∫ x, f j x ∂arithmeticRootMeasure R N j.val)

theorem full_product_integrable (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (hD : localDifferentSupport F ⊆ (Q : Set _))
    (f : ∀ j : (fullLevel R P C Q hQ).val, RootPoint R j.val → ℂ)
    (hf : ∀ j, Integrable (f j) (arithmeticRootMeasure R N j.val)) :
    Integrable (fun y : KPGlobalTorusFunctionData.Adeles F => ∏ j, f j (rootCoordinate R y j.val))
      ((KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) := by
  letI := primitive12_totallyComplex F R.A.zeta12 R.A.primitive_zeta12
  simp_rw [fullProfile_product R P C Q hQ f]
  apply CurrentBoxCoordinateHaar.product_integrable F Q hD
  intro i
  cases i with
  | inl w => exact hf (fullIndex R P C Q hQ (.inl w))
  | inr q =>
    have h := hf (fullIndex R P C Q hQ (.inr q))
    change Integrable _ (N.finiteHaar q.val) at h
    rw [CurrentFiniteHaarBinding.finiteHaar_eq N q.val] at h
    exact h

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LevelProfiles.MultilinearIntegration
section






noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem full_multilinear_integral (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (hD : localDifferentSupport F ⊆ (Q : Set _))
    {J : (fullLevel R P C Q hQ).val → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {V : (fullLevel R P C Q hQ).val → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (e : ∀ i, V i ≃ₗ[ℂ] (J i → ℂ)) (L : MultilinearMap (RingHom.id ℂ) V ℂ)
    (f : ∀ i, RootPoint R i.val → V i) (v : ∀ i, V i)
    (hf : ∀ i j, Integrable (fun x => e i (f i x) j) (arithmeticRootMeasure R N i.val))
    (hv : ∀ i j, e i (v i) j = ∫ x, e i (f i x) j ∂arithmeticRootMeasure R N i.val) :
    Integrable (fun x : KPGlobalTorusFunctionData.Adeles F => L (fun i => f i (rootCoordinate R x i.val)))
      ((KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) ∧
      (∫ x : KPGlobalTorusFunctionData.Adeles F, L (fun i => f i (rootCoordinate R x i.val))
        ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) = L v := by
  let w (i : (fullLevel R P C Q hQ).val) (j : J i) := (e i).symm (Pi.single j 1)
  have he (y : ∀ i, V i) : L y =
      ∑ r : ∀ i, J i, (∏ i, e i (y i) (r i)) * L (fun i => w i (r i)) := by
    have hex (i : (fullLevel R P C Q hQ).val) : y i = ∑ j, e i (y i) j • w i j := by
      apply (e i).injective
      simp only [map_sum, map_smul, w, LinearEquiv.apply_symm_apply]
      rw [← Finset.univ_sum_single (e i (y i))]
      apply Finset.sum_congr rfl
      intro j _
      funext k
      simp [Pi.single_apply]
    calc
      L y = L (fun i => ∑ j, e i (y i) j • w i j) := congrArg L (funext hex)
      _ = ∑ r : ∀ i, J i, (∏ i, e i (y i) (r i)) * L (fun i => w i (r i)) := by
        rw [L.map_sum_finset]
        apply Finset.sum_congr rfl
        intro r _
        simpa only [smul_eq_mul, RingHom.id_apply] using
          L.map_smul_univ (fun i => e i (y i) (r i)) (fun i => w i (r i))
  have hi (r : ∀ i, J i) : Integrable
      (fun x : KPGlobalTorusFunctionData.Adeles F => (∏ i, e i (f i (rootCoordinate R x i.val)) (r i)) * L (fun i => w i (r i)))
      ((KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) := (full_product_integrable R N P C Q hQ hD (fun i x => e i (f i x) (r i)) (fun i => hf i (r i))).mul_const _
  have hef : (fun x : KPGlobalTorusFunctionData.Adeles F => L (fun i => f i (rootCoordinate R x i.val))) =
      (fun x => ∑ r : ∀ i, J i, (∏ i, e i (f i (rootCoordinate R x i.val)) (r i)) * L (fun i => w i (r i))) :=
    funext (fun x => he (fun i => f i (rootCoordinate R x i.val)))
  constructor
  · rw [hef]
    exact integrable_finsetSum _ (fun r _ => hi r)
  · rw [hef, he v]
    rw [integral_finsetSum _ (fun r _ => hi r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [integral_mul_const]
    have hp := full_product_integral R N P C Q hQ hD (fun i x => e i (f i x) (r i))
    rw [hp]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (hv i (r i)).symm

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.EulerFactors.ExteriorNormalization
section







noncomputable section
open scoped Classical NumberField BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false

theorem exteriorFactor_good (E : Finset (KPFinitePlace F))
    (hD : localDifferentSupport F ⊆ (E : Set _))
    (q : KPFinitePlace F) (hq : q ∉ E) (z : ℂ) :
    exteriorFactor R N z (.inr q) = KPGlobalFiniteSIntertwiner.goodFactor F q z := by
  have hm : PoissonS.integerVolume F q = 1 := by
    rw [CurrentFiniteHaarBinding.integerVolume_eq, localHalfDifferentFactor,
      localDifferentExponent_eq_zero_of_not_mem F E hD q hq]
    norm_num
  rw [exteriorFactor, arithmeticRootScale, hm, Complex.ofReal_one, one_mul]
  exact ExteriorVectorHaar.forwardFactor_eq_goodFactor F q (integerHaar R N q)
    (integerHaar_integer R N q) z

theorem full_exterior_product (E Q : Finset (KPFinitePlace F))
    (hE : C.exceptional ⊆ E) (hQ : C.exceptional ⊆ Q)
    (hD : localDifferentSupport F ⊆ (E : Set _)) (z : ℂ) :
    (∏ p ∈ (fullLevel R P C Q hQ).val \ (fullLevel R P C E hE).val,
      exteriorFactor R N z p) = KPGlobalFiniteSIntertwiner.enlargementFactor F E Q z := by
  have he : (fullLevel R P C Q hQ).val \ (fullLevel R P C E hE).val =
      (Q \ E).map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext p
    cases p <;> simp [fullLevel,LiteralSource.cofactorSourceLevel]
  rw [he, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro q hq
  exact exteriorFactor_good R N E hD q (Finset.mem_sdiff.mp hq).2 z

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ParameterBoxIntegral
section






noncomputable section
open scoped Classical NumberField BigOperators TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPLocalPrincipalSeries KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem parameter_box_integrable_and_integral
    (Q : Finset (KPFinitePlace F)) (hQ : C.exceptional ⊆ Q)
    (hD : localDifferentSupport F ⊆ (Q : Set _))
    (J : ∀ q, IwasawaData (C.canonical q).borel) (a : Raw R)
    (t : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain)
    (y : RestrictedTensorSimple.Stage (Plus R N P C) (fullLevel R P C Q hQ).val) :
    Integrable (fun x : KPGlobalTorusFunctionData.Adeles F =>
      parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z y
        (fun j => rootCoordinate R x j.val))
      ((KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) ∧
    (∫ x : KPGlobalTorusFunctionData.Adeles F,
      parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z y
        (fun j => rootCoordinate R x j.val)
      ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
      (parameterStage R N P C J (fullLevel R P C Q hQ) a z y).val.val t := by
  let ev : KPGlobalResidualConstruction.smoothRationalFiber F R.A.zeta12 R.A.primitive_zeta12 →ₗ[ℂ] ℂ :=
    { toFun f := f.val.val t
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let L : MultilinearMap (RingHom.id ℂ) (fun j : (fullLevel R P C Q hQ).val => Fiber R P C j) ℂ :=
    ((ev.comp (comparisonSmooth R P C)).comp
      (RestrictedTensorSimple.stageInclusion (Fiber R P C) (reference R P C) (bad R P C) (fullLevel R P C Q hQ))).compMultilinearMap
      (PiTensorProduct.tprod ℂ)
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    have hi := full_multilinear_integral R N P C Q hQ hD (fun j : (fullLevel R P C Q hQ).val => inducingCoordinates R P C j) L
      (fun j x => parameterKernel R N P C J j (a j) z x (f j))
      (fun j => parameterOutput R N P C J j (a j) z (f j))
      (fun j r => parameterKernel_integrable R N P C J j (a j) z hz (f j) r)
      (fun j r => (parameterKernel_integral R N P C J j (a j) z hz (f j) r).symm)
    have he : (fun x : KPGlobalTorusFunctionData.Adeles F => L (fun j => parameterKernel R N P C J j (a j) z (rootCoordinate R x j.val) (f j))) =
        (fun x => parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z (PiTensorProduct.tprod ℂ f) (fun j => rootCoordinate R x j.val)) := by
      funext x
      simp only [L, parameterStageIntegrand, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        PiTensorProduct.map_tprod]
      rfl
    rw [he] at hi
    have hs : (fun x => parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z (c • PiTensorProduct.tprod ℂ f) (fun j => rootCoordinate R x j.val)) =
        c • (fun x => parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z (PiTensorProduct.tprod ℂ f) (fun j => rootCoordinate R x j.val)) := by
      ext x
      simp only [parameterStageIntegrand, map_smul, map_add, Submodule.coe_smul,
        Submodule.coe_add, Pi.smul_apply, Pi.add_apply]
    rw [hs]
    refine ⟨hi.1.smul c, ?_⟩
    refine (integral_smul c _).trans ((congrArg (fun x : ℂ => c • x) hi.2).trans ?_)
    simp only [parameterStage, map_smul, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      Submodule.coe_smul, Pi.smul_apply]
    rfl
  | add y v hy hv =>
    have he : (fun x => parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z (y + v) (fun j => rootCoordinate R x j.val)) =
        (fun x => parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z y (fun j => rootCoordinate R x j.val)) + (fun x => parameterStageIntegrand R N P C J (fullLevel R P C Q hQ) a t z v (fun j => rootCoordinate R x j.val)) := by
      ext x
      simp only [parameterStageIntegrand, map_smul, map_add, Submodule.coe_smul,
        Submodule.coe_add, Pi.smul_apply, Pi.add_apply]
    rw [he]
    refine ⟨hy.1.add hv.1, ?_⟩
    refine (integral_add hy.1 hv.1).trans ((congrArg₂ (fun x y : ℂ => x + y) hy.2 hv.2).trans ?_)
    simp only [map_add, Submodule.coe_add, Pi.add_apply]

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Cofactors.BoundedRegionExistence
section






noncomputable section
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming adelic_measure_box → adelic_measure_box
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming finite_measure_sigmaFinite → finite_measure_sigmaFinite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming arch_measure_sigmaFinite → arch_measure_sigmaFinite
local instance cofactorProducerArchMeasurable (F : Type) [Field F] [NumberField F] : MeasurableSpace (NumberField.InfiniteAdeleRing F) := borel _
local instance cofactorProducerArchBorel (F : Type) [Field F] [NumberField F] : BorelSpace (NumberField.InfiniteAdeleRing F) := ⟨rfl⟩
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming forwardSection_real_formula → forwardSection_real_formula
open scoped Classical NumberField TensorProduct BigOperators
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem exists_current_boxed_cofactor (E : Finset (KPFinitePlace F))
    (hE : C.exceptional ⊆ E) (hD : localDifferentSupport F ⊆ (E : Set _)) :
    ∃ (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
        (C.canonical q.val).iwasawa .plus)
      (t : KPGlobalTorusFunctionData.E F ζ hζ) (b : ℂ → ℂ),
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1 ∧
      MeromorphicOn b Set.univ ∧ AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      ∀ (Q : Finset (KPFinitePlace F)), E ⊆ Q → ∀ z : ℂ,
        KPRankOneShellContinuation.convergenceHalfPlane .plus z →
        (∫ x : KPGlobalTorusFunctionData.Adeles F,
          (coreFlatFiber R P C (cofactorSourceCore R P C E hE φ) z
            (chamberRaw F ζ hζ x)).val.val t
            ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
          KPGlobalFiniteSIntertwiner.enlargementFactor F E Q z * b z := by
  let J := fun q : E => ActualFullCompactTransport.fullCompactIwasawa F ζ hζ q.val (C.canonical q.val)
  obtain ⟨φ,t,b,ht,hm,ha,hn,hb⟩ :=
    TransportedRationalCofactor.exists_transported_integral_cofactor F ζ hζ P C E hE J
  refine ⟨φ,t,b,ht,hm,ha,hn,?_⟩
  intro Q hEQ z hz
  have hD' : localDifferentSupport F ⊆ (Q : Set _) := fun q hq => hEQ (hD hq)
  rw [box_fiber_integral R P C E Q hE hEQ hD' φ z hz t,
    ExteriorTensorHaar.actual_finite_euler_enlargement F ζ hζ P C E Q hE hEQ hD φ t z hz,
    mul_assoc]
  apply congrArg (KPGlobalFiniteSIntertwiner.enlargementFactor F E Q z * ·)
  have he : b z =
      (∫ u : ∀ q : E, LocalField F q.val,
        ActualCofactor.rationalChamberIntegrand F ζ hζ P C E hE
          (ActualFullCompactTransport.fullCompactProfiles F ζ hζ P C E φ z) t z u
          ∂Measure.pi (fun q : E => localNormalizedHaar F q.val)) *
      ∏ _w : InfinitePlace F, ∫ u : ℂ, TraceBox.complexIntegrand z u
        ∂((2 : ENNReal) • KPCplxCharacterHaar.euclideanArea) := by
    simpa only [ActualCofactor.rationalChamberIntegrand,
      ActualFullCompactTransport.fullCompactProfiles, FiniteSourceTransport.parameterSource_extension,
      TraceBox.complexIntegrand, J] using (hb z hz).2
  exact he.symm

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.BoxIntegral
section






noncomputable section
open scoped Classical NumberField BigOperators TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem current_source_box_integral
    (s : RestrictedTensorSimple.Level (bad R P C))
    (K : Set (Raw R)) (hK : IsCompact K) :
    ∃ E : Finset (KPFinitePlace F), ∃ hsE : s.val.toRight ⊆ E, ∃ hCE : C.exceptional ⊆ E,
      ∀ Q (hEQ : E ⊆ Q), ∀ a ∈ K, ∀ z ∈ KPContinuation.spectralDomain,
      ∀ v : RestrictedTensorSimple.Stage (Plus R N P C) s.val,
        Integrable (fun y : KPGlobalTorusFunctionData.Adeles F =>
          (LiteralSource.coreFlatInsertion R P C
            (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))).val z
            (scalarQuotient F ζ hζ (amalgamation F ζ hζ (chamberRaw F ζ hζ y * a))))
          ((KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) ∧
        (∫ y : KPGlobalTorusFunctionData.Adeles F,
          (LiteralSource.coreFlatInsertion R P C
            (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))).val z
            (scalarQuotient F ζ hζ (amalgamation F ζ hζ (chamberRaw F ζ hζ y * a)))
          ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
          (parameterStage R N P C (fullCompact R P C)
            (fullLevel R P C Q (hCE.trans hEQ)) a z
            (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
              (bad R P C) s (fullLevel R P C Q (hCE.trans hEQ))
              (sourceStage_le_fullLevel R P C s Q _ (hsE.trans hEQ)) v)).val.val 1 := by
  obtain ⟨E,hsE,hCE,hbox⟩ := compact_box_stage R N P C s K hK
  let D := (finite_localDifferentSupport F).toFinset
  let T := E ∪ D
  have hET : E ⊆ T := Finset.subset_union_left
  refine ⟨T,hsE.trans hET,hCE.trans hET,?_⟩
  intro Q hTQ a ha z hz v
  have hEQ : E ⊆ Q := hET.trans hTQ
  have hCQ : C.exceptional ⊆ Q := hCE.trans hEQ
  have hD : localDifferentSupport F ⊆ (Q : Set _) := by
    intro q hq
    exact hTQ (Finset.mem_union_right E ((finite_localDifferentSupport F).mem_toFinset.mpr hq))
  let w := RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s (fullLevel R P C Q hCQ)
      (sourceStage_le_fullLevel R P C s Q hCQ (hsE.trans hEQ)) v
  have hi := parameter_box_integrable_and_integral R N P C Q hCQ hD
    (fullCompact R P C) a 1 z hz w
  have hp := hbox Q hEQ a ha
  have he : (fun y : KPGlobalTorusFunctionData.Adeles F =>
      (LiteralSource.coreFlatInsertion R P C
        (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))).val z
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ (chamberRaw F ζ hζ y * a)))) =ᵐ[
          (KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)]
      (fun y => parameterStageIntegrand R N P C (fullCompact R P C)
        (fullLevel R P C Q hCQ) a 1 z w (fun j => rootCoordinate R y j.val)) := by
    filter_upwards [ae_restrict_mem (FullSourceExhaustion.adelicBox_measurable F Q)] with y hy
    exact hp y hy z v
  exact ⟨hi.1.congr he.symm, (integral_congr_ae he).trans hi.2⟩

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Iwasawa.BorelNormProduct
section






noncomputable section
open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPAdelicCoverRestrictedProduct
open ThetaExpansion MomentSources
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open _root_.DedekindZetaZeroFree.KPLocalTameValuationWhittakerBasis.RawSectionBridge renaming localAbs_norm → localAbs_norm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem raw_projected (raw : Raw R.A) :
    pglProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)) =
      QuotientGroup.mk' (scalarSubgroup F) (restrictedProjection F ζ hζ raw) := by
  simp only [pglProjection, scalarQuotient, projection_amalgamation,
    QuotientGroup.mk'_apply, QuotientGroup.lift_mk', MonoidHom.comp_apply]

theorem raw_borel_upper (raw : Raw R.A)
    (hb : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) ∈ KPGlobalTorusFunctionData.borel F ζ hζ) :
    (restrictedProjection F ζ hζ raw) 1 0 = 0 := by
  obtain ⟨B,hB,hB10⟩ := hb
  have he : QuotientGroup.mk' (scalarSubgroup F) (restrictedProjection F ζ hζ raw) =
      QuotientGroup.mk' (scalarSubgroup F) B := by rw [← raw_projected, hB]
  obtain ⟨z,hz,hzA⟩ := (QuotientGroup.mk'_eq_mk' (N := scalarSubgroup F)).mp he
  obtain ⟨s,rfl⟩ := hz
  have h := congrArg (fun M : AdelicGL2 F => M 1 0) hzA
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
    hB10, mul_zero, add_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
  exact (IsUnit.mul_left_eq_zero ⟨s,rfl⟩).mp h

theorem raw_upperRatio_eval (raw : Raw R.A)
    (hu : (restrictedProjection F ζ hζ raw) 1 0 = 0) (v : KPHilbert.Place F) :
    (KPGlobalCubicIdelePairing.ideleEval F v
      (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
        (restrictedProjection F ζ hζ raw) hu) : KPHilbert.Completion F v) =
      (raw v).g 0 0 / (raw v).g 1 1 := by
  let A := restrictedProjection F ζ hζ raw
  have hentry (i j : Fin 2) : adeleEval F v (A i j) = (raw v).g i j := by
    have h := restrictedProjection_eval F ζ hζ raw v
    have he := congrArg (fun M : KPLocalCover.LocalGL2 F v => M i j) h
    simpa only [A, matrixEval, Matrix.GeneralLinearGroup.map_apply, KPLocalCover.projection_apply] using he
  change ((Units.map (adeleEval F v).toMonoidHom)
    (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F A hu) : KPHilbert.Completion F v) = _
  unfold KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio
  rw [map_mul,map_inv,Units.val_mul,Units.val_inv_eq_inv_val]
  simp only [Units.coe_map,IsUnit.unit_spec]
  change adeleEval F v (A 0 0) * (adeleEval F v (A 1 1))⁻¹ = _
  exact (congrArg₂ (fun a b : KPHilbert.Completion F v => a*b⁻¹)
    (hentry 0 0) (hentry 1 1)).trans (div_eq_mul_inv _ _).symm

 theorem raw_upper_eval (raw : Raw R.A)
    (hu : (restrictedProjection F ζ hζ raw) 1 0 = 0) (v : KPHilbert.Place F) :
    (raw v).g 1 0 = 0 := by
  have h := restrictedProjection_eval F ζ hζ raw v
  have he := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 1 0) h
  change adeleEval F v ((restrictedProjection F ζ hζ raw) 1 0) = (raw v).g 1 0 at he
  rw [hu,map_zero] at he
  exact he.symm

theorem finite_borel_forwardAbs (q : KPFinitePlace F) (J : IwasawaData (C.canonical q).borel)
    (raw : Raw R.A) (hu : (restrictedProjection F ζ hζ raw) 1 0 = 0) :
    LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q) J
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) =
      ((KPGlobalCenterRationalCharacterModulus.localAbsUnit F (Sum.inr q)
        (KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q)
          (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
            (restrictedProjection F ζ hζ raw) hu)) : NNReal) : ℝ) := by
  have hb : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)) ∈
      (C.canonical q).borel.B := by
    rw [(C.canonical q).borel_eq]
    exact ⟨(raw (Sum.inr q)).g,rfl,raw_upper_eval R raw hu (Sum.inr q)⟩
  let b : (C.canonical q).borel.B := ⟨_,hb⟩
  have hmem : b.val ∈ KPLocalSmoothRepresentation.Borel F ζ hζ q := by
    change b.val ∈ actualBorel F ζ hζ q
    rw [← (C.canonical q).borel_eq]
    exact b.property
  have hc : (C.canonical q).borel.coordinate ((C.canonical q).borel.retract b) =
      KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q)
        (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
          (restrictedProjection F ζ hζ raw) hu) := by
    rw [finite_borel_ratio R P C q b hmem]
    apply Units.ext
    rw [raw_upperRatio_eval]
    exact KPRankOneInduction.borelRatio_eq F q _ (raw (Sum.inr q)).g rfl
      (raw_upper_eval R raw hu (Sum.inr q))
  have hf := LocalCompactChange.forwardAbs_factorization F ζ hζ q (C.canonical q) J b
    (1 : J.compact.toOpenSubgroup)
  simp only [Subgroup.coe_one,mul_one] at hf
  rw [hf,hc,localAbs_norm F q]
  rfl

theorem raw_borel_norm_product (raw : Raw R.A)
    (hb : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) ∈ KPGlobalTorusFunctionData.borel F ζ hζ) :
    let hu := raw_borel_upper R raw hb
    let u := KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
      (restrictedProjection F ζ hζ raw) hu
    Function.HasFiniteMulSupport (fun v => KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
      (KPGlobalCubicIdelePairing.ideleEval F v u)) ∧
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (fullProductIwasawaData R)
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)) =
      ∏ᶠ v, KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
        (KPGlobalCubicIdelePairing.ideleEval F v u) := by
  dsimp only
  let g := scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)
  let hu := raw_borel_upper R raw hb
  let u := KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F (restrictedProjection F ζ hζ raw) hu
  obtain ⟨t,x,ht⟩ := KPGlobalTorusBorelTwistCompatibility.actual_borel_factorization F ζ hζ ⟨g,hb⟩
  have hr : u = KPGlobalTorusFunctionData.p F ζ hζ t := by
    apply KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio_torus_root F ζ hζ t x
    rw [← ht]
    exact (raw_projected R raw).symm
  have hp := KPGlobalCenterRationalCharacterModulus.idele_abs_finite_product F
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by norm_num) hζ) u
  refine ⟨hp.1,?_⟩
  rw [hp.2,hr]
  have hn := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ (fullProductIwasawaData R) t x
    (1 : (fullProductIwasawaData R).K)
  simpa only [Subgroup.coe_one,mul_one,← ht,KPGlobalTorusFunctionData.delta,MonoidHom.comp_apply] using hn

theorem height_raw_borel_finsum (raw : Raw R.A)
    (hb : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) ∈ KPGlobalTorusFunctionData.borel F ζ hζ) :
    let hu := raw_borel_upper R raw hb
    let u := KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F (restrictedProjection F ζ hζ raw) hu
    iwasawaLogHeight R (scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)) =
      ∑ᶠ v, Real.log ((KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
        (KPGlobalCubicIdelePairing.ideleEval F v u) : NNReal) : ℝ) := by
  dsimp only
  unfold iwasawaLogHeight
  rw [(raw_borel_norm_product R raw hb).2]
  have hc := MonoidHom.map_finprod (NNReal.toRealHom.toMonoidHom.comp (Units.coeHom NNReal))
    (raw_borel_norm_product R raw hb).1
  let f v := KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
    (KPGlobalCubicIdelePairing.ideleEval F v
      (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
        (restrictedProjection F ζ hζ raw) (raw_borel_upper R raw hb)))
  change (((∏ᶠ v, f v : NNRealˣ) : NNReal) : ℝ) =
    ∏ᶠ v, (((f v : NNRealˣ) : NNReal) : ℝ) at hc
  change Real.log (((∏ᶠ v, f v : NNRealˣ) : NNReal) : ℝ) = _
  rw [hc]
  apply Real.log_finprod
  intro v
  exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Iwasawa.LocalLogarithmicHeights
section






noncomputable section
open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPAdelicCoverRestrictedProduct
open ThetaExpansion MomentSources
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def rawLocalLog (raw : Raw R.A) : KPHilbert.Place F → ℝ
  | Sum.inl w => 2 * Real.log (KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R.A w (raw (Sum.inl w))))
  | Sum.inr q => Real.log (LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q)
      (finiteIntegralIwasawa R P C q)
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))))

private theorem arch_upper_abs (raw : Raw R.A)
    (hu : (restrictedProjection F ζ hζ raw) 1 0 = 0) (w : InfinitePlace F) :
    ((KPGlobalCenterRationalCharacterModulus.localAbsUnit F (Sum.inl w)
      (KPGlobalCubicIdelePairing.ideleEval F (Sum.inl w)
        (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
          (restrictedProjection F ζ hζ raw) hu)) : NNReal) : ℝ) =
      (KPComplexIntertwinerParameterMajorant.rowRatio (complexMatrix R.A w (raw (Sum.inl w)))) ^ 2 := by
  let E := InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)
  let g := complexMatrix R.A w (raw (Sum.inl w))
  have hn (z : w.Completion) : ‖E z‖ = ‖z‖ :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (R.A.complex_place w)).isometry.norm_map_of_map_zero (map_zero E) z
  have h10 : g 1 0 = 0 := by
    change E ((raw (Sum.inl w)).g 1 0) = 0
    rw [raw_upper_eval R raw hu,map_zero]
  have hd : g 1 1 ≠ 0 := by
    have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
    simpa only [Matrix.det_fin_two,h10,mul_zero,sub_zero] using
      (right_ne_zero_of_mul (show g 0 0 * g 1 1 ≠ 0 by
        simpa only [Matrix.det_fin_two,h10,mul_zero,sub_zero] using hdet))
  change ‖(KPGlobalCubicIdelePairing.ideleEval F (Sum.inl w)
    (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
      (restrictedProjection F ζ hζ raw) hu) : w.Completion)‖ ^ 2 = _
  rw [raw_upperRatio_eval R raw hu,← hn,map_div₀]
  change ‖g 0 0 / g 1 1‖ ^ 2 = (KPComplexIntertwinerParameterMajorant.rowRatio g) ^ 2
  congr 1
  unfold KPComplexIntertwinerParameterMajorant.rowRatio KPCplxPrincipalSeriesCharts.bottomRowNormSq
  change ‖g 0 0 / g 1 1‖ = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ / (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2)
  rw [Matrix.det_fin_two,h10]
  simp only [mul_zero,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,norm_mul,norm_div]
  field_simp

private theorem raw_borel_log_eq (raw : Raw R.A)
    (hb : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) ∈ KPGlobalTorusFunctionData.borel F ζ hζ) (v : KPHilbert.Place F) :
    rawLocalLog R P C raw v = Real.log
      ((KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
        (KPGlobalCubicIdelePairing.ideleEval F v
          (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
            (restrictedProjection F ζ hζ raw) (raw_borel_upper R raw hb))) : NNReal) : ℝ) := by
  cases v with
  | inl w =>
    rw [arch_upper_abs R raw (raw_borel_upper R raw hb) w,Real.log_pow]
    rfl
  | inr q =>
    change Real.log (LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q)
      (finiteIntegralIwasawa R P C q)
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))) = _
    rw [finite_borel_forwardAbs R P C q _ raw (raw_borel_upper R raw hb)]

private theorem raw_borel_log_support (raw : Raw R.A)
    (hb : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) ∈ KPGlobalTorusFunctionData.borel F ζ hζ) :
    Function.HasFiniteSupport (rawLocalLog R P C raw) := by
  apply ((raw_borel_norm_product R raw hb).1).subset
  intro v hv
  contrapose! hv
  simp only [Function.mem_support, not_not]
  rw [raw_borel_log_eq R P C raw hb v]
  have hval : KPGlobalCenterRationalCharacterModulus.localAbsUnit F v
      (KPGlobalCubicIdelePairing.ideleEval F v
        (KPGlobalTorusBorelNormTwistTransport.iwasawaUpperRatio F
          (restrictedProjection F ζ hζ raw) (raw_borel_upper R raw hb))) = 1 := by
        simpa only [Function.mem_mulSupport, not_not] using hv
  simp [hval]

private theorem rawLocalLog_mul_compact (raw k : Raw R.A)
    (hk : k ∈ fullProductCompactPreimage R) :
    rawLocalLog R P C (raw*k) = rawLocalLog R P C raw := by
  funext v
  cases v with
  | inl w =>
    have hmem := archMax_matrix R w (k (Sum.inl w)) (hk (Sum.inl w))
    obtain ⟨u,hu⟩ := hmem
    have hm : complexMatrix R.A w ((raw*k) (Sum.inl w)) =
        complexMatrix R.A w (raw (Sum.inl w)) * complexMatrix R.A w (k (Sum.inl w)) := map_mul _ _ _
    change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding u) =
      Matrix.ProjGenLinGroup.mk (complexMatrix R.A w (k (Sum.inl w))) at hu
    have hmul : Matrix.ProjGenLinGroup.mk (complexMatrix R.A w (raw (Sum.inl w)) *
        KPCplxCharacterHaar.complexSU2Embedding u) =
      Matrix.ProjGenLinGroup.mk (complexMatrix R.A w ((raw*k) (Sum.inl w))) := by
      rw [hm,map_mul,map_mul,hu]
    have hlog := HeightGeometry.complexMatrixLogNorm_eq_of_mk_eq _ _ hmul
    change Real.log ((KPComplexIntertwinerParameterMajorant.rowRatio
      (complexMatrix R.A w (raw (Sum.inl w)) * KPCplxCharacterHaar.complexSU2Embedding u)) ^ 2) =
      Real.log ((KPComplexIntertwinerParameterMajorant.rowRatio
        (complexMatrix R.A w ((raw*k) (Sum.inl w)))) ^ 2) at hlog
    rw [RepresentationTheory.KPComplexStandardIntertwinerGermProve.rowRatio_mul_su2,
      Real.log_pow,Real.log_pow] at hlog
    exact hlog.symm
  | inr q =>
    change Real.log (LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q) (finiteIntegralIwasawa R P C q)
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)*k (Sum.inr q)))) = _
    rw [map_mul,LocalCompactChange.forwardAbs_mul_compact F ζ hζ q (C.canonical q)
      (finiteIntegralIwasawa R P C q) _ ⟨_,finiteMax_mem_integral R P C q _ (hk (Sum.inr q))⟩]
    rfl

theorem rawLocalLog_finite_and_height (raw : Raw R.A) :
    Function.HasFiniteSupport (rawLocalLog R P C raw) ∧
    iwasawaLogHeight R (scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)) =
      ∑ᶠ v, rawLocalLog R P C raw v := by
  let Q := (scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)
  obtain ⟨t,x,k,hg⟩ := (fullProductIwasawaData R).decomposition (Q raw)
  obtain ⟨rk,hrk,hr⟩ := k.property
  change Q rk = k.val at hr
  let b := raw*rk⁻¹
  have he : raw = b*rk := by simp [b]
  have hb : Q b ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
    change Q (raw*rk⁻¹) ∈ _
    rw [map_mul,map_inv,hr,hg,mul_assoc,mul_inv_cancel,mul_one]
    exact (KPGlobalTorusFunctionData.borel F ζ hζ).mul_mem
      (ActualBorelRetraction.torusInBorel F ζ hζ t).property
      (ActualBorelRetraction.rootInBorel F ζ hζ x).property
  have hlogs : rawLocalLog R P C raw = rawLocalLog R P C b := by
    rw [he]
    exact rawLocalLog_mul_compact R P C b rk hrk
  refine ⟨hlogs ▸ raw_borel_log_support R P C b hb, ?_⟩
  have hheight : iwasawaLogHeight R (Q raw) = iwasawaLogHeight R (Q b) := by
    rw [he,map_mul,hr]
    exact height_compact R _ k
  change iwasawaLogHeight R (Q raw) = _
  rw [hheight,hlogs]
  change iwasawaLogHeight R (scalarQuotient F ζ hζ (amalgamation F ζ hζ b)) = _
  rw [height_raw_borel_finsum R b hb]
  exact finsum_congr (fun v => (raw_borel_log_eq R P C b hb v).symm)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SphericalChamberCasimir
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_flat_casimir → native_flat_casimir
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_second_word → native_second_word
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming nativeIndex → nativeIndex
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming spherical_word_chamber → spherical_word_chamber
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
theorem actual_spherical_chamber_casimir
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (s : ℂ) (hs : (1/3 : ℝ) < s.re)
    (g : KPGlobalResidualConstruction.G F ζ hζ) :
    let chamber := fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
      (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
        (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h)
    KPMsGreenFlux.casimir F ζ hζ chamber g =
      KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) s * chamber g := by
  let f := (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
  let a := fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
    KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c)
  let chamber := fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F, f (a c*h)
  change KPMsGreenFlux.casimir F ζ hζ chamber g = _
  have hjet (w : NumberField.InfinitePlace F) (i j : Fin 6) :
      Summable (fun q : KPChamberBruhatTwoCells.RationalQuotient F =>
        KPMsGreenFlux.rightDerivative F ζ hζ w i
          (KPMsGreenFlux.rightDerivative F ζ hζ w j f) (a q*g)) ∧
      KPMsGreenFlux.rightDerivative F ζ hζ w i
        (KPMsGreenFlux.rightDerivative F ζ hζ w j chamber) g =
        ∑' q : KPChamberBruhatTwoCells.RationalQuotient F,
          KPMsGreenFlux.rightDerivative F ζ hζ w i
            (KPMsGreenFlux.rightDerivative F ζ hζ w j f) (a q*g) := by
    have hh := spherical_word_chamber F ζ hζ U v
      [nativeIndex F (w,i),nativeIndex F (w,j)] s hs g
    simpa only [native_second_word] using hh
  have hw (w : NumberField.InfinitePlace F) :
      -((1 : ℂ)/4) *
        (KPMsGreenFlux.rightDerivative F ζ hζ w 0
          (KPMsGreenFlux.rightDerivative F ζ hζ w 0 (chamber)) g -
         KPMsGreenFlux.rightDerivative F ζ hζ w 1
          (KPMsGreenFlux.rightDerivative F ζ hζ w 1 (chamber)) g +
         2 * (KPMsGreenFlux.rightDerivative F ζ hζ w 2
          (KPMsGreenFlux.rightDerivative F ζ hζ w 4 (chamber)) g +
          KPMsGreenFlux.rightDerivative F ζ hζ w 4
          (KPMsGreenFlux.rightDerivative F ζ hζ w 2 (chamber)) g -
          KPMsGreenFlux.rightDerivative F ζ hζ w 3
          (KPMsGreenFlux.rightDerivative F ζ hζ w 5 (chamber)) g -
          KPMsGreenFlux.rightDerivative F ζ hζ w 5
          (KPMsGreenFlux.rightDerivative F ζ hζ w 3 (chamber)) g)) =
      ∑' q : KPChamberBruhatTwoCells.RationalQuotient F,
        -((1 : ℂ)/4) *
          (KPMsGreenFlux.rightDerivative F ζ hζ w 0 (KPMsGreenFlux.rightDerivative F ζ hζ w 0 f) (a q*g) -
           KPMsGreenFlux.rightDerivative F ζ hζ w 1 (KPMsGreenFlux.rightDerivative F ζ hζ w 1 f) (a q*g) +
           2 * (KPMsGreenFlux.rightDerivative F ζ hζ w 2 (KPMsGreenFlux.rightDerivative F ζ hζ w 4 f) (a q*g) +
            KPMsGreenFlux.rightDerivative F ζ hζ w 4 (KPMsGreenFlux.rightDerivative F ζ hζ w 2 f) (a q*g) -
            KPMsGreenFlux.rightDerivative F ζ hζ w 3 (KPMsGreenFlux.rightDerivative F ζ hζ w 5 f) (a q*g) -
            KPMsGreenFlux.rightDerivative F ζ hζ w 5 (KPMsGreenFlux.rightDerivative F ζ hζ w 3 f) (a q*g))) := by
    simp_rw [(hjet w _ _).2]
    rw [tsum_mul_left]
    rw [((hjet w 0 0).1.sub (hjet w 1 1).1).tsum_add
      (((((hjet w 2 4).1.add (hjet w 4 2).1).sub (hjet w 3 5).1).sub (hjet w 5 3).1).mul_left 2)]
    rw [((hjet w 0 0).1).tsum_sub (hjet w 1 1).1,tsum_mul_left,
      (((hjet w 2 4).1.add (hjet w 4 2).1).sub (hjet w 3 5).1).tsum_sub (hjet w 5 3).1,
      ((hjet w 2 4).1.add (hjet w 4 2).1).tsum_sub (hjet w 3 5).1,
      (hjet w 2 4).1.tsum_add (hjet w 4 2).1]
  have hws (w : NumberField.InfinitePlace F) : Summable (fun q =>
      -((1 : ℂ)/4) *
        (KPMsGreenFlux.rightDerivative F ζ hζ w 0 (KPMsGreenFlux.rightDerivative F ζ hζ w 0 f) (a q*g) -
         KPMsGreenFlux.rightDerivative F ζ hζ w 1 (KPMsGreenFlux.rightDerivative F ζ hζ w 1 f) (a q*g) +
         2 * (KPMsGreenFlux.rightDerivative F ζ hζ w 2 (KPMsGreenFlux.rightDerivative F ζ hζ w 4 f) (a q*g) +
          KPMsGreenFlux.rightDerivative F ζ hζ w 4 (KPMsGreenFlux.rightDerivative F ζ hζ w 2 f) (a q*g) -
          KPMsGreenFlux.rightDerivative F ζ hζ w 3 (KPMsGreenFlux.rightDerivative F ζ hζ w 5 f) (a q*g) -
          KPMsGreenFlux.rightDerivative F ζ hζ w 5 (KPMsGreenFlux.rightDerivative F ζ hζ w 3 f) (a q*g)))) :=
    (((hjet w 0 0).1.sub (hjet w 1 1).1).add
      (((((hjet w 2 4).1.add (hjet w 4 2).1).sub (hjet w 3 5).1).sub (hjet w 5 3).1).mul_left 2)).mul_left _
  unfold KPMsGreenFlux.casimir
  simp_rw [hw]
  rw [← Summable.tsum_finsetSum (fun w _ => hws w)]
  change (∑' q, KPMsGreenFlux.casimir F ζ hζ f (a q*g)) = _
  dsimp only [f]
  simp_rw [native_flat_casimir F ζ hζ v.val s]
  rw [tsum_mul_left]
end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Residual.CasimirAndEigenCenters
section








noncomputable section
open scoped Classical NumberField Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_second_word → native_second_word
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming nativeIndex → nativeIndex
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ

theorem casimir_smul (c : ℂ) (f : G → ℂ) (g : G) :
    KPMsGreenFlux.casimir F ζ hζ (c • f) g =
      c * KPMsGreenFlux.casimir F ζ hζ f g := by
  unfold KPMsGreenFlux.casimir
  simp_rw [← native_second_word, word_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem casimir_analytic {O : Set ℂ} {A : ℂ → G → ℂ}
    (hA : ∀ w g, AnalyticOnNhd ℂ (fun s => actualRightWord F ζ hζ w (A s) g) O)
    (g : G) : AnalyticOnNhd ℂ (fun s => KPMsGreenFlux.casimir F ζ hζ (A s) g) O := by
  unfold KPMsGreenFlux.casimir
  simp_rw [← native_second_word]
  apply Finset.analyticOnNhd_fun_sum
  intro w hw
  exact analyticOnNhd_const.mul (((hA _ g).sub (hA _ g)).add
    (analyticOnNhd_const.mul ((((hA _ g).add (hA _ g)).sub (hA _ g)).sub (hA _ g))))

theorem casimir_meromorphic {O : Set ℂ} {A : ℂ → G → ℂ}
    (hA : ∀ w g, MeromorphicOn (fun s => actualRightWord F ζ hζ w (A s) g) O)
    (g : G) : MeromorphicOn (fun s => KPMsGreenFlux.casimir F ζ hζ (A s) g) O := by
  unfold KPMsGreenFlux.casimir
  simp_rw [← native_second_word]
  apply MeromorphicOn.fun_sum
  intro w hw
  exact analyticOnNhd_const.meromorphicOn.mul (((hA _ g).sub (hA _ g)).add
    (analyticOnNhd_const.meromorphicOn.mul ((((hA _ g).add (hA _ g)).sub (hA _ g)).sub (hA _ g))))

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U

theorem actual_word_analytic {O : Set ℂ} (hO : IsOpen O) (A : ℂ → G → ℂ)
    (hA : ∀ D : GroupChart F ζ hζ level R P H,
      KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
        (fun s x => A s (D.groupLift x)) O) (w) (g) :
    AnalyticOnNhd ℂ (fun s => actualRightWord F ζ hζ w (A s) g) O := by
  apply scalar_analytic_of_right_holomorphic F ζ hζ C R P H U _ O hO
  intro D
  exact actualRightWord_compact_holomorphy D _ _ (hA D) w

theorem actual_word_meromorphic (A : ℂ → G → ℂ)
    (hlocal : ∀ c ∈ KPContinuation.spectralDomain,
      ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
      ∃ N : ℂ → G → ℂ,
        (∀ D : GroupChart F ζ hζ level R P H,
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => N s (D.groupLift x)) (Metric.ball c r)) ∧
        (∀ s ∈ Metric.ball c r, s ≠ c → N s = (s-c) • A s))
    (w) (g) : MeromorphicOn (fun s => actualRightWord F ζ hζ w (A s) g)
      KPContinuation.spectralDomain := by
  intro c hc
  obtain ⟨r, hr, hb, N, hN, he⟩ := hlocal c hc
  have han := actual_word_analytic F ζ hζ C R P H U Metric.isOpen_ball N hN w g
  have hn := (han c (Metric.mem_ball_self hr)).meromorphicAt
  have hq : MeromorphicAt (fun s => actualRightWord F ζ hζ w (N s) g / (s-c)) c := hn.div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
  apply hq.congr
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
    self_mem_nhdsWithin] with s hs hne
  have hsne : s ≠ c := by simpa using hne
  rw [he s hs hsne, word_smul]
  change (s-c) * actualRightWord F ζ hζ w (A s) g / (s-c) = _
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hsne)

theorem spherical_numerator_casimir
    (U₀ : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U₀)
    (A : ℂ → G → ℂ)
    (hA : ∀ w g, MeromorphicOn (fun s => actualRightWord F ζ hζ w (A s) g)
      KPContinuation.spectralDomain)
    (hch : ∀ s, (1/3 : ℝ) < s.re → A s = fun h =>
      ∑' q : KPChamberBruhatTwoCells.RationalQuotient F,
        (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
          (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out q) * h))
    (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain)
    (r : ℝ) (hr : 0 < r)
    (N : ℂ → G → ℂ)
    (hN : ∀ w g, AnalyticOnNhd ℂ (fun s => actualRightWord F ζ hζ w (N s) g)
      (Metric.ball c r))
    (he : ∀ s ∈ Metric.ball c r, s ≠ c → N s = (s-c) • A s)
    (g : G) : KPMsGreenFlux.casimir F ζ hζ (N c) g =
      KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) c * N c g := by
  let lam := KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ)
  have hlam : AnalyticOnNhd ℂ lam Set.univ := by
    intro s hs
    change AnalyticAt ℂ (fun z : ℂ => (KPCuspLogShape.dimension F : ℂ) * (1 - (1/3 + 2*z)^2)) s
    fun_prop
  have hbase : MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain := hA [] g
  have heq := KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    (casimir_meromorphic F ζ hζ hA g)
    ((hlam.mono (Set.subset_univ _)).meromorphicOn.mul hbase)
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re)
    KPContinuation.convergenceHalfPlane_subset_spectralDomain
    (show {s : ℂ | (1/3 : ℝ) < s.re}.Nonempty from ⟨1, by norm_num⟩)
    (show Set.EqOn (fun s => KPMsGreenFlux.casimir F ζ hζ (A s) g)
      (fun s => lam s * A s g) {s : ℂ | (1/3 : ℝ) < s.re} from by
        intro s hs
        change KPMsGreenFlux.casimir F ζ hζ (A s) g = lam s * A s g
        rw [hch s hs]
        exact actual_spherical_chamber_casimir F ζ hζ U₀ v s hs g) hc
  have hn : AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r) := hN [] g
  have hl := ((casimir_analytic F ζ hζ hN g).continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).tendsto
  have hrhs := (((hlam.mono (Set.subset_univ _)).mul hn).continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).tendsto
  have hev : (fun s => KPMsGreenFlux.casimir F ζ hζ (N s) g)
      =ᶠ[𝓝[≠] c] (fun s => lam s * N s g) := by
    filter_upwards [heq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))]
      with s hs hne hb
    have hsne : s ≠ c := by simpa using hne
    rw [he s hb hsne, casimir_smul F ζ hζ, hs]
    change (s-c) * (lam s * A s g) = lam s * ((s-c) * A s g)
    ring
  exact tendsto_nhds_unique ((hl.mono_left nhdsWithin_le_nhds).congr' hev)
    (hrhs.mono_left nhdsWithin_le_nhds)

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.EigenOrthogonalCenters
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_second_word → native_second_word
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming nativeIndex → nativeIndex
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U

theorem spherical_scalar_native_orthogonal_centers
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U) (hv : v ≠ 0) :
    ∃ Z : ℂ → Smooth,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g : G,
        groupScalar F ζ hζ C R P H U (Z s) g =
          ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * g)) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → Smooth,
            SmoothTaylorData F ζ hζ C R P H U (Metric.ball c r) N ∧
            (∀ s ∈ Metric.ball c r, s ≠ c →
              groupScalar F ζ hζ C R P H U (N s) =
                (s - c) • groupScalar F ζ hζ C R P H U (Z s)) ∧
            (∃ z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U,
              KPContActualSmoothLineGluing.Represents F ζ hζ level R P H (N c).val z ∧
              (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • z) ∈
                (ResidualHilbertCenters.sourceLaplacian F ζ hζ C R P H U).graph ∧
              ResidualHilbertCenters.CuspEigentestOrthogonal F ζ hζ C R P H U c z) ∧
            (∀ g : G, KPMsGreenFlux.casimir F ζ hζ
              (groupScalar F ζ hζ C R P H U (N c)) g =
              KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) c *
                groupScalar F ζ hζ C R P H U (N c) g) ∧
            (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
              F ζ hζ C R P H U (N c) → N c = 0) := by
  obtain ⟨Z, hch, hl⟩ := ResidualHilbertCenters.spherical_scalar_hilbert_orthogonal_centers
    F ζ hζ C R P H U v hv
  let A : ℂ → G → ℂ := fun s => groupScalar F ζ hζ C R P H U (Z s)
  have hm (w) (g) : MeromorphicOn (fun s => actualRightWord F ζ hζ w (A s) g)
      KPContinuation.spectralDomain := by
    apply actual_word_meromorphic F ζ hζ C R P H U A _ w g
    intro c hc
    obtain ⟨r, hr, hb, N, hN, he, hz, hcus⟩ := hl c hc
    exact ⟨r, hr, hb, fun s => groupScalar F ζ hζ C R P H U (N s),
      hN.right_holomorphic, he⟩
  refine ⟨Z, hch, ?_⟩
  intro c hc
  obtain ⟨r, hr, hb, N, hN, he, hz, hcus⟩ := hl c hc
  refine ⟨r, hr, hb, N, hN, he, hz, ?_, hcus⟩
  intro g
  apply spherical_numerator_casimir F ζ hζ U v A hm _ c hc r hr
    (fun s => groupScalar F ζ hζ C R P H U (N s)) _ he g
  · intro s hs
    exact funext (hch s hs)
  · intro w g
    exact actual_word_analytic F ζ hζ C R P H U Metric.isOpen_ball _
      hN.right_holomorphic w g

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.ScalarWordOrthogonalCenters
section






noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
theorem spherical_word_scalar_hilbert_orthogonal_producer
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    ∃ A N : ℂ → G → ℂ,
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        A s g = actualRightWord F ζ hζ w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      (∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • A s) ∧
        (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball (0 : ℂ) r)) ∧
        (∀ D : GroupChart F ζ hζ level R P H,
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => N s (D.groupLift x)) (Metric.ball (0 : ℂ) r)) ∧
        ∃ Z : Smooth, ∃ z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U,
          KPContActualSmoothLineGluing.Represents F ζ hζ level R P H Z.val z ∧
          (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • z) ∈
            (sourceLaplacian F ζ hζ C R P H U).graph ∧
          CuspEigentestOrthogonal F ζ hζ C R P H U 0 z ∧
          (∀ g : G, KPMsGreenFlux.casimir F ζ hζ
            (groupScalar F ζ hζ C R P H U Z) g =
            KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
              groupScalar F ζ hζ C R P H U Z g) ∧
          N 0 = actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U Z) ∧
          (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
            F ζ hζ C R P H U Z → Z = 0) := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, 1 / 6, by norm_num,
      KPContinuation.exceptionalBall_subset_spectralDomain, ?_, ?_, ?_, 0, 0, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
        funext h
        simp
      rw [hz]
      simp only [tsum_zero]
      have hwz : actualRightWord F ζ hζ w (fun _ => 0) = fun _ => 0 := by
        induction w with
        | nil => rfl
        | cons b w ih =>
          simp only [actualRightWord, ih]
          funext h
          exact deriv_const _ _
      exact (congrFun hwz g).symm
    · intro g s hs
      exact (analyticAt_const (v := (0 : ℂ))).meromorphicAt
    · intro s hs hne
      ext g
      simp
    · intro g s hs
      exact analyticAt_const
    · intro D
      refine ⟨fun s hs => contDiffOn_const, ?_⟩
      intro K hK hKT terms
      exact ⟨fun _ => 0, differentiableOn_const _, fun s hs x => by
        have hz (a : List (Fin (groupDimension F))) :
            KPContRightJets.rightWord D.fields a (fun _ => (0 : ℂ)) = fun _ => 0 := by
          induction a with
          | nil => rfl
          | cons b a ih => simp [KPContRightJets.rightWord, ih]
        simp [KPContRightJets.rightCombination, hz]⟩
    · have hs : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ level R P H
          (0 : Smooth).val).val = 0 := by
        rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
        exact congrArg Subtype.val (LinearEquiv.map_zero
          (KPContSectorScalarLineAlgebra.S F ζ hζ level R P H).symm)
      refine ⟨hs ▸ (MemLp.zero : MemLp
        (0 : KPContActualAllCuspSource.Covered F ζ hζ C R P H U → ℂ)
        2 (KPContActualAllCuspSource.measure F ζ hζ C R P H U)), ?_⟩
      simp only [hs, MemLp.toLp_zero]
      rfl
    · simpa using (sourceLaplacian F ζ hζ C R P H U).graph.zero_mem
    · intro test t hrep hmean heig
      exact inner_zero_right t
    · intro g
      have hz : groupScalar F ζ hζ C R P H U (0 : Smooth) = 0 := by
        have he := groupScalar_smul F ζ hζ C R P H U (0 : ℂ) (0 : Smooth)
        simpa using he
      rw [hz]
      have he := ResidualSphericalGeometry.casimir_smul F ζ hζ (0 : ℂ) (0 : G → ℂ) g
      simpa using he
    · have hz : groupScalar F ζ hζ C R P H U (0 : Smooth) = 0 := by
        have he := groupScalar_smul F ζ hζ C R P H U (0 : ℂ) (0 : Smooth)
        simpa using he
      rw [hz]
      change (fun _ => (0 : ℂ)) = actualRightWord F ζ hζ w (fun _ => 0)
      rw [word_zero]
  · obtain ⟨Z, hch, hlocal⟩ := ResidualSphericalGeometry.spherical_scalar_native_orthogonal_centers F ζ hζ C R P H U v hv
    let A : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
      (groupScalar F ζ hζ C R P H U (Z s))
    have hwordlocal (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain) :
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → G → ℂ,
            (∀ D : GroupChart F ζ hζ level R P H,
              KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
                (fun s x => N s (D.groupLift x)) (Metric.ball c r)) ∧
            (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
            (∀ s ∈ Metric.ball c r, s ≠ c → N s = (s - c) • A s) ∧
            ∃ Z : Smooth, ∃ z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U,
              KPContActualSmoothLineGluing.Represents F ζ hζ level R P H Z.val z ∧
              (z, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) c • z) ∈
                (sourceLaplacian F ζ hζ C R P H U).graph ∧
              CuspEigentestOrthogonal F ζ hζ C R P H U c z ∧
              (∀ g : G, KPMsGreenFlux.casimir F ζ hζ
                (groupScalar F ζ hζ C R P H U Z) g =
                KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) c *
                  groupScalar F ζ hζ C R P H U Z g) ∧
              N c = actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U Z) ∧
              (KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
                F ζ hζ C R P H U Z → Z = 0) := by
      obtain ⟨r, hr, hb, N, hN, he, ⟨z, hz, heig, horth⟩, hnative, hcus⟩ := hlocal c hc
      let M : ℂ → G → ℂ := fun s => actualRightWord F ζ hζ w
        (groupScalar F ζ hζ C R P H U (N s))
      have hM (D : GroupChart F ζ hζ level R P H) :
          KPClearedResolvent.RightSmoothHolomorphicOn D.T D.fields
            (fun s x => M s (D.groupLift x)) (Metric.ball c r) :=
        actualRightWord_compact_holomorphy D _ _ (hN.right_holomorphic D) w
      refine ⟨r, hr, hb, M, hM,
        scalar_analytic_of_right_holomorphic F ζ hζ C R P H U M _ Metric.isOpen_ball hM, ?_, N c, z, hz, heig, horth, hnative, rfl, hcus⟩
      intro s hs hne
      dsimp [M, A]
      rw [he s hs hne, word_smul]
    have hm (g : G) : MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain := by
      intro c hc
      obtain ⟨r, hr, hb, N, hNj, hNa, he, _⟩ := hwordlocal c hc
      have hcenter : c ∈ Metric.ball c r := Metric.mem_ball_self hr
      have hn := ((hNa g) c hcenter).meromorphicAt
      have hq : MeromorphicAt (fun s => N s g / (s - c)) c :=
        hn.div ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hcenter),
        self_mem_nhdsWithin] with s hs hne
      have hsne : s ≠ c := by simpa using hne
      have heq := congrFun (he s hs hsne) g
      change N s g = (s - c) * A s g at heq
      rw [heq]
      exact mul_div_cancel_left₀ (A s g) (sub_ne_zero.mpr hsne)
    have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
      norm_num [KPContinuation.spectralDomain]
    obtain ⟨r, hr, hb, N, hNj, hNa, he, hcent⟩ := hwordlocal 0 hzero
    refine ⟨A, N, ?_, hm, r, hr, hb, ?_, hNa, hNj, hcent⟩
    · intro s hs g
      have hz : groupScalar F ζ hζ C R P H U (Z s) =
          fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (KPLiteralRaw.rationalLift F ζ hζ (Quotient.out c) * h) :=
        funext (hch s hs)
      exact congrFun (congrArg (actualRightWord F ζ hζ w) hz) g
    · simpa only [sub_zero] using he

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.GlobalHilbertOrthogonalCenters
section







noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming compact_word_holomorphy → compact_word_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming singleton_combination → singleton_combination
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy renaming continuous_of_pieces → continuous_of_pieces
open scoped BigOperators
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming finite_compact_numerator → finite_compact_numerator

theorem finite_literal_global_hilbert_orthogonal_centers
    (K : Subgroup G) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (m : Fin n → ℕ) (w : ∀ i, Fin (m i) → List (Fin (groupDimension F)))
      (B : ∀ i, Fin (m i) → ℂ → ℂ)
      (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H (U i))
      (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ C R P H (U i)),
      (∀ i j, KPContActualSmoothLineGluing.Represents F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H (U i)) R P H (Z i j).val (z i j)) ∧
      (∀ i j, (z i j, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • z i j) ∈
        (sourceLaplacian F ζ hζ C R P H (U i)).graph) ∧
      (∀ i j, CuspEigentestOrthogonal F ζ hζ C R P H (U i) 0 (z i j)) ∧
      (∀ i j g, KPMsGreenFlux.casimir F ζ hζ
        (groupScalar F ζ hζ C R P H (U i) (Z i j)) g =
        KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
          groupScalar F ζ hζ C R P H (U i) (Z i j) g) ∧
      (∀ i j, KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
        F ζ hζ C R P H (U i) (Z i j) → Z i j = 0) ∧
      ∃ (Q : ℂ → ℂ) (S T : ℂ → G → ℂ) (r : ℝ),
        AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
        (∀ g, MeromorphicOn (fun s => S s g) KPContinuation.spectralDomain) ∧
        (∀ s, (1 : ℝ)/3 < s.re → ∀ g, S s g = Q s * eisenstein F ζ hζ K f s g) ∧
        0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        (∀ g, AnalyticOnNhd ℂ (fun s => T s g) (Metric.ball (0 : ℂ) r)) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → T s = s • S s) ∧
        ∀ g, T 0 g = ∑ i, ∑ j, B i j 0 * actualRightWord F ζ hζ (w i j)
          (groupScalar F ζ hζ C R P H (U i) (Z i j)) g := by
  obtain ⟨n, U, m, v, w, Q, B, hQ, hQ0, ⟨r₀, hr₀, hb₀, _⟩, hB, _, hch⟩ :=
    literal_finite_word_chamber F ζ hζ K hK f
  have hp (i : Fin n) (j : Fin (m i)) :=
    spherical_word_scalar_hilbert_orthogonal_producer F ζ hζ C R P H (U i) (v i j) (w i j)
  choose A N hAc hAm r hr hb hclear hNa hNj Z z hz heig horth hnative hcenter hcus using hp
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ),
      s ∈ Metric.ball (0 : ℂ) r₀ ∧ ∀ i j, s ∈ Metric.ball (0 : ℂ) (r i j) := by
    apply Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr i j))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, Q,
    (fun s g => ∑ i, ∑ j, B i j s * A i j s g),
    (fun s g => ∑ i, ∑ j, B i j s * N i j s g), ρ, hQ, hQ0, ?_, ?_, hρ,
    fun s hs => hb₀ (hρsub hs).1, ?_, ?_, ?_⟩
  · intro g s hs
    apply MeromorphicAt.fun_sum
    intro i _
    apply MeromorphicAt.fun_sum
    intro j _
    exact ((hB i j) s hs).meromorphicAt.mul (hAm i j g s hs)
  · intro s hs g
    simp_rw [hAc _ _ s hs]
    exact (hch s hs g).symm
  · intro g s hs
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact ((hB i j) s (hb₀ (hρsub hs).1)).mul
      (hNa i j g s ((hρsub hs).2 i j))
  · intro s hs hn
    funext g
    simp_rw [hclear _ _ s ((hρsub hs).2 _ _) hn, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro g
    simp_rw [hcenter]

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FiniteHilbertOrthogonalCenters
section








noncomputable section
open scoped Classical NumberField Topology ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualSphericalFlatStage renaming stageConclusions → stageConclusions
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming lift_eq → lift_eq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "G" => KPContSectorCoveredQuotientVocabulary.ActualCover F ζ hζ

open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming compact_word_holomorphy → compact_word_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming singleton_combination → singleton_combination
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy renaming continuous_of_pieces → continuous_of_pieces
open scoped BigOperators
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming finite_compact_numerator → finite_compact_numerator

theorem finite_owned_residue_hilbert_orthogonal_centers
    (K : Subgroup G) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (A : TensorActionSource.LiteralResidueFamily hK) :
    ∃ (n : ℕ) (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (m : Fin n → ℕ) (w : ∀ i, Fin (m i) → List (Fin (groupDimension F)))
      (B : ∀ i, Fin (m i) → ℂ → ℂ)
      (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H (U i))
      (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ C R P H (U i)),
      (∀ i j, KPContActualSmoothLineGluing.Represents F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H (U i)) R P H (Z i j).val (z i j)) ∧
      (∀ i j, (z i j, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • z i j) ∈
        (sourceLaplacian F ζ hζ C R P H (U i)).graph) ∧
      (∀ i j, CuspEigentestOrthogonal F ζ hζ C R P H (U i) 0 (z i j)) ∧
      (∀ i j g, KPMsGreenFlux.casimir F ζ hζ
        (groupScalar F ζ hζ C R P H (U i) (Z i j)) g =
        KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
          groupScalar F ζ hζ C R P H (U i) (Z i j) g) ∧
      (∀ i j, KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
        F ζ hζ C R P H (U i) (Z i j) → Z i j = 0) ∧
      ∀ g, A.cleared f 0 g = ∑ i, ∑ j, B i j 0 * actualRightWord F ζ hζ (w i j)
        (groupScalar F ζ hζ C R P H (U i) (Z i j)) g := by
  obtain ⟨n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, q, J, T, r, hq, hq0, hJ, hch,
    hr, hb, hT, hclear, hcenter⟩ := finite_literal_global_hilbert_orthogonal_centers F ζ hζ C R P H K hK f
  refine ⟨n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, ?_⟩
  intro g
  obtain ⟨O, u, hO, hc, hOc, hu, hub, hE, hAc, han⟩ := A.germ.2 f
  have he : (fun s => J s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => q s * A.E f s g) := by
    apply CompactPeriodAnalyticity.UpperPeriodContinuation.chamber_identity_germ (hJ g)
      (hq.meromorphicOn.mul ((A.normal f g).meromorphicOn))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ?_ 0 ?_
    · intro s hs
      change J s g = q s * A.E f s g
      rw [hch s hs, A.germ.1 f s hs]
    · norm_num [KPContinuation.spectralDomain]
  have hnum : (fun s => T s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => q s * A.cleared f s g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hu), self_mem_nhdsWithin]
      with s hes hsr hsu hne
    rw [hclear s hsr hne]
    change s * J s g = q s * A.cleared f s g
    rw [hes, congrFun (hAc s hsu hne) g]
    change s * (q s * A.E f s g) = q s * (s * A.E f s g)
    ring
  have hqA : ContinuousAt (fun s => q s * A.cleared f s g) 0 :=
    (hq 0 (by norm_num [KPContinuation.spectralDomain])).continuousAt.mul
      ((han g) 0 (Metric.mem_ball_self hu)).continuousAt
  have he0 := (((hT g) 0 (Metric.mem_ball_self hr)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hqA).mp hnum |>.eq_of_nhds
  have hpin : T 0 g = A.cleared f 0 g := by simpa only [hq0, one_mul] using he0
  exact hpin.symm.trans (hcenter g)

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.CompactCenterEquality
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualOwnedCompactPin
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem center_eq
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (A : TensorActionSource.LiteralResidueFamily hK)
    (f : Flat F ζ hζ K) (D : Set (G F ζ hζ)) (hD : IsCompact D) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∀ (Q : ℂ → ℂ) (S T : ℂ → C(D, ℂ))
      (hQ : AnalyticOnNhd ℂ Q KPContinuation.spectralDomain) (hQ0 : Q 0 = 1)
      (hS : MeromorphicOn S KPContinuation.spectralDomain)
      (hSc : ∀ s, (1 : ℝ) / 3 < s.re → ∀ g, S s g = Q s * eisenstein F ζ hζ K f s g)
      (r : ℝ) (hr : 0 < r)
      (hT : AnalyticOnNhd ℂ T (Metric.ball (0 : ℂ) r))
      (hclear : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → T s = s • S s),
      ∀ g : D, T 0 g = A.cleared f 0 g := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  intro Q S T hQ hQ0 hS hSc r hr hT hclear g
  obtain ⟨O,u,hO,hc,hOc,hu,hub,hE,hAc,han⟩ := A.germ.2 f
  let ev : C(D, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ g
  have he : (fun s => S s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => Q s * A.E f s g) := by
    apply CompactPeriodAnalyticity.UpperPeriodContinuation.chamber_identity_germ
      (CompactPeriodAnalyticity.UpperPeriodContinuation.meromorphicOn_observation ev S _ hS)
      (hQ.meromorphicOn.mul ((A.normal f g).meromorphicOn))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ?_ 0 ?_
    · intro s hs
      change S s g = Q s * A.E f s g
      rw [hSc s hs, A.germ.1 f s hs]
    · norm_num [KPContinuation.spectralDomain]
  have hnum : (fun s => T s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => Q s * A.cleared f s g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hu), self_mem_nhdsWithin]
      with s hes hsr hsu hne
    rw [hclear s hsr hne]
    change s * S s g = Q s * A.cleared f s g
    rw [hes, congrFun (hAc s hsu hne) g]
    change s * (Q s * A.E f s g) = Q s * (s * A.E f s g)
    ring
  have hQc : ContinuousAt (fun s => Q s * A.cleared f s g) 0 :=
    (hQ 0 (by norm_num [KPContinuation.spectralDomain])).continuousAt.mul
      ((han g) 0 (Metric.mem_ball_self hu)).continuousAt
  have ht : ContinuousAt (fun s => T s g) 0 :=
    ((ev.analyticAt _).comp (hT 0 (Metric.mem_ball_self hr))).continuousAt
  have he0 := (ht.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hQc).mp hnum |>.eq_of_nhds
  simpa only [hQ0, one_mul] using he0

end DedekindZetaZeroFree.FourierContinuation.ResidualOwnedCompactPin

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ScalarSections.FinitePlaceActions
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
open TensorActionSource ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def localFiniteAction (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    Plus R.A P C (Sum.inr q) →ₗ[ℂ] Plus R.A P C (Sum.inr q) :=
  KPLocalPrincipalSeries.IPlus (C.canonical q).borel (C.polarization q)
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) a)

 theorem localFiniteAction_value (q : KPFinitePlace F)
    (a g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (f : Plus R.A P C (Sum.inr q)) :
    localValue R.A P C (Sum.inr q) g (localFiniteAction R P C q a f) =
      localValue R.A P C (Sum.inr q) (g * a) f := by
  change f.val (_ * _) = f.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g*a))
  rw [map_mul]

 theorem transition_update_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (s t : RestrictedTensorSimple.Level (bad R.A P C)) (hst : s ≤ t)
    (hq : Sum.inr q ∈ s.val) (x : ∀ j : s.val, Plus R.A P C j.val) :
    RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩)))) =
    PiTensorProduct.tprod ℂ (Function.update
      (fun j : t.val => if h : j.val ∈ s.val then x ⟨j.val, h⟩ else plusReference R.A P C j.val)
      ⟨Sum.inr q, hst hq⟩ (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩))) := by
  rw [RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure]
  congr 1
  funext j
  by_cases hj : j.val = Sum.inr q
  · have hjs : j.val ∈ s.val := hj ▸ hq
    have hji : j = ⟨Sum.inr q, hst hq⟩ := Subtype.ext hj
    subst j
    simp [hq]
  · have hji : j ≠ ⟨Sum.inr q, hst hq⟩ := fun h => hj (congrArg Subtype.val h)
    rw [Function.update_of_ne hji]
    split_ifs with hjs
    · rw [Function.update_of_ne (show (⟨j.val, hjs⟩ : s.val) ≠ ⟨Sum.inr q, hq⟩ from
        fun h => hj (congrArg Subtype.val h))]
    · rfl

 theorem rawStageValue_update_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hq : Sum.inr q ∈ s.val)
    (x : ∀ j : s.val, Plus R.A P C j.val) (g : Raw R.A) :
    rawStageValue R.A P C s g (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
      (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩)))) =
    rawStageValue R.A P C s (g * localToRestricted F ζ hζ (Sum.inr q) a)
      (PiTensorProduct.tprod ℂ x) := by
  have he : (fun j : s.val => localValue R.A P C j.val (g j.val)
      ((Function.update x ⟨Sum.inr q, hq⟩
        (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩))) j)) =
      (fun j : s.val => localValue R.A P C j.val
        ((g * localToRestricted F ζ hζ (Sum.inr q) a) j.val) (x j)) := by
    funext j
    by_cases hj : j.val = Sum.inr q
    · have hji : j = ⟨Sum.inr q, hq⟩ := Subtype.ext hj
      subst j
      rw [Function.update_self]
      simpa only [RestrictedProduct.mul_apply, localToRestricted,
        RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
        Pi.mulSingle_eq_same] using localFiniteAction_value R P C q a (g (Sum.inr q)) (x ⟨Sum.inr q,hq⟩)
    · rw [Function.update_of_ne (fun h => hj (congrArg Subtype.val h))]
      simp only [RestrictedProduct.mul_apply, localToRestricted,
        RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
        Pi.mulSingle_eq_of_ne hj, mul_one]
  simp only [rawStageValue, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  exact congrArg (fun z => rationalEvaluation R.A (comparison R.A P C
    (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ z)))) he

set_option maxHeartbeats 8000000 in
 theorem rawCoreInsertion_update_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hq : Sum.inr q ∈ s.val)
    (x : ∀ j : s.val, Plus R.A P C j.val) (g : Raw R.A) :
    rawCoreInsertion R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩))))) g =
    rawCoreInsertion R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ x)) (g * localToRestricted F ζ hζ (Sum.inr q) a) := by
  obtain ⟨u, hu⟩ := exists_reference_stage R.A P C g
  obtain ⟨v, hv⟩ := exists_reference_stage R.A P C (g * localToRestricted F ζ hζ (Sum.inr q) a)
  let t : RestrictedTensorSimple.Level (bad R.A P C) := ⟨s.val ∪ u.val ∪ v.val,
    (s.property.trans Finset.subset_union_left).trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left.trans Finset.subset_union_left
  have ht : ∀ j, j ∉ t.val → localValue R.A P C j (g j) (plusReference R.A P C j) = reference R.A P C j :=
    fun j hj => hu j (fun h => hj (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have ht' : ∀ j, j ∉ t.val → localValue R.A P C j
      ((g * localToRestricted F ζ hζ (Sum.inr q) a) j)
      (plusReference R.A P C j) = reference R.A P C j :=
    fun j hj => hv j (fun h => hj (Finset.mem_union_right _ h))
  have hstep (y : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s y =
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) t
        (RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst y) :=
    Module.DirectLimit.of_f.symm
  let xp := PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
    (localFiniteAction R P C q a (x ⟨Sum.inr q,hq⟩)))
  let x0 := PiTensorProduct.tprod ℂ x
  let trans := RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C)
    (bad R.A P C) s t hst
  have hleft := congrArg (fun z => rawCoreInsertion R.A P C z g) (hstep xp)
  have hright := congrArg (fun z => rawCoreInsertion R.A P C z
    (g * localToRestricted F ζ hζ (Sum.inr q) a)) (hstep x0)
  have hl := rawCoreInsertion_stage R.A P C t (trans xp) g ht
  have hr := rawCoreInsertion_stage R.A P C t (trans x0)
    (g * localToRestricted F ζ hζ (Sum.inr q) a) ht'
  apply hleft.trans
  apply hl.trans
  apply Eq.trans (b := rawStageValue R.A P C t
    (g * localToRestricted F ζ hζ (Sum.inr q) a) (trans x0))
  · let y : ∀ j : t.val, Plus R.A P C j.val :=
      fun j => if h : j.val ∈ s.val then x ⟨j.val,h⟩ else plusReference R.A P C j.val
    have hy : y ⟨Sum.inr q,hst hq⟩ = x ⟨Sum.inr q,hq⟩ := dif_pos hq
    have hp : trans xp = PiTensorProduct.tprod ℂ (Function.update y ⟨Sum.inr q,hst hq⟩
      (localFiniteAction R P C q a (y ⟨Sum.inr q,hst hq⟩))) := by
      rw [hy]
      exact transition_update_finite R P C q a s t hst hq x
    have h0 : trans x0 = PiTensorProduct.tprod ℂ y := by
      change (RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) s t hst) (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ y
      rw [RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure]
      congr 1
      funext j
      dsimp only [y]
      split_ifs <;> rfl
    rw [hp, h0]
    exact rawStageValue_update_finite R P C q a t (hst hq) y g
  · exact hr.symm.trans hright.symm

 theorem quotientCoreEvaluator_update_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hq : Sum.inr q ∈ s.val)
    (x : ∀ j : s.val, Plus R.A P C j.val) (g : KPLiteralRaw.G F ζ hζ) :
    quotientCoreEvaluator R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩))))) g =
    quotientCoreEvaluator R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ x))
      (g * scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) a)) := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreValue R.A P C
        (RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s
          (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
            (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩)))))
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
        quotientCoreValue R.A P C
          (RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s
            (PiTensorProduct.tprod ℂ x))
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
            scalarQuotient F ζ hζ (amalgamation F ζ hζ (localToRestricted F ζ hζ (Sum.inr q) a)))
      rw [← map_mul, ← map_mul, quotientCoreValue_raw, quotientCoreValue_raw]
      exact rawCoreInsertion_update_finite R P C q a s hq x g

def coreZeroProfile :
    RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) →ₗ[ℂ]
      literalZeroProfiles (fullProductCompact R) :=
  (literalZeroProfileEquiv (full_product_compact_iwasawa R)).toLinearMap.comp (coreFlatInsertion R P C)

@[simp] theorem coreZeroProfile_val (x) :
    (coreZeroProfile R P C x).val = quotientCoreEvaluator R.A P C x :=
  coreFlatInsertion_zero R P C x

def coreResidue :
    RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) →ₗ[ℂ]
      KPLiteralRaw.Functions F ζ hζ :=
  (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).residue.comp (coreZeroProfile R P C)

 theorem coreZeroProfile_update_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hq : Sum.inr q ∈ s.val)
    (x : ∀ j : s.val, Plus R.A P C j.val) :
    coreZeroProfile R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩))))) =
    literalZeroProfileFinite (full_product_compact_iwasawa R) q a
      (coreZeroProfile R P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x))) := by
  apply Subtype.ext
  funext g
  change (coreZeroProfile R P C _).val g =
    (coreZeroProfile R P C _).val (g * scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) a))
  simp only [coreZeroProfile_val]
  exact quotientCoreEvaluator_update_finite R P C q a s hq x g

 theorem coreResidue_update_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hq : Sum.inr q ∈ s.val)
    (x : ∀ j : s.val, Plus R.A P C j.val) (g : KPLiteralRaw.G F ζ hζ) :
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (localFiniteAction R P C q a (x ⟨Sum.inr q, hq⟩))))) g =
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ x))
      (g * scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) a)) := by
  unfold coreResidue
  simp only [LinearMap.comp_apply]
  rw [coreZeroProfile_update_finite]
  exact (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).residue_finite q a _ g

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ResidualRepresentations.HilbertOrthogonality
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
open scoped BigOperators

theorem core_residue_hilbert_orthogonal_centers (x : V) :
    ∃ (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
      (HR : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
      (HP : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
      (HH : KPMsFixedHaarDisintegration.AllLevels F ζ hζ HR HP),
    ∃ (n : ℕ) (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (m : Fin n → ℕ) (w : ∀ i, Fin (m i) → List (Fin (groupDimension F)))
      (B : ∀ i, Fin (m i) → ℂ → ℂ)
      (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M HR HP HH (U i))
      (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ M HR HP HH (U i)),
      (∀ i j, KPContActualSmoothLineGluing.Represents F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ M HR HP HH (U i)) HR HP HH (Z i j).val (z i j)) ∧
      (∀ i j, (z i j, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) 0 • z i j) ∈
        (ResidualHilbertCenters.sourceLaplacian F ζ hζ M HR HP HH (U i)).graph) ∧
      (∀ i j, ResidualHilbertCenters.CuspEigentestOrthogonal F ζ hζ M HR HP HH (U i) 0 (z i j)) ∧
      (∀ i j g, KPMsGreenFlux.casimir F ζ hζ
        (groupScalar F ζ hζ M HR HP HH (U i) (Z i j)) g =
        KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
          groupScalar F ζ hζ M HR HP HH (U i) (Z i j) g) ∧
      (∀ i j, KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
        F ζ hζ M HR HP HH (U i) (Z i j) → Z i j = 0) ∧
      ∀ g, coreResidue R P C x g = ∑ i, ∑ j, B i j 0 * actualRightWord F ζ hζ (w i j)
        (groupScalar F ζ hζ M HR HP HH (U i) (Z i j)) g := by
  letI : T2Space (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨M, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨HR, _, _, HP, ⟨HH⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ (Measure.haar : Measure (G F ζ hζ)) inferInstance
  let A := ownedLiteralResidueFamily (full_product_compact_iwasawa R)
  obtain ⟨n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, he⟩ :=
    ResidualHilbertCenters.finite_owned_residue_hilbert_orthogonal_centers F ζ hζ M HR HP HH
      (fullProductCompact R) (full_product_compact_iwasawa R)
      (asLiteralFlat (coreFlatInsertion R P C x)) A
  refine ⟨M, HR, HP, HH, n, U, m, w, B, Z, z, hz, heig, horth, hnative, hcus, ?_⟩
  intro g
  have hpin : coreResidue R P C x = A.cleared (asLiteralFlat (coreFlatInsertion R P C x)) 0 := by
    change A.residue (literalZeroProfileEquiv (full_product_compact_iwasawa R)
      (coreFlatInsertion R P C x)) = _
    exact A.residue_flat _
  rw [hpin]
  exact he g

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.ChamberHolomorphy
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming standard_integrable → standard_integrable
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming literal_two_cells → literal_two_cells
open _root_.DedekindZetaZeroFree.KPLiteralScatteringGlobalContinuation renaming exponential_integral_differentiable → exponential_integral_differentiable
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)

def coreScattering (x : V) (s : ℂ) (g : G F ζ hζ) : ℂ :=
  ∫ y : KPAdeles F, (coreFlatInsertion R P C x).val s
    (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y * g)
      ∂KPAdditiveHaar.adelicMeasure F

theorem coreScattering_integrable (x : V) (s : ℂ) (hs : (1 / 3 : ℝ) < s.re)
    (g : G F ζ hζ) :
    Integrable (fun y : KPAdeles F => (coreFlatInsertion R P C x).val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y * g))
      (KPAdditiveHaar.adelicMeasure F) :=
  standard_integrable F ζ hζ (fullProductCompact R) (full_product_compact_iwasawa R)
    (coreFlatInsertion R P C x) s hs g

theorem coreChamber_constantTerm (x : V)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : G F ζ hζ) :
    (∫ q : KPAdditiveQuotient F,
      eisenstein F ζ hζ (fullProductCompact R) (coreFlatInsertion R P C x) s
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ) =
      (μ.real Set.univ : ℂ) * ((coreFlatInsertion R P C x).val s g + coreScattering R P C x s g) :=
  literal_two_cells F ζ hζ (fullProductCompact R) (full_product_compact_iwasawa R) μ hμ
    (coreFlatInsertion R P C x) s hs g

theorem coreScattering_analytic (x : V) (g : G F ζ hζ) :
    AnalyticOnNhd ℂ (fun s => coreScattering R P C x s g)
      {s : ℂ | (1 / 3 : ℝ) < s.re} := by
  let f := coreFlatInsertion R P C x
  let arg : KPAdeles F → G F ζ hζ := fun y =>
    KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y * g
  let p := fun y => KPLiteralChamber.iwasawaTriple F ζ hζ
    (fullProductCompact R) (full_product_compact_iwasawa R) (arg y)
  let l : KPAdeles F → ℝ := fun y => Real.log
    (((KPGlobalTorusFunctionData.delta F ζ hζ (p y).1 : NNReal) : ℝ))
  let c : KPAdeles F → ℂ := fun y => f.val 0 ((p y).1.val * (p y).2.2.val)
  have hf (s : ℂ) (y : KPAdeles F) :
      f.val s (arg y) = Complex.exp (s * (l y : ℂ)) * c y := by
    rw [← KPLiteralChamber.compactExtension_eq_flat F ζ hζ
      (fullProductCompact R) (full_product_compact_iwasawa R) f s (arg y)]
    rfl
  have hint (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) :
      Integrable (fun y => Complex.exp (s * (l y : ℂ)) * c y)
        (KPAdditiveHaar.adelicMeasure F) := by
    simpa only [← hf] using coreScattering_integrable R P C x s hs g
  have hd := exponential_integral_differentiable (KPAdditiveHaar.adelicMeasure F)
    l c ((1 : ℝ) / 3) hint
  have heq : (fun s => coreScattering R P C x s g) =
      (fun s => ∫ y, Complex.exp (s * (l y : ℂ)) * c y
        ∂KPAdditiveHaar.adelicMeasure F) := by
    funext s
    unfold coreScattering
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y => hf s y))
  rw [heq]
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.TensorProducts.CoreCompactCovariance
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages ThetaExpansion MomentSources TensorActionSource KPLiteralRaw
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem coreFlatInsertion_compact (w : InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C))
    (z : ℂ) (g : Group R) :
    (coreFlatInsertion R P C (coreCompactSlot R.A P C w k x)).val z g =
      (coreFlatInsertion R P C x).val z
        (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) := by
  change Complex.exp _ * quotientCoreEvaluator R.A P C (coreCompactSlot R.A P C w k x) g =
    Complex.exp _ * quotientCoreEvaluator R.A P C x _
  rw [quotientCoreEvaluator_compact]
  have hh := height_compact R g
    ⟨KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k,
      (full_product_compact_iwasawa R).2.2 w k⟩
  rw [hh]

def coreResidueOfFamily
    (E NN : Flat F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) → ℂ → Functions R)
    (hg : ExceptionalGerm F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) E NN)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain) :
    RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) →ₗ[ℂ] Functions R :=
  (literalFlatResidue (full_product_compact_iwasawa R) E NN hg hm).comp (coreFlatInsertion R P C)

theorem coreResidueOfFamily_compact
    (E NN : Flat F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) → ℂ → Functions R)
    (hg : ExceptionalGerm F R.A.zeta12 R.A.primitive_zeta12 (fullProductCompact R) E NN)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain)
    (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C))
    (g : Group R) :
    coreResidueOfFamily R P C E NN hg hm (coreCompactSlot R.A P C w k x) g =
      coreResidueOfFamily R P C E NN hg hm x
        (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) := by
  have ht := literal_cleared_finite_transfer E NN hg hm
    (coreFlatInsertion R P C x)
    (fun _ : Fin 1 => coreFlatInsertion R P C (coreCompactSlot R.A P C w k x))
    (fun _ _ => (1 : ℂ)) (fun _ => analyticOnNhd_const)
    (KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k)
    (by
      intro z hz a
      simp only [Fin.sum_univ_one, one_mul]
      rw [hg.1 _ z hz, hg.1 _ z hz]
      unfold eisenstein
      simp only [← mul_assoc, ← coreFlatInsertion_compact R P C w k x]) g
  change NN (coreFlatInsertion R P C (coreCompactSlot R.A P C w k x)) 0 g =
    NN (coreFlatInsertion R P C x) 0 _
  simpa only [Fin.sum_univ_one, one_mul] using ht.symm

theorem coreResidue_eq_owned_cleared
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)) :
    coreResidue R P C x =
      (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared
        (asLiteralFlat (coreFlatInsertion R P C x)) 0 := by
  change (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).residue
    (literalZeroProfileEquiv (full_product_compact_iwasawa R) (coreFlatInsertion R P C x)) = _
  exact LiteralResidueFamily.residue_flat _ _

theorem coreResidue_eq_ofFamily :
    coreResidue R P C = coreResidueOfFamily R P C
      (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).E
      (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared
      (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).germ
      (fun f g => ((ownedLiteralResidueFamily (full_product_compact_iwasawa R)).normal f g).meromorphicOn) := by
  apply LinearMap.ext
  intro x
  funext g
  exact congrFun (coreResidue_eq_owned_cleared R P C x) g

theorem coreResidue_compact (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C))
    (g : Group R) :
    coreResidue R P C (coreCompactSlot R.A P C w k x) g =
      coreResidue R P C x
        (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) := by
  rw [coreResidue_eq_ofFamily]
  exact coreResidueOfFamily_compact R P C _ _ _ _ w k x g

theorem coreResidue_stage_compact (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (hw : Sum.inl w ∈ s.val)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) (g : Group R) :
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ (plusReference R.A P C)
      (bad R.A P C) s (compactSlot R.A P C s.val w hw k x)) g =
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ (plusReference R.A P C)
      (bad R.A P C) s x)
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) := by
  have h := coreResidue_compact R P C w k
    (RestrictedTensorSimple.stageInclusion _ (plusReference R.A P C) (bad R.A P C) s x) g
  rw [coreCompactSlot_stage] at h
  exact h

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactBanachNumerator
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
local notation "AF" => ownedLiteralResidueFamily (full_product_compact_iwasawa R)
set_option maxHeartbeats 1600000

theorem core_compact_clearing (x : V) (D : Set (G F ζ hζ)) (hD : IsCompact D) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∃ (r : ℝ) (N : ℂ → C(D, ℂ)), 0 < r ∧
      Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ N (Metric.ball (0 : ℂ) r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ g : D,
        N s g = (AF).cleared (coreFlatInsertion R P C x) s g := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let f : Flat F ζ hζ (fullProductCompact R) := asLiteralFlat (coreFlatInsertion R P C x)
  obtain ⟨q, J, T, t, hq, hq0, hJ, hch, ht, htb, hT, hclear⟩ :=
    SharedSource.literal_compact_numerator_exists D hD (fullProductCompact R)
      (full_product_compact_iwasawa R) f
  obtain ⟨U, u, hU, hc, hUc, hu, hub, hE, hAc, han⟩ := (AF).germ.2 f
  have hqne : ∀ᶠ s in 𝓝 (0 : ℂ), q s ≠ 0 :=
    (hq 0 (by norm_num [KPContinuation.spectralDomain])).continuousAt.eventually_ne
      (by rw [hq0]; exact one_ne_zero)
  obtain ⟨v, hv, hvq⟩ := Metric.mem_nhds_iff.mp hqne
  let r := min t (min u v)
  have hr : 0 < r := lt_min ht (lt_min hu hv)
  let N : ℂ → C(D, ℂ) := fun s => (q s)⁻¹ • T s
  have hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans htb
  have hn : AnalyticOnNhd ℂ N (Metric.ball (0 : ℂ) r) := by
    intro s hs
    exact ((hq s (hb hs)).inv (hvq
      (Metric.ball_subset_ball ((min_le_right t _).trans (min_le_right u v)) hs))).smul
      (hT s (Metric.ball_subset_ball (min_le_left _ _) hs))
  refine ⟨r, N, hr, hb, hn, ?_⟩
  intro s hs g
  have hjg : MeromorphicOn (fun z => J z g) KPContinuation.spectralDomain :=
    _root_.DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation.meromorphicOn_observation
      (ContinuousMap.evalCLM ℂ g) J _ hJ
  have he : (fun z => J z g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => q z * (AF).E f z g) := by
    apply _root_.DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation.chamber_identity_germ hjg
      (hq.meromorphicOn.mul ((AF).normal f g).meromorphicOn)
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ?_ 0 ?_
    · intro z hz
      change J z g = q z * (AF).E f z g
      rw [hch z hz, (AF).germ.1 f z hz]
    · norm_num [KPContinuation.spectralDomain]
  have heg : (fun z => N z g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => (AF).cleared f z g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with z he hz hzne
    have hzt := Metric.ball_subset_ball (min_le_left t _) hz
    have hzu := Metric.ball_subset_ball ((min_le_right t _).trans (min_le_left u v)) hz
    have hzv := Metric.ball_subset_ball ((min_le_right t _).trans (min_le_right u v)) hz
    dsimp only [N]
    rw [hclear z hzt hzne]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, he]
    rw [congrFun (hAc z hzu hzne) g]
    change _ = z * (AF).E f z g
    calc
      _ = z * ((q z)⁻¹ * q z) * (AF).E f z g := by ring
      _ = _ := by rw [inv_mul_cancel₀ (hvq hzv), mul_one]
  have hng : AnalyticOnNhd ℂ (fun z => N z g) (Metric.ball (0 : ℂ) r) := by
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
      ((ContinuousMap.evalCLM ℂ g).analyticOnNhd Set.univ).comp hn
        (fun _ _ => Set.mem_univ _)
  have hag : AnalyticOnNhd ℂ (fun z => (AF).cleared f z g) (Metric.ball (0 : ℂ) r) :=
    (han g).mono (Metric.ball_subset_ball ((min_le_right t _).trans (min_le_left u v)))
  have he0 := ((hng 0 (Metric.mem_ball_self hr)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hag 0 (Metric.mem_ball_self hr)).continuousAt).mp heg
  exact hng.eqOn_of_preconnected_of_eventuallyEq hag (convex_ball (0 : ℂ) r).isPreconnected
    (Metric.mem_ball_self hr) he0 hs

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.GlobalFiberIntegral
section








noncomputable section
open scoped Classical NumberField TensorProduct BigOperators NNReal ENNReal
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField MeasureTheory KPGlobalTorusFiniteStages KPLiteralRaw KPAdelicCoverRestrictedProduct
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open KPGlobalTorusPeriodizationInverse hiding productModel
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem integrable_idele_mul (a : (KPGlobalTorusFunctionData.Adeles F)ˣ)
    (f : KPGlobalTorusFunctionData.Adeles F → ℂ) :
    Integrable (fun x => f (x * a.val)) (KPAdditiveHaar.adelicMeasure F) ↔
      Integrable f (KPAdditiveHaar.adelicMeasure F) := by
  let μ := KPAdditiveHaar.adelicMeasure F
  let e := ContinuousAddEquiv.mulLeft a
  let : μ.IsAddHaarMeasure := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let : μ.Regular := inferInstance
  have hm := addEquivAddHaarChar_smul_map μ e
  have hp := addEquivAddHaarChar_pos e
  have he : Integrable f (Measure.map e μ) ↔ Integrable (f ∘ e) μ :=
    e.toHomeomorph.measurableEmbedding.integrable_map_iff
  have hi : Integrable f μ ↔ Integrable f (Measure.map e μ) := by
    nth_rw 1 [← hm]
    change Integrable f ((addEquivAddHaarChar e : ENNReal) • Measure.map e μ) ↔ _
    exact integrable_smul_measure (by exact_mod_cast hp.ne') ENNReal.coe_ne_top
  rw [hi, he]
  simp only [μ, e, Function.comp_def, ContinuousAddEquiv.mulLeft_apply, mul_comm]

theorem coreFlatFiber_chamber_shift (x : Core) (z : ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ e = 1)
    (y : KPGlobalTorusFunctionData.Adeles F) :
    (coreFlatInsertion R P C x).val z
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y *
        NormOneTorusAlgebra.rightEvaluation F ζ hζ e) =
      (coreFlatFiber R P C x z (CofactorChamber.chamberRaw F ζ hζ
        (y * (KPGlobalTorusFunctionData.p F ζ hζ
          (KPMsRationalCompactCrossPairing.weylTorusConjugation F ζ hζ e))⁻¹.val))).val.val e := by
  rw [coreFlatFiber_chamber_normOne_value R P C x z _ e hδ]
  apply congrArg ((coreFlatInsertion R P C x).val z)
  simpa only [mul_one, KPRationalAdelicSplitting.pglW, KPCubicCoverConstruction.adelicW] using NormOneTorusAlgebra.chamber_rightEvaluation F ζ hζ e y 1

theorem coreFlatFiber_chamber_integrable (x : Core) (z : ℂ) (hz : (1/3 : ℝ) < z.re)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ e = 1) :
    Integrable (fun y : KPGlobalTorusFunctionData.Adeles F =>
      (coreFlatFiber R P C x z (CofactorChamber.chamberRaw F ζ hζ y)).val.val e)
      (KPAdditiveHaar.adelicMeasure F) := by
  let a := KPGlobalTorusFunctionData.p F ζ hζ
    (KPMsRationalCompactCrossPairing.weylTorusConjugation F ζ hζ e)
  have hi := coreScattering_integrable R P C x z hz (NormOneTorusAlgebra.rightEvaluation F ζ hζ e)
  have hi' := hi.congr (Filter.Eventually.of_forall (coreFlatFiber_chamber_shift R P C x z e hδ))
  exact (integrable_idele_mul a⁻¹ _).mp hi'

theorem coreFlatFiber_chamber_integral (x : Core) (z : ℂ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ e = 1) :
    coreScattering R P C x z (NormOneTorusAlgebra.rightEvaluation F ζ hζ e) =
      ∫ y : KPGlobalTorusFunctionData.Adeles F,
        (coreFlatFiber R P C x z (CofactorChamber.chamberRaw F ζ hζ y)).val.val e
        ∂KPAdditiveHaar.adelicMeasure F := by
  let : (KPAdditiveHaar.adelicMeasure F).IsAddHaarMeasure := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  unfold coreScattering
  simp_rw [coreFlatFiber_chamber_shift R P C x z e hδ]
  rw [KPGlobalResidualKernel.ScatteringResidue.idele_integral_mul_inv
    (KPAdditiveHaar.adelicMeasure F)
    (KPGlobalTorusFunctionData.p F ζ hζ (KPMsRationalCompactCrossPairing.weylTorusConjugation F ζ hζ e))
    (fun y => (coreFlatFiber R P C x z (CofactorChamber.chamberRaw F ζ hζ y)).val.val e),
    NormOneTorusAlgebra.rightEvaluation_abs F ζ hζ e hδ]
  simp only [Units.val_one, NNReal.coe_one, Complex.ofReal_one, one_mul]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.ScatteringIntegralExhaustion
section








noncomputable section
open scoped Classical NumberField BigOperators Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false

theorem chamber_right_spec (y : KPGlobalTorusFunctionData.Adeles F) (a : Raw R) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (chamberRaw F ζ hζ y * a)) =
      KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y *
        scalarQuotient F ζ hζ (amalgamation F ζ hζ a) := by
  rw [map_mul, map_mul, LiteralSource.chamberRaw_spec]

theorem current_scattering_integral_exhaustion (x : PlusCore R N P C)
    (a : Raw R) (z : ℂ) (hz : (1 / 3 : ℝ) < z.re) :
    Tendsto (fun Q : Finset (KPFinitePlace F) =>
      ∫ y : KPGlobalTorusFunctionData.Adeles F,
        (LiteralSource.coreFlatInsertion R P C (coreEquiv R N P C x)).val z
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ (chamberRaw F ζ hζ y * a)))
        ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) atTop
      (𝓝 (LiteralSource.coreScattering R P C (coreEquiv R N P C x) z
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ a)))) := by
  simp_rw [chamber_right_spec]
  have hi := LiteralSource.coreScattering_integrable R P C (coreEquiv R N P C x) z hz
    (scalarQuotient F ζ hζ (amalgamation F ζ hζ a))
  have h := tendsto_setIntegral_of_monotone
    (FullSourceExhaustion.adelicBox_measurable F)
    (FullSourceExhaustion.adelicBox_monotone F) hi.integrableOn
  rw [FullSourceExhaustion.adelicBox_iUnion F, Measure.restrict_univ] at h
  exact h

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.EulerProducts.ExteriorNormalizer
section







noncomputable section
open scoped NumberField Classical BigOperators Topology
open Filter IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ExteriorFactorLimit
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

 def primeEquiv : HeightOneSpectrum (𝓞 F) ≃ ExteriorIdealEuler.PrimeIndex (⊤ : Ideal (𝓞 F)) where
  toFun q := ⟨⟨q.asIdeal,q.ne_bot,by simp⟩,q.prime⟩
  invFun q := HeightOneSpectrum.ofPrime q.property
  left_inv q := rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl

private theorem global_inverse_euler (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun q : HeightOneSpectrum (𝓞 F) => 1 - (Ideal.absNorm q.asIdeal : ℂ)^(-z))
      (GlobalZetaNormalizer.zeta  F ζ hζ z)⁻¹ ∧
    GlobalZetaNormalizer.zeta  F ζ hζ z ≠ 0 := by
  have h := ExteriorIdealEuler.exterior_ideal_euler
    (fun _ : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => (1 : ℂ))
    (ExteriorIdealEuler.constant_one_isCoefficient _) z hz
  have heq : (∑' I : ExteriorIdeal (⊤ : Ideal (𝓞 F)),
      ExteriorIdealEuler.summand (fun _ => (1 : ℂ)) z I) = GlobalZetaNormalizer.zeta  F ζ hζ z := by
    rw [← (GlobalZetaNormalizer.actual_principal_continuation  F ζ hζ).2.2.2.2.2.2.2 z hz |>.tsum_eq]
    simp only [ExteriorIdealEuler.summand,one_mul]
    apply tsum_subtype_eq_of_support_subset
      (f := fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℂ)^(-z))
      (s := {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤})
    intro I hI
    refine ⟨?_,by simp⟩
    intro hbot
    subst I
    have hz0 : -z ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_re_pos (by linarith))
    simp [Ideal.absNorm_bot, Complex.zero_cpow hz0] at hI
  rw [heq] at h
  have hp := (primeEquiv F).hasProd_iff.mpr h.2.2.2
  refine ⟨?_,h.2.2.1⟩
  apply hp.congr
  intro q
  simp only [Function.comp_apply, primeEquiv, Equiv.coe_fn_mk,
    ExteriorIdealEuler.primeTerm, ExteriorIdealEuler.summand, one_mul]

private theorem local_euler_nonzero (z : ℂ) (hz : 1 < z.re)
    (q : HeightOneSpectrum (𝓞 F)) : 1 - (Ideal.absNorm q.asIdeal : ℂ)^(-z) ≠ 0 := by
  have hq : (1 : ℝ) < Ideal.absNorm q.asIdeal := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm q
  have hn : ‖(Ideal.absNorm q.asIdeal : ℂ)^(-z)‖ < 1 := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simp only [Complex.neg_re]; linarith)
  intro h
  have he := (sub_eq_zero.mp h).symm
  exact (lt_irrefl (1 : ℝ)) (by simpa only [he,norm_one] using hn)

private theorem exterior_inverse_euler
    (E : Finset (HeightOneSpectrum (𝓞 F))) (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun q : HeightOneSpectrum (𝓞 F) => if q ∈ E then 1 else
      1 - (Ideal.absNorm q.asIdeal : ℂ)^(-z))
      (GlobalZetaNormalizer.exteriorZeta  F ζ hζ E z)⁻¹ ∧
    GlobalZetaNormalizer.exteriorZeta  F ζ hζ E z ≠ 0 := by
  have h := global_inverse_euler F ζ hζ  z hz
  have he := h.1.congr_cofinite₀ (s := E)
    (g := fun q => if q ∈ E then 1 else 1 - (Ideal.absNorm q.asIdeal : ℂ)^(-z))
    (fun q _ => local_euler_nonzero F z hz q) (fun q hq => by simp [hq])
  have hd : PositiveZetaResidue.exteriorEulerFactor F E z ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => local_euler_nonzero F z hz q)
  have hone : (∏ q ∈ E, if q ∈ E then (1 : ℂ) else
      1 - (Ideal.absNorm q.asIdeal : ℂ)^(-z)) = 1 :=
    Finset.prod_eq_one (fun q hq => by simp [hq])
  rw [hone] at he
  refine ⟨?_,mul_ne_zero h.2 hd⟩
  convert he using 1
  simp [GlobalZetaNormalizer.exteriorZeta,PositiveZetaResidue.exteriorEulerFactor,
    div_eq_mul_inv, mul_comm]

theorem exterior_goodFactor_hasProd
    (E : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) (hs : (1 : ℝ)/3 < s.re) :
    HasProd (fun q : HeightOneSpectrum (𝓞 F) => if q ∈ E then 1 else
      KPGlobalFiniteSIntertwiner.goodFactor F q s)
      (KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E s) := by
  have h1 := exterior_inverse_euler F ζ hζ  E (1+6*s) (by simp only [Complex.add_re,Complex.mul_re]; norm_num; linarith)
  have h2 := exterior_inverse_euler F ζ hζ  E (2+6*s) (by simp only [Complex.add_re,Complex.mul_re]; norm_num; linarith)
  have hp := h2.1.div₀ h1.1 (inv_ne_zero h1.2)
  convert hp using 1
  · funext q
    by_cases hq : q ∈ E
    · simp [hq]
    · simp only [hq,ite_false,KPGlobalFiniteSIntertwiner.goodFactor,
        KPGlobalGoodEulerFactor.sphericalCoefficient,Complex.ofReal_one,one_mul]
      have he (a : ℂ) : (Ideal.absNorm q.asIdeal : ℂ)^(-(a+6*s)) =
          Complex.exp ((-a-6*s)*(Real.log (KPGlobalFiniteSIntertwiner.residueSize F q) : ℂ)) := by
        have hn : (Ideal.absNorm q.asIdeal : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm q)))
        rw [Complex.cpow_def_of_ne_zero hn,← Complex.ofReal_natCast,
          ← Complex.ofReal_log (by positivity)]
        simp only [KPGlobalFiniteSIntertwiner.residueSize]
        congr 1
        ring
      rw [he 2,he 1]
  · simp only [KPGlobalFiniteSIntertwiner.normalizer,GlobalZetaNormalizer.exceptionalNormalizer]
    field_simp

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ExteriorFactorLimit

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.GlobalExistence
section








noncomputable section
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming adelic_measure_box → adelic_measure_box
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming finite_measure_sigmaFinite → finite_measure_sigmaFinite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.TraceBox renaming arch_measure_sigmaFinite → arch_measure_sigmaFinite
local instance cofactorGlobalProducerArchMeasurable (F : Type) [Field F] [NumberField F] : MeasurableSpace (NumberField.InfiniteAdeleRing F) := borel _
local instance cofactorGlobalProducerArchBorel (F : Type) [Field F] [NumberField F] : BorelSpace (NumberField.InfiniteAdeleRing F) := ⟨rfl⟩
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming forwardSection_real_formula → forwardSection_real_formula
open scoped Classical NumberField TensorProduct BigOperators Topology
open Filter
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber
open KPLocalPrincipalSeries KPGlobalTorusFiniteStages KPLocalExceptionalConstruction
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

 theorem exterior_enlargement_tendsto
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) :
    Tendsto (fun T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) =>
      KPGlobalFiniteSIntertwiner.enlargementFactor F E (E ∪ T) s) atTop
      (𝓝 (KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E s)) := by
  have hp := ExteriorFactorLimit.exterior_goodFactor_hasProd F ζ hζ  E s hs
  have he (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) :
      KPGlobalFiniteSIntertwiner.enlargementFactor F E (E ∪ T) s =
        ∏ q ∈ T, if q ∈ E then (1 : ℂ) else KPGlobalFiniteSIntertwiner.goodFactor F q s := by
    unfold KPGlobalFiniteSIntertwiner.enlargementFactor
    simp only [Finset.union_sdiff_left]
    calc
      (∏ q ∈ T \ E, KPGlobalFiniteSIntertwiner.goodFactor F q s) =
          ∏ q ∈ T.filter (fun q => q ∉ E), KPGlobalFiniteSIntertwiner.goodFactor F q s := by
            congr 1
            ext q
            simp
      _ = _ := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro q _
        by_cases hq : q ∈ E <;> simp [hq]
  change Tendsto (fun T => ∏ q ∈ T, if q ∈ E then (1 : ℂ) else
    KPGlobalFiniteSIntertwiner.goodFactor F q s) atTop _ at hp
  simpa only [he] using hp

theorem exists_current_global_cofactor
    (E : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (hD : localDifferentSupport F ⊆ (E : Set _)) :
    ∃ (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
        (C.canonical q.val).iwasawa .plus)
      (t : KPGlobalTorusFunctionData.E F ζ hζ) (b : ℂ → ℂ),
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1 ∧
      MeromorphicOn b Set.univ ∧ AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      ∀ z : ℂ, (1/3 : ℝ) < z.re →
        coreScattering R P C (cofactorSourceCore R P C E hE φ) z
          (NormOneTorusAlgebra.rightEvaluation F ζ hζ t) =
          KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E z * b z := by
  obtain ⟨φ,t,b,ht,hm,ha,hn,hbox⟩ := exists_current_boxed_cofactor R P C E hE hD
  refine ⟨φ,t,b,ht,hm,ha,hn,?_⟩
  intro z hz
  let x := cofactorSourceCore R P C E hE φ
  have hi := coreFlatFiber_chamber_integrable R P C x z hz t ht
  have hl := tendsto_setIntegral_of_monotone
    (FullSourceExhaustion.adelicBox_measurable F)
    (FullSourceExhaustion.adelicBox_monotone F) hi.integrableOn
  rw [FullSourceExhaustion.adelicBox_iUnion F, Measure.restrict_univ] at hl
  have hl' := hl.comp (tendsto_atTop_mono (fun T : Finset (KPFinitePlace F) =>
    (Finset.subset_union_right : T ⊆ E ∪ T)) tendsto_id)
  rw [← coreFlatFiber_chamber_integral R P C x z t ht] at hl'
  have he := (exterior_enlargement_tendsto R  E z hz).mul_const (b z)
  have he' := he.congr' (Filter.Eventually.of_forall (fun T =>
    (hbox (E ∪ T) Finset.subset_union_left z (by
      change -(1/6 : ℝ) < z.re
      linarith)).symm))
  exact tendsto_nhds_unique hl' he'

end DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.NormalizedScattering
section








noncomputable section
open scoped Classical NumberField BigOperators Topology TensorProduct
open NumberField MeasureTheory Filter
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource.CofactorChamber renaming exterior_enlargement_tendsto → exterior_enlargement_tendsto
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open MomentSources KPGlobalTorusFiniteStages FaithfulSource FaithfulSource.RepairedInducing
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open LiteralSource.CofactorChamber KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem current_normalized_scattering
    (s : RestrictedTensorSimple.Level (bad R P C))
    (K : Set (Raw R)) (hK : IsCompact K) :
    ∃ E : Finset (KPFinitePlace F), ∃ hsE : s.val.toRight ⊆ E, ∃ hCE : C.exceptional ⊆ E,
      ∀ a ∈ K, ∀ z : ℂ, (1 / 3 : ℝ) < z.re →
      ∀ v : RestrictedTensorSimple.Stage (Plus R N P C) s.val,
        LiteralSource.coreScattering R P C
          (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v)) z
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ a)) =
        KPGlobalFiniteSIntertwiner.normalizer F  ζ hζ E z *
          (parameterStage R N P C (fullCompact R P C) (fullLevel R P C E hCE) a z
            (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
              (bad R P C) s (fullLevel R P C E hCE)
              (sourceStage_le_fullLevel R P C s E hCE hsE) v)).val.val 1 := by
  obtain ⟨E₀,hs₀,hC₀,hbox⟩ := current_source_box_integral R N P C s K hK
  obtain ⟨E₁,h01,hC₁,htail⟩ := compact_split_tail R P C K hK E₀
  let E := E₁ ∪ (finite_localDifferentSupport F).toFinset
  have h1E : E₁ ⊆ E := Finset.subset_union_left
  have h0E : E₀ ⊆ E := h01.trans h1E
  have hsE : s.val.toRight ⊆ E := hs₀.trans h0E
  have hCE : C.exceptional ⊆ E := hC₁.trans h1E
  have hD : localDifferentSupport F ⊆ (E : Set _) := by
    intro q hq
    exact Finset.mem_union_right E₁ ((finite_localDifferentSupport F).mem_toFinset.mpr hq)
  refine ⟨E,hsE,hCE,?_⟩
  intro a ha z hz v
  have hzD : z ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ) / 6 < z.re
    linarith
  let e := fullLevel R P C E hCE
  have hse : s ≤ e := sourceStage_le_fullLevel R P C s E hCE hsE
  let ve := RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s e hse v
  let b := (parameterStage R N P C (fullCompact R P C) e a z ve).val.val 1
  have hb (Q : Finset (KPFinitePlace F)) (hEQ : E ⊆ Q) :
      (∫ y : KPGlobalTorusFunctionData.Adeles F,
        (LiteralSource.coreFlatInsertion R P C
          (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s v))).val z
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ (chamberRaw F ζ hζ y * a)))
        ∂(KPAdditiveHaar.adelicMeasure F).restrict (TraceBox.adelicBox F Q)) =
        KPGlobalFiniteSIntertwiner.enlargementFactor F E Q z * b := by
    have h0Q := h0E.trans hEQ
    have hCQ := hCE.trans hEQ
    let q := fullLevel R P C Q hCQ
    have heq : e ≤ q := by
      intro p hp
      cases p with
      | inl w => simp [q,fullLevel,LiteralSource.cofactorSourceLevel]
      | inr r =>
        have hr : r ∈ E := by simpa [e,fullLevel,LiteralSource.cofactorSourceLevel] using hp
        simpa [q,fullLevel,LiteralSource.cofactorSourceLevel] using hEQ hr
    have hat : ∀ r : KPFinitePlace F, Sum.inr r ∈ q.val → Sum.inr r ∉ e.val →
        KPPGLLocalCover.coverQuotient F ζ hζ (.inr r) (a (.inr r)) ∈
          (C.canonical r).iwasawa.compact.toOpenSubgroup := by
      intro r _ hr
      have hrE : r ∉ E := by simpa [e,fullLevel,LiteralSource.cofactorSourceLevel] using hr
      exact htail a ha r (fun h => hrE (h1E h))
    have heuler := parameterStage_compact_euler_enlargement R N P C e q heq a hat z hzD ve
    have ht : RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
        (bad R P C) e q heq ve =
      RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
        (bad R P C) s q (hse.trans heq) v :=
      DirectedSystem.map_map (f := fun {i j} h =>
        RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
          (bad R P C) i j h) hse heq v
    rw [ht] at heuler
    have hv := congrArg (fun f : KPGlobalResidualConstruction.smoothRationalFiber F ζ hζ =>
      f.val.val 1) heuler
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at hv
    have hn := full_exterior_product R N P C E Q hCE hCQ hD z
    have hout := (hbox Q h0Q a ha z hzD v).2
    refine hout.trans (hv.trans ?_)
    apply congrArg (fun c : ℂ => c * b)
    calc
      _ = ∏ p ∈ (fullLevel R P C Q hCQ).val \ (fullLevel R P C E hCE).val,
          exteriorFactor R N z p := by
        apply Finset.prod_congr
        · ext p
          simp [q,e]
        · intro p _
          rfl
      _ = _ := hn
  have hl := current_scattering_integral_exhaustion R N P C
    (RestrictedTensorSimple.stageInclusion _ _ _ s v) a z hz
  have hl₁ := hl.comp (tendsto_atTop_mono (fun T : Finset (KPFinitePlace F) =>
    (Finset.subset_union_right : T ⊆ E ∪ T)) tendsto_id)
  have he := (exterior_enlargement_tendsto R  E z hz).mul_const b
  have he₁ := he.congr' (Filter.Eventually.of_forall (fun T =>
    (hb (E ∪ T) Finset.subset_union_left).symm))
  exact tendsto_nhds_unique hl₁ he₁

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.FiniteEulerDeletion
section









open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.Detector

noncomputable section

private lemma absNorm_prime_ge_two (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    intro h; rw [Ideal.absNorm_eq_zero_iff] at h; exact v.ne_bot h
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    intro h; rw [Ideal.absNorm_eq_one_iff] at h
    exact (Ideal.IsMaximal.ne_top v.isMaximal) h
  omega

private lemma absNorm_prime_gt_one (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
  have h : (2:ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast absNorm_prime_ge_two F v
  linarith

private lemma absNorm_prime_rpow_lt_one (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {σ : ℝ} (hσ : 0 < σ) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (absNorm_prime_gt_one F v) (by linarith)

def exteriorFrequencyPrimeSupport (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (u : S.integer F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | v ∉ S ∧ v.valuation F (u : F) < 1}

def finiteEulerLocalFactor (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a s : ℂ) : ℂ :=
  1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)

def finiteEulerPlusMajorant (F : Type) [Field F] [NumberField F]
    (D : Set (HeightOneSpectrum (𝓞 F))) (σ : ℝ) : ℝ :=
  ∏ᶠ v : D, (1 + (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-σ))

def finiteEulerInverseMajorant (F : Type) [Field F] [NumberField F]
    (D : Set (HeightOneSpectrum (𝓞 F))) (σ : ℝ) : ℝ :=
  ∏ᶠ v : D, (1 - (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-σ))⁻¹

def finiteEulerDeletionMask (F : Type) [Field F] [NumberField F]
    (D : Set (HeightOneSpectrum (𝓞 F)))
    (a : HeightOneSpectrum (𝓞 F) → ℂ) (s : ℂ) : ℂ :=
  ∏ᶠ v : D, finiteEulerLocalFactor F v.val (a v.val) s

def deletedPrimitiveIdealCoefficient (F : Type) [Field F] [NumberField F]
    (ω : PrimitiveFrequencyCharacter F) (D : Set (HeightOneSpectrum (𝓞 F)))
    (I : Ideal (𝓞 F)) : ℂ :=
  if ∃ v ∈ D, I ≤ v.asIdeal then 0 else ω.character I

theorem exterior_frequency_support_finite_norm_pos
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (u : S.integer F) (hu : u ≠ 0) :
    (exteriorFrequencyPrimeSupport F S u).Finite ∧
      Finite ((S.integer F) ⧸ Ideal.span {u}) ∧
      1 ≤ frequencyNorm F S u := by
  classical
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  have hfin := HeightOneSpectrum.Support.finite (𝓞 F) ((u : F)⁻¹)
  have hext : (exteriorFrequencyPrimeSupport F S u).Finite := hfin.subset (by
    intro v hv
    exact ((v.valuation F).val_lt_one_iff huF).mp hv.2)
  obtain ⟨Sf, hSf⟩ := hS.exists_finset_coe
  have hq : Finite ((S.integer F) ⧸ Ideal.span {u}) := by
    subst S
    exact (sProductModulus_eq_principalIdeal_index F Sf u hu).1
  letI := hq
  exact ⟨hext, hq, Nat.card_pos⟩

theorem finite_euler_local_factor_nonzero
    (F : Type) [Field F] [NumberField F]
    (σ : ℝ) (hσ : 0 < σ) (v : HeightOneSpectrum (𝓞 F))
    (a s : ℂ) (ha : ‖a‖ ≤ 1) (hs : σ ≤ s.re) :
    0 < 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) ∧
      1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) ≤
        ‖finiteEulerLocalFactor F v a s‖ ∧
      finiteEulerLocalFactor F v a s ≠ 0 := by
  have hv : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hp : 0 < 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hv (neg_neg_of_pos hσ))
  have hb : ‖a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (lt_trans zero_lt_one hv)),
      Complex.neg_re]
    calc
      ‖a‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤
          1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (by positivity) _)
      _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hv.le (neg_le_neg hs)
  have hl : 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) ≤
      ‖finiteEulerLocalFactor F v a s‖ := by
    calc
      _ ≤ 1 - ‖a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := sub_le_sub_left hb 1
      _ ≤ ‖finiteEulerLocalFactor F v a s‖ := by
        simpa [finiteEulerLocalFactor] using
          (norm_sub_norm_le (1 : ℂ) (a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
  exact ⟨hp, hl, norm_pos_iff.mp (lt_of_lt_of_le hp hl)⟩

private theorem exterior_prime_divides_comap
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (u : S.integer F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ exteriorFrequencyPrimeSupport F S u) :
    v.asIdeal ∣ Ideal.comap (algebraMap (𝓞 F) (S.integer F)) (Ideal.span {u}) := by
  apply Ideal.dvd_iff_le.mpr
  intro x hx
  have hx' : (algebraMap (𝓞 F) (S.integer F)) x ∈ Ideal.span {u} := hx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hx'
  apply (v.valuation_lt_one_iff_mem (K := F) x).mp
  have hvb : v.valuation F (b : F) ≤ 1 := b.property v hv.1
  have hmul : v.valuation F (x : F) =
      v.valuation F (u : F) * v.valuation F (b : F) := by
    have hbF : (x : F) = (u : F) * (b : F) := by
      have h := congrArg (fun y : S.integer F => (y : F)) hb
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using h
    rw [hbF, map_mul]
  rw [hmul]
  have hle : v.valuation F (u : F) * v.valuation F (b : F) ≤ v.valuation F (u : F) :=
    by simpa [mul_comm] using mul_le_mul_left hvb (v.valuation F (u : F))
  exact hle.trans_lt hv.2

private theorem exterior_comap_ne_bot
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (u : S.integer F) (hu : u ≠ 0) :
    Ideal.comap (algebraMap (𝓞 F) (S.integer F)) (Ideal.span {u}) ≠ ⊥ := by
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨⟨n, ⟨d, hd⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) (u : F)
  have hn : n ≠ 0 := by
    intro hn
    have hdF : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
    simp only [hn, map_zero] at h
    exact (mul_ne_zero huF hdF) h
  intro hbot
  have hnmem : n ∈ Ideal.comap (algebraMap (𝓞 F) (S.integer F)) (Ideal.span {u}) := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨algebraMap (𝓞 F) (S.integer F) d, ?_⟩
    apply Subtype.ext
    simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul] using h.symm
  rw [hbot] at hnmem
  exact hn hnmem

private theorem exterior_ideal_norm_le_frequencyNorm
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) (u : S.integer F) (hu : u ≠ 0) :
    Ideal.absNorm (Ideal.comap (algebraMap (𝓞 F) (S.integer F)) (Ideal.span {u})) ≤
      frequencyNorm F S u := by
  classical
  let I : Ideal (𝓞 F) := Ideal.comap (algebraMap (𝓞 F) (S.integer F)) (Ideal.span {u})
  have hR : Finite ((S.integer F) ⧸ Ideal.span {u}) := by
    exact (exterior_frequency_support_finite_norm_pos F S hS u hu).2.1
  have hmap : Function.Injective (Ideal.quotientMap (Ideal.span {u})
      (algebraMap (𝓞 F) (S.integer F)) le_rfl) := Ideal.quotientMap_injective
  letI : Finite ((𝓞 F) ⧸ I) := Finite.of_injective _ hmap
  simpa [I, Ideal.absNorm_apply, frequencyNorm, Submodule.cardQuot_apply] using
    Nat.card_le_card_of_injective _ hmap

private theorem finite_masks_comparison
    (F : Type) [Field F] [NumberField F]
    (D : Set (HeightOneSpectrum (𝓞 F))) (hD : D.Finite)
    (σ : ℝ) (hσ : 0 < σ) (a : HeightOneSpectrum (𝓞 F) → ℂ) (s : ℂ)
    (ha : ∀ v ∈ D, ‖a v‖ ≤ 1) (hs : σ ≤ s.re) :
    finiteEulerDeletionMask F D a s ≠ 0 ∧
    ‖finiteEulerDeletionMask F D a s‖ ≤ finiteEulerPlusMajorant F D σ ∧
    ‖(finiteEulerDeletionMask F D a s)⁻¹‖ ≤ finiteEulerInverseMajorant F D σ := by
  letI := hD.fintype
  have hl (v : D) := finite_euler_local_factor_nonzero F σ hσ v.val (a v.val) s
    (ha _ v.property) hs
  simp only [finiteEulerDeletionMask, finiteEulerPlusMajorant, finiteEulerInverseMajorant,
    finprod_eq_prod_of_fintype, norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun v _ => (hl v).2.2), ?_, ?_⟩
  · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro v _
    have hv : 1 < (Ideal.absNorm v.val.asIdeal : ℝ) := absNorm_prime_gt_one F v.val
    have hb : ‖a v.val * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)‖ ≤
        (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-σ) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by have := absNorm_prime_ge_two F v.val; omega), Complex.neg_re]
      calc
        _ ≤ 1 * (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (ha _ v.property) (by positivity)
        _ ≤ (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-σ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hv.le (neg_le_neg hs)
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_left hb 1)
  · apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro v _
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hl v).2.2) (hl v).1).mpr (hl v).2.1

theorem frequency_finite_euler_masks_subpower
    (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : S.integer F), u ≠ 0 →
      finiteEulerPlusMajorant F (exteriorFrequencyPrimeSupport F S u) σ ≤
        C * (frequencyNorm F S u : ℝ) ^ ε ∧
      finiteEulerInverseMajorant F (exteriorFrequencyPrimeSupport F S u) σ ≤
        C * (frequencyNorm F S u : ℝ) ^ ε ∧
      ∀ (D : Set (HeightOneSpectrum (𝓞 F))),
        D ⊆ S ∪ exteriorFrequencyPrimeSupport F S u →
        ∀ (a : HeightOneSpectrum (𝓞 F) → ℂ) (s : ℂ),
          (∀ v ∈ D, ‖a v‖ ≤ 1) → σ ≤ s.re →
          finiteEulerDeletionMask F D a s ≠ 0 ∧
          ‖finiteEulerDeletionMask F D a s‖ ≤
            C * (frequencyNorm F S u : ℝ) ^ ε ∧
          ‖(finiteEulerDeletionMask F D a s)⁻¹‖ ≤
            C * (frequencyNorm F S u : ℝ) ^ ε := by
  classical
  let τ := min σ (1 / 2 : ℝ)
  have hτ : 0 < τ := lt_min hσ (by norm_num)
  have hτ1 : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨B, hB, hb⟩ := omitted_prime_euler_subpolynomial F τ hτ hτ1 ε hε
  let J : Ideal (𝓞 F) := ∏ v ∈ hS.toFinset, v.asIdeal
  have hJ : J ≠ ⊥ := Finset.prod_ne_zero_iff.mpr (fun v _ => v.ne_bot)
  have hJN : 0 < idealNorm J := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one J hJ)
  refine ⟨B * (idealNorm J) ^ ε, mul_pos hB (Real.rpow_pos_of_pos hJN _), ?_⟩
  intro u hu
  let E := exteriorFrequencyPrimeSupport F S u
  have hE := (exterior_frequency_support_finite_norm_pos F S hS u hu).1
  let I := Ideal.comap (algebraMap (𝓞 F) (S.integer F)) (Ideal.span {u})
  have hI : I ≠ ⊥ := exterior_comap_ne_bot F S u hu
  have hq : idealNorm I ≤ (frequencyNorm F S u : ℝ) := by
    dsimp [idealNorm, I]
    exact_mod_cast exterior_ideal_norm_le_frequencyNorm F S hS u hu
  have hIN : 0 ≤ idealNorm I := by dsimp [idealNorm]; positivity
  have hnorm : B * (idealNorm (I * J)) ^ ε ≤
      B * (idealNorm J) ^ ε * (frequencyNorm F S u : ℝ) ^ ε := by
    have hmul : idealNorm (I * J) = idealNorm I * idealNorm J := by
      simp [idealNorm, map_mul]
    rw [hmul, Real.mul_rpow hIN hJN.le]
    calc
      _ ≤ B * ((frequencyNorm F S u : ℝ) ^ ε * (idealNorm J) ^ ε) := by
        gcongr
      _ = _ := by ring
  have hmajor : ∀ D : Set (HeightOneSpectrum (𝓞 F)), D ⊆ S ∪ E →
      finiteEulerPlusMajorant F D σ ≤ B * (idealNorm J) ^ ε * (frequencyNorm F S u : ℝ) ^ ε ∧
      finiteEulerInverseMajorant F D σ ≤ B * (idealNorm J) ^ ε * (frequencyNorm F S u : ℝ) ^ ε := by
    intro D hD
    have hDf := (hS.union hE).subset hD
    letI := hDf.fintype
    let V := hDf.toFinset
    let T := V.image (fun v => v.asIdeal)
    have hT : ∀ p ∈ T, Prime p ∧ p ∣ I * J := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨Ideal.prime_of_isPrime v.ne_bot v.isPrime, ?_⟩
      rcases hD (hDf.mem_toFinset.mp hv) with hvS | hvE
      · apply dvd_mul_of_dvd_right
        exact Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hvS)
      · exact dvd_mul_of_dvd_left (exterior_prime_divides_comap F S u v hvE) J
    have hbound := hb (I * J) (mul_ne_zero hI hJ) T hT
    have hplus : finiteEulerPlusMajorant F D σ ≤ ∏ p ∈ T, (1 + idealNorm p ^ (-τ)) := by
      simp only [finiteEulerPlusMajorant, finprod_eq_prod_of_fintype]
      rw [← Finset.prod_subtype hDf.toFinset (fun v => hDf.mem_toFinset)
        (fun v => 1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ))]
      dsimp [T, V]
      rw [Finset.prod_image (by intro v _ w _ h; exact HeightOneSpectrum.ext h)]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro v _
      simpa [idealNorm, add_comm, τ] using add_le_add_left
        (Real.rpow_le_rpow_of_exponent_le
          (absNorm_prime_gt_one F v).le (neg_le_neg (min_le_left σ (1 / 2 : ℝ)))) 1
    have hinv : finiteEulerInverseMajorant F D σ ≤ ∏ p ∈ T, (1 - idealNorm p ^ (-τ))⁻¹ := by
      simp only [finiteEulerInverseMajorant, finprod_eq_prod_of_fintype]
      rw [← Finset.prod_subtype hDf.toFinset (fun v => hDf.mem_toFinset)
        (fun v => (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ))⁻¹)]
      dsimp [T, V]
      rw [Finset.prod_image (by intro v _ w _ h; exact HeightOneSpectrum.ext h)]
      apply Finset.prod_le_prod₀
      · intro v _; exact inv_nonneg.mpr (sub_pos.mpr (absNorm_prime_rpow_lt_one F v hσ)).le
      · intro v _
        apply (inv_le_inv₀ (sub_pos.mpr (absNorm_prime_rpow_lt_one F v hσ))
          (sub_pos.mpr (absNorm_prime_rpow_lt_one F v hτ))).mpr
        exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le
          (absNorm_prime_gt_one F v).le (neg_le_neg (min_le_left _ _))) 1
    exact ⟨hplus.trans (hbound.1.trans hnorm), hinv.trans (hbound.2.trans hnorm)⟩
  have hExt := hmajor E (Set.subset_union_right)
  refine ⟨hExt.1, hExt.2, ?_⟩
  intro D hD a s ha hs
  have hDf := (hS.union hE).subset hD
  obtain ⟨hn, hp, hi⟩ := finite_masks_comparison F D hDf σ hσ a s ha hs
  exact ⟨hn, hp.trans (hmajor D hD).1, hi.trans (hmajor D hD).2⟩

private theorem finite_prime_delete_hasSum
    (F : Type) [Field F] [NumberField F]
    (W : Ideal (𝓞 F) → ℂ) (W0 : W ⊥ = 0)
    (Wmul : ∀ a b, W (a * b) = W a * W b)
    (L : ℂ) (hW : HasSum W L) (V : Finset (HeightOneSpectrum (𝓞 F))) :
    HasSum (fun I => if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I)
      (L * ∏ v ∈ V, (1 - W v.asIdeal)) := by
  induction V using Finset.induction_on with
  | empty => simpa using hW
  | @insert p V hp ih =>
    let G : Ideal (𝓞 F) → ℂ := fun I => if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I
    have G0 : G ⊥ = 0 := by simp [G, W0]
    have Gmul (I : Ideal (𝓞 F)) : G (I * p.asIdeal) = G I * W p.asIdeal := by
      have he : (∃ v ∈ V, I * p.asIdeal ≤ v.asIdeal) ↔ ∃ v ∈ V, I ≤ v.asIdeal := by
        constructor
        · rintro ⟨v, hv, h⟩
          have hprime := Ideal.prime_of_isPrime v.ne_bot v.isPrime
          have hd : v.asIdeal ∣ I * p.asIdeal := Ideal.dvd_iff_le.mpr h
          rcases hprime.dvd_or_dvd hd with hd | hd
          · exact ⟨v, hv, Ideal.dvd_iff_le.mp hd⟩
          · have heq : v = p := HeightOneSpectrum.ext ((Ideal.IsMaximal.eq_of_le p.isMaximal (Ideal.IsMaximal.ne_top v.isMaximal) (Ideal.dvd_iff_le.mp hd)).symm)
            exact (hp (heq ▸ hv)).elim
        · rintro ⟨v, hv, h⟩
          exact ⟨v, hv, (Ideal.mul_le_left).trans h⟩
      simp only [G, he]
      split_ifs <;> simp [Wmul]
    let H : Ideal (𝓞 F) → ℂ := fun I => if I ≤ p.asIdeal then G I else 0
    have hH : HasSum H ((L * ∏ v ∈ V, (1 - W v.asIdeal)) * W p.asIdeal) := by
      have hi : Function.Injective (fun I : Ideal (𝓞 F) => I * p.asIdeal) := mul_left_injective₀ p.ne_bot
      apply (hi.hasSum_iff ?_).mp
      · have heq : H ∘ (fun I : Ideal (𝓞 F) => I * p.asIdeal) = fun I => G I * W p.asIdeal := by
          funext I
          simp [H, Function.comp_def, Ideal.mul_le_right, Gmul]
        rw [heq]
        exact ih.mul_right _
      · intro I hI
        have hn : ¬ I ≤ p.asIdeal := by
          intro h
          obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr h
          exact hI ⟨a, by simpa [mul_comm] using ha.symm⟩
        simp [H, hn]
    have hh := ih.sub hH
    have heq : (fun I => (if ∃ v ∈ V, I ≤ v.asIdeal then 0 else W I) - H I) =
        (fun I => if ∃ v ∈ insert p V, I ≤ v.asIdeal then 0 else W I) := by
      funext I
      by_cases hI : I ≤ p.asIdeal <;> by_cases hV : ∃ v ∈ V, I ≤ v.asIdeal <;>
        simp [H, G, hI, hV, Finset.exists_mem_insert]
    rw [heq] at hh
    convert hh using 1
    rw [Finset.prod_insert hp]
    ring

theorem deleted_primitive_L_euler_identity
    (F : Type) [Field F] [NumberField F]
    (ω : PrimitiveFrequencyCharacter F)
    (D : Set (HeightOneSpectrum (𝓞 F))) (hD : D.Finite)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 F) =>
      deletedPrimitiveIdealCoefficient F ω D I * (Ideal.absNorm I : ℂ) ^ (-s)) ∧
    (∑' I : Ideal (𝓞 F),
      deletedPrimitiveIdealCoefficient F ω D I * (Ideal.absNorm I : ℂ) ^ (-s)) =
      (∑' I : Ideal (𝓞 F), ω.character I * (Ideal.absNorm I : ℂ) ^ (-s)) *
        finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal) s := by
  classical
  let W : Ideal (𝓞 F) → ℂ := fun I => ω.character I * (Ideal.absNorm I : ℂ) ^ (-s)
  have W0 : W ⊥ = 0 := by
    have h0 : ω.character ⊥ = 0 := (ω.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    simp [W, h0]
  have Wmul (a b : Ideal (𝓞 F)) : W (a * b) = W a * W b := by
    dsimp [W]
    rw [ω.character.map_mul', map_mul Ideal.absNorm, Nat.cast_mul]
    have hp : ((Ideal.absNorm a : ℂ) * (Ideal.absNorm b : ℂ)) ^ (-s) =
        (Ideal.absNorm a : ℂ) ^ (-s) * (Ideal.absNorm b : ℂ) ^ (-s) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm a) : (0 : ℝ) ≤ Ideal.absNorm a)
        (Nat.cast_nonneg (Ideal.absNorm b) : (0 : ℝ) ≤ Ideal.absNorm b) (-s)
    rw [hp]
    ring
  have hW := (heckeDirichlet_right_edge F s.re hs ω.conductor ω.conductor_ne_zero ω.character s le_rfl).1
  have hh := finite_prime_delete_hasSum F W W0 Wmul (∑' I, W I) hW.hasSum hD.toFinset
  have heq : (fun I => if ∃ v ∈ hD.toFinset, I ≤ v.asIdeal then 0 else W I) =
      (fun I => deletedPrimitiveIdealCoefficient F ω D I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
    funext I
    simp only [deletedPrimitiveIdealCoefficient, hD.mem_toFinset]
    split_ifs <;> simp [W]
  rw [heq] at hh
  have hmask : (∏ v ∈ hD.toFinset, (1 - W v.asIdeal)) =
      finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal) s := by
    letI := hD.fintype
    simp only [finiteEulerDeletionMask, finprod_eq_prod_of_fintype]
    rw [← Finset.prod_subtype hD.toFinset (fun v => hD.mem_toFinset)
      (fun v => finiteEulerLocalFactor F v (ω.character v.asIdeal) s)]
    rfl
  rw [hmask] at hh
  exact ⟨hh.summable, hh.tsum_eq⟩

theorem deleted_primitive_L_continuation
    (F : Type) [Field F] [NumberField F]
    (ω : PrimitiveFrequencyCharacter F)
    (D : Set (HeightOneSpectrum (𝓞 F))) (hD : D.Finite)
    (Ω : Set ℂ) (L : ℂ → ℂ) (hL : MeromorphicOn L Ω)
    (hseries : ∀ s : ℂ, 1 < s.re → HasSum
      (fun I : Ideal (𝓞 F) => ω.character I * (Ideal.absNorm I : ℂ) ^ (-s)) (L s)) :
    Differentiable ℂ (finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal)) ∧
    MeromorphicOn
      (fun s => L s * finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal) s) Ω ∧
    ∀ s : ℂ, 1 < s.re → HasSum
      (fun I : Ideal (𝓞 F) =>
        deletedPrimitiveIdealCoefficient F ω D I * (Ideal.absNorm I : ℂ) ^ (-s))
      (L s * finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal) s) := by
  classical
  haveI : Fintype D := hD.fintype
  have hfun : finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal) =
      fun s : ℂ => ∏ v : D, finiteEulerLocalFactor F v.val (ω.character v.val.asIdeal) s := by
    funext s; rw [finiteEulerDeletionMask, finprod_eq_prod_of_fintype]
  have hmaskdiff : Differentiable ℂ (finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal)) := by
    rw [hfun]
    have hd : Differentiable ℂ (∏ v ∈ (Finset.univ : Finset D),
        fun s : ℂ => finiteEulerLocalFactor F v.val (ω.character v.val.asIdeal) s) := by
      apply Differentiable.finsetProd
      intro v _
      have hc : (Ideal.absNorm v.val.asIdeal : ℂ) ≠ 0 := by
        have h2 : 2 ≤ Ideal.absNorm v.val.asIdeal := by
          have h0 : Ideal.absNorm v.val.asIdeal ≠ 0 := by
            intro h; rw [Ideal.absNorm_eq_zero_iff] at h; exact v.val.ne_bot h
          have h1 : Ideal.absNorm v.val.asIdeal ≠ 1 := by
            intro h; rw [Ideal.absNorm_eq_one_iff] at h
            exact (Ideal.IsMaximal.ne_top v.val.isMaximal) h
          omega
        exact_mod_cast (by omega : Ideal.absNorm v.val.asIdeal ≠ 0)
      have hdc : Differentiable ℂ (fun s : ℂ => (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl hc)
      have hfe : (fun s : ℂ => finiteEulerLocalFactor F v.val (ω.character v.val.asIdeal) s) =
          fun s : ℂ => 1 - ω.character v.val.asIdeal * (Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s) := by
        funext s; rfl
      rw [hfe]
      exact (differentiable_const (c := (1:ℂ))).sub
        ((differentiable_const (c := ω.character v.val.asIdeal)).mul hdc)
    have hd' : (∏ v ∈ (Finset.univ : Finset D),
        fun s : ℂ => finiteEulerLocalFactor F v.val (ω.character v.val.asIdeal) s) =
        (fun s : ℂ => ∏ v : D, finiteEulerLocalFactor F v.val (ω.character v.val.asIdeal) s) := by
      funext s; simp [Finset.prod_apply]
    rwa [hd'] at hd
  refine ⟨hmaskdiff, ?_, ?_⟩
  · have hmaskmero : MeromorphicOn
        (finiteEulerDeletionMask F D (fun v => ω.character v.asIdeal)) Ω :=
      fun x _ => (Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Filter.Eventually.of_forall (fun z => hmaskdiff z))).meromorphicAt
    exact hL.mul hmaskmero
  · intro s hs
    obtain ⟨hsum, htsum⟩ := deleted_primitive_L_euler_identity F ω D hD s hs
    have hLeq : (∑' I : Ideal (𝓞 F), ω.character I * (Ideal.absNorm I : ℂ) ^ (-s)) = L s :=
      (hseries s hs).tsum_eq
    rw [hLeq] at htsum
    rw [← htsum]
    exact hsum.hasSum

private theorem positive_representative (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (a : 𝓞 F) :
    ∃ b : 𝓞 F, b - a ∈ m ∧ ∀ φ : F →+* ℝ, 0 < φ (b : F) := by
  have hn : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm)
  have hb : ∃ B : ℝ, ∀ φ : F →+* ℝ, -φ (a : F) < B := by
    exact ⟨∑ φ : F →+* ℝ, |φ (a : F)| + 1, fun φ => by
      have ht := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg ((i : F →+* ℝ) (a : F))) (Finset.mem_univ φ)
      linarith [neg_le_abs (φ (a : F))]⟩
  obtain ⟨B, hB⟩ := hb
  obtain ⟨n, hnB⟩ := exists_nat_gt B
  let b : 𝓞 F := a + (n * Ideal.absNorm m : ℕ)
  have hp (φ : F →+* ℝ) : 0 < φ (b : F) := by
    have hN : (1 : ℝ) ≤ Ideal.absNorm m := by exact_mod_cast hn
    have hnb : (n : ℝ) ≤ (n : ℝ) * Ideal.absNorm m := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    change 0 < (φ.comp (algebraMap (𝓞 F) F)) (a + (n * Ideal.absNorm m : ℕ))
    rw [map_add, map_natCast]
    simp only [Nat.cast_mul, RingHom.comp_apply]
    linarith [hB φ]
  refine ⟨b, ?_, hp⟩
  have hh : ((n * Ideal.absNorm m : ℕ) : 𝓞 F) ∈ m := by
    simpa only [Nat.cast_mul] using m.mul_mem_left (n : 𝓞 F) m.absNorm_mem
  simpa [b] using hh
private theorem coprime_of_sub_one_mem {R : Type*} [CommRing R]
    (m : Ideal R) (a : R) (h : a - 1 ∈ m) : Ideal.span {a} ⊔ m = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have ha : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
  have hb : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right h
  simpa using (Ideal.span {a} ⊔ m).sub_mem ha hb

private theorem nonzero_of_sub_one_mem {R : Type*} [CommRing R]
    (m : Ideal R) (hm : m ≠ ⊤) (a : R) (h : a - 1 ∈ m) : a ≠ 0 := by
  intro ha
  subst a
  apply hm
  apply (Ideal.eq_top_iff_one _).mpr
  simpa using m.neg_mem h

private theorem ray_congruent_positive
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hmt : m ≠ ⊤) (χ : RayClassCharacter F m)
    (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpa : ∀ φ : F →+* ℝ, 0 < φ (a : F))
    (hpb : ∀ φ : F →+* ℝ, 0 < φ (b : F))
    (hcop : Ideal.span {a} ⊔ m = ⊤) (hab : a - b ∈ m) :
    χ (Ideal.span {a}) = χ (Ideal.span {b}) := by
  have hone : (1 : 𝓞 F) ∈ Ideal.span {a} ⊔ m := by rw [hcop]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hone
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have hac : a * c - 1 ∈ m := by
    have heq : a * c - 1 = -y := by linear_combination hxy
    rw [heq]
    exact m.neg_mem hy
  obtain ⟨d, hdc, hpd⟩ := positive_representative F m hm c
  have had : a * d - 1 ∈ m := by
    have heq : a * d - 1 = (a * c - 1) + a * (d - c) := by ring
    rw [heq]; exact m.add_mem hac (m.mul_mem_left a hdc)
  have hbd : b * d - 1 ∈ m := by
    have heq : b * d - 1 = (a * d - 1) - (a - b) * d := by ring
    rw [heq]; exact m.sub_mem had (m.mul_mem_right d hab)
  have had0 := nonzero_of_sub_one_mem m hmt (a*d) had
  have hbd0 := nonzero_of_sub_one_mem m hmt (b*d) hbd
  have hca : χ (Ideal.span {a}) * χ (Ideal.span {d}) = 1 := by
    rw [← χ.map_mul', Ideal.span_singleton_mul_span_singleton]
    apply χ.map_span' (a*d) had0 had
    intro φ
    change 0 < (φ.comp (algebraMap (𝓞 F) F)) (a * d)
    rw [map_mul]
    exact mul_pos (hpa φ) (hpd φ)
  have hcb : χ (Ideal.span {b}) * χ (Ideal.span {d}) = 1 := by
    rw [← χ.map_mul', Ideal.span_singleton_mul_span_singleton]
    apply χ.map_span' (b*d) hbd0 hbd
    intro φ
    change 0 < (φ.comp (algebraMap (𝓞 F) F)) (b * d)
    rw [map_mul]
    exact mul_pos (hpb φ) (hpd φ)
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hca) (hca.trans hcb.symm)

theorem finite_mask_twist_conductor_le
    (F : Type) [Field F] [NumberField F]
    (η χ ψ : PrimitiveFrequencyCharacter F)
    (hTwist : IsPrimitiveFrequencyTwist F η χ ψ) :
    η.conductor * χ.conductor ≤ ψ.conductor := by
  by_cases hf : ψ.conductor = ⊤
  · simp [hf]
  by_contra hle
  have hlt : ψ.conductor < ψ.conductor ⊔ (η.conductor * χ.conductor) :=
    lt_of_le_of_ne le_sup_left (fun heq => hle (le_sup_right.trans_eq heq.symm))
  obtain ⟨a, ha, ham, hpos, hcop, hne⟩ := ψ.primitive _ hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ham
  obtain ⟨b, hby, hposb⟩ := positive_representative F
    (ψ.conductor * (η.conductor * χ.conductor))
    (mul_ne_zero ψ.conductor_ne_zero (mul_ne_zero η.conductor_ne_zero χ.conductor_ne_zero)) (1+y)
  have hab : a - b ∈ ψ.conductor := by
    have heq : a - b = x - (b - (1+y)) := by linear_combination -hxy
    rw [heq]; exact ψ.conductor.sub_mem hx (Ideal.mul_le_left hby)
  have hbm : b - 1 ∈ η.conductor * χ.conductor := by
    have heq : b - 1 = y + (b - (1+y)) := by ring
    rw [heq]; exact (η.conductor * χ.conductor).add_mem hy (Ideal.mul_le_right hby)
  have hbcop : Ideal.span {b} ⊔ ψ.conductor = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hba : a ∈ Ideal.span {b} ⊔ ψ.conductor := by
      have hb := Ideal.mem_sup_left (T := ψ.conductor) (Ideal.mem_span_singleton_self b)
      have hd := Ideal.mem_sup_right (S := Ideal.span {b}) hab
      simpa using (Ideal.span {b} ⊔ ψ.conductor).add_mem hb hd
    have hle' : Ideal.span {a} ⊔ ψ.conductor ≤ Ideal.span {b} ⊔ ψ.conductor :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hba) le_sup_right
    rw [hcop] at hle'
    exact hle' (by trivial)
  have hb0 : b ≠ 0 := by
    intro hb0
    simp [hb0] at hbcop
    exact hf hbcop
  have hcopm := coprime_of_sub_one_mem (η.conductor * χ.conductor) b hbm
  have hcopall : Ideal.span {b} ⊔ (η.conductor * χ.conductor * ψ.conductor) = ⊤ := by
    apply IsCoprime.sup_eq
    exact (Ideal.isCoprime_iff_sup_eq.mpr hcopm).mul_right
      (Ideal.isCoprime_iff_sup_eq.mpr hbcop)
  have hη : η.character (Ideal.span {b}) = 1 :=
    η.character.map_span' b hb0 (Ideal.mul_le_left hbm) hposb
  have hχ : χ.character (Ideal.span {b}) = 1 :=
    χ.character.map_span' b hb0 (Ideal.mul_le_right hbm) hposb
  have hψ := hTwist (Ideal.span {b}) (by simpa using hb0) hcopall
  have heq := ray_congruent_positive F ψ.conductor ψ.conductor_ne_zero hf ψ.character a b ha hb0 hpos hposb hcop hab
  apply hne
  rw [heq, hψ, hη, hχ, map_one, mul_one]

end

end DedekindZetaZeroFree.Detector

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrincipalResidueNonvanishing
section







namespace DedekindZetaZeroFree.PrincipalMellinComparison

open scoped NumberField Topology
open Filter ExteriorIdealEuler

private theorem full_sum_eq_zeta
    (F : Type) [Field F] [NumberField F] (s : ℂ) (hs : 1 < s.re) :
    (∑' I : ExteriorIdeal (⊤ : Ideal (𝓞 F)), summand (fun _ => 1) s I) =
      NumberField.dedekindZeta F s := by
  classical
  have hsum := (summable_norm_summand (fun _ : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => 1)
    (constant_one_isCoefficient _) s hs).of_norm
  have hg := hsum.hasSum.tsum_fiberwise (fun I => Ideal.absNorm I.val)
  have hf (n : ℕ) :
      (∑' I : {I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) // Ideal.absNorm I.val = n},
        summand (fun _ => 1) s I.val) =
      LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s n := by
    by_cases hn : n = 0
    · subst n
      have hnone : IsEmpty {I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) // Ideal.absNorm I.val = 0} :=
        ⟨fun I => I.val.property.1 (Ideal.absNorm_eq_zero_iff.mp I.property)⟩
      letI := hnone
      simp [LSeries.term]
    · let e : {I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) // Ideal.absNorm I.val = n} ≃
          {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
        { toFun := fun I => ⟨I.val.val, I.property⟩
          invFun := fun I => ⟨⟨I.val, by
            constructor
            · intro h
              apply hn
              simpa [h] using I.property.symm
            · simp⟩, I.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have ht (I : {I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) // Ideal.absNorm I.val = n}) :
          summand (fun _ => 1) s I.val = (n : ℂ) ^ (-s) := by
        simp [summand, I.property]
      simp_rw [ht]
      rw [tsum_const, nsmul_eq_mul, Nat.card_congr e, LSeries.term_of_ne_zero hn]
      simp [Complex.cpow_neg, div_eq_mul_inv]
  change HasSum (fun n => ∑' I : {I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) //
    Ideal.absNorm I.val = n}, summand (fun _ => 1) s I.val) _ at hg
  simpa only [hf, NumberField.dedekindZeta, LSeries] using hg.tsum_eq.symm

theorem principal_regularization_ne_zero
    (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : RayClassCharacter F m) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F m η) : P.R 1 ≠ 0 := by
  classical
  let Q := PrimeIndex (⊤ : Ideal (𝓞 F))
  let bad : Set Q := {p | p.val.val ⊔ m ≠ ⊤}
  have hbad_le (p : Q) (hp : p ∈ bad) : m ≤ p.val.val := by
    have hmax := (Ideal.isPrime_of_prime p.property).isMaximal p.val.property.1
    have heq := hmax.eq_of_le hp le_sup_left
    rw [heq]
    exact le_sup_right
  have hbad_fin : bad.Finite := by
    have hinj : Function.Injective (fun p : Q => p.val.val) := by
      intro p q h
      exact Subtype.ext (Subtype.ext h)
    apply ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) (Ideal.absNorm m)).preimage
      hinj.injOn).subset
    intro p hp
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm))
      (Ideal.absNorm_dvd_absNorm_of_le (hbad_le p hp))
  let B : Finset Q := hbad_fin.toFinset
  let e : ℂ → ℂ := fun s => ∏ p ∈ B, (1 - (Ideal.absNorm p.val.val : ℂ) ^ (-s))
  have hc : IsCoefficient (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => η I.val) := by
    have hc' := zeroMaskedRay_isCoefficient (cS := (⊤ : Ideal (𝓞 F))) m hm η ⊤
    have hf : zeroMaskedRayCoefficient (cS := (⊤ : Ideal (𝓞 F))) η ⊤ =
        (fun I => η I.val) := by
      funext I
      simp [zeroMaskedRayCoefficient]
    rw [hf] at hc'
    exact hc'
  have hseries (s : ℂ) (hs : 1 < s.re) :
      (∑' I : ExteriorIdeal (⊤ : Ideal (𝓞 F)), summand (fun I => η I.val) s I) = P.L s := by
    rw [show (∑' I : ExteriorIdeal (⊤ : Ideal (𝓞 F)), summand (fun I => η I.val) s I) =
      ∑' I : Ideal (𝓞 F), η I * (Ideal.absNorm I : ℂ) ^ (-s) from ?_]
    · exact (P.series s hs).tsum_eq
    · unfold summand ExteriorIdeal
      apply tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ ⊤ = ⊤})
        (f := fun I => η I * (Ideal.absNorm I : ℂ) ^ (-s))
      intro I hI
      constructor
      · intro h
        apply hI
        simp [h, (η.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
      · simp
  have heq (s : ℂ) (hs : 1 < s.re) : P.L s = NumberField.dedekindZeta F s * e s := by
    have hmprod := (exterior_ideal_euler (fun I : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => η I.val)
      hc s hs).2.2.2
    rw [hseries s hs] at hmprod
    have hzprod := (exterior_ideal_euler (fun _ : ExteriorIdeal (⊤ : Ideal (𝓞 F)) => 1)
      (constant_one_isCoefficient _) s hs).2.2.2
    rw [full_sum_eq_zeta F s hs] at hzprod
    let f : Q → ℂ := fun p => if p ∈ B then 1 - (Ideal.absNorm p.val.val : ℂ) ^ (-s) else 1
    have hf : HasProd f (e s) := by
      simpa [f, e] using (hasProd_prod_of_ne_finset_one (s := B)
        (f := f) (fun p hp => by simp [f, hp]))
    have hmul : (fun p : Q => (1 - primeTerm (fun I => η I.val) s p) * f p) =
        (fun p : Q => 1 - primeTerm (fun _ => 1) s p) := by
      funext p
      by_cases hp : p ∈ B
      · have hp' : p.val.val ⊔ m ≠ ⊤ := hbad_fin.mem_toFinset.mp hp
        have hzero := (η.eq_zero_iff' p.val.val).mpr (Or.inr hp')
        simp [primeTerm, summand, f, hp, hzero]
      · have hp' : p.val.val ⊔ m = ⊤ := by
          by_contra h
          exact hp (hbad_fin.mem_toFinset.mpr h)
        simp [primeTerm, summand, f, hp, hη _ p.val.property.1 hp']
    have hi := hmprod.mul hf
    rw [hmul] at hi
    have h := hi.unique hzprod
    have hn : P.L s ≠ 0 := by
      rw [← hseries s hs]
      exact (exterior_ideal_euler _ hc s hs).2.2.1
    have hzn : NumberField.dedekindZeta F s ≠ 0 := by
      rw [← full_sum_eq_zeta F s hs]
      exact (exterior_ideal_euler _ (constant_one_isCoefficient _) s hs).2.2.1
    field_simp at h
    linear_combination -h
  have hecont : Continuous e := by
    apply continuous_finsetProd
    intro p hp
    apply continuous_const.sub
    apply Continuous.const_cpow continuous_id.neg
    left
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr p.val.property.1)
  have hlim : Tendsto (fun x : ℝ => P.R (x : ℂ)) (𝓝[>] 1) (𝓝 (P.R 1)) := by
    have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h := (P.R_holo.continuousOn.continuousAt (ho.mem_nhds (by norm_num :
      (1 : ℂ) ∈ {s : ℂ | 0 < s.re}))).tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto
    simpa only [Function.comp_def, Complex.ofReal_one] using h.mono_left nhdsWithin_le_nhds
  have hr := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F).mul
    ((hecont.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hv : P.R 1 = (NumberField.dedekindZeta_residue F : ℂ) * e 1 := by
    apply tendsto_nhds_unique hlim
    simp only [Function.comp_def, Complex.ofReal_one] at hr
    apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [P.regularized _ (zero_lt_one.trans hx') (by
      intro h; rw [h] at hx'; norm_num at hx'), heq _ hx']
    ring
  rw [hv]
  apply mul_ne_zero
  · exact_mod_cast NumberField.dedekindZeta_residue_ne_zero F
  · apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hnorm : (1 : ℝ) < Ideal.absNorm p.val.val := by
      exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        (idealNorm_prime_ge_two p.val.val p.property)
    have hn : (Ideal.absNorm p.val.val : ℂ) ≠ 1 := by
      exact_mod_cast hnorm.ne'
    simp only [Complex.cpow_neg, Complex.cpow_one, sub_ne_zero]
    intro h
    apply hn
    have hh := congrArg Inv.inv h
    simpa using hh.symm

end DedekindZetaZeroFree.PrincipalMellinComparison

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaMellinModel
section






namespace DedekindZetaZeroFree.AbelianQuotient

theorem zeta_mixedThetaModel (K : Type) [Field K] [NumberField K] :
    ∃ P : WeakFEPair ℂ, P.k = 1 ∧
      ∀ s : ℂ, 1 < s.re →
        HasMellin (fun t : ℝ => P.f t - P.f₀) s
          (zetaGammaFactor K s * NumberField.dedekindZeta K s) := by
  refine ⟨Theta.mixedThetaPair K, Theta.mixedThetaPair_k K, ?_⟩
  intro s hs
  exact Theta.hasMellin_mixedThetaPair K hs

end DedekindZetaZeroFree.AbelianQuotient

end
