-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0571
public import DZ436.P0632
public import DZ436.P0599
public import DZ436.P0624
public import DZ436.P0572
public import DZ436.P0548
public import DZ436.P0638
public import DZ436.P0635
public import DZ436.P0519
public import DZ436.P0323

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.CompactFiniteness
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming quotientHom → quotientHom
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming archProjection → archProjection
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming finiteProjectionHom → finiteProjectionHom
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming tuple_factorization → tuple_factorization
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming archProjection_commutes_finite → archProjection_commutes_finite
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming local_arch_mem → local_arch_mem
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming archProjection_infinite → archProjection_infinite
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming archProjection_finite → archProjection_finite
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming finiteCompactSet → finiteCompactSet
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming finiteCompact_translate_range → finiteCompact_translate_range
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem actualRightWord_eq_adelic
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (f : Functions F ζ hζ) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w f =
      AdelicRightLieWords.actualRightWord F ζ hζ w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [KPContActualSphericalRightFieldIdentification.actualRightWord, AdelicRightLieWords.actualRightWord]
    rw [ih]
    rfl

 theorem smooth_of_hcHeckeSpan {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    {R : PrincipalMellin.ActualRecipe S η} {Q : MomentSources.AdmissibleFlatSources R}
    (T : MomentSources.Realization R Q) {u : MomentSources.Functions R} (hu : u ∈ MomentSources.hcHeckeSpan T) :
    Smooth F R.A.zeta12 R.A.primitive_zeta12 u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v,a,w,rfl⟩ := hu
    simpa only [actualRightWord_eq_adelic F R.A.zeta12 R.A.primitive_zeta12,
      _root_.DedekindZetaZeroFree.MomentSources.Realization.theta] using
      KPLiteralPeriod.NonzeroResidue.smooth_right_translate F R.A.zeta12 R.A.primitive_zeta12 _
        (SharedSource.actualRightWord_smooth _ (T.automorphic v).1 w) a
  | zero => exact ((FiniteWhittakerProjectors.FlatFiniteSum.zero F R.A.zeta12 R.A.primitive_zeta12 ⊥).property.1 0).1
  | add u v hu hv ih ih' => exact (SharedSource.nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12).add_mem ih ih'
  | smul c u hu ih => exact (SharedSource.nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12).smul_mem c ih

 theorem kfinite_of_complex_fixed (u : Functions F ζ hζ) (hs : Smooth F ζ hζ u)
    (hfix : ∀ w k g, u (g * KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k) = u g) :
    KFinite F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K u := by
  letI : IsTopologicalGroup (G F ζ hζ) := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let J : Subgroup (G F ζ hζ) := {
    carrier := {a | ∀ g, u (g*a) = u g}
    one_mem' := by simp
    mul_mem' := by intro a b ha hb g; rw [← mul_assoc,hb,ha]
    inv_mem' := by intro a ha g; have h := ha (g*a⁻¹); simpa using h.symm }
  have hJ : IsClosed (J : Set (G F ζ hζ)) := by
    change IsClosed {a | ∀ g, u (g*a) = u g}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro g
    exact isClosed_eq (hs.1.comp (continuous_const.mul continuous_id)) continuous_const
  have hlocal (w : InfinitePlace F) (x : PrincipalOfKP.archimedeanLocalCompact F ζ hζ w) :
      quotientHom F ζ hζ (KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl w) x.val) ∈ J := by
    have hle : PrincipalOfKP.archimedeanLocalCompact F ζ hζ w ≤
        J.comap ((quotientHom F ζ hζ).comp
          (RestrictedProduct.mulSingleMonoidHom (KPAdelicCoverRestrictedProduct.compact F ζ hζ) (Sum.inl w))) := by
      apply (Subgroup.closure_le _).mpr
      rintro a ⟨k,rfl⟩
      exact hfix w k
    exact hle x.property
  have harch (x : PrincipalOfKP.fullCompactPreimageMax F ζ hζ) :
      quotientHom F ζ hζ (archProjection F ζ hζ x.val) ∈ J := by
    rw [archProjection,map_list_prod,List.map_map]
    apply Subgroup.list_prod_mem
    rintro a ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
    exact hlocal w ⟨x.val (Sum.inl w),x.property (Sum.inl w)⟩
  let B := Set.range (fun b : finiteCompactSet F ζ hζ => rightAction F ζ hζ b.val.val u)
  have hB : B.Finite := finiteCompact_translate_range F ζ hζ u hs
  let T := Submodule.span ℂ B
  haveI : Module.Finite ℂ T := Module.Finite.of_fg (Submodule.fg_span hB)
  let W := Submodule.span ℂ (Set.range (fun k : (KPContFlatSourceRecipe.D F ζ hζ).K => rightAction F ζ hζ k.val u))
  have hWT : W ≤ T := by
    apply Submodule.span_le.mpr
    rintro v ⟨k,rfl⟩
    obtain ⟨x,hx,hxe⟩ := Subgroup.mem_map.mp k.property
    let a := quotientHom F ζ hζ (archProjection F ζ hζ x)
    let b := finiteProjectionHom F ζ hζ x
    have he : k.val = a * b.val := by
      change k.val = quotientHom F ζ hζ (archProjection F ζ hζ x) *
        quotientHom F ζ hζ _
      rw [← map_mul,← tuple_factorization]
      exact hxe.symm
    have hv : rightAction F ζ hζ k.val u = rightAction F ζ hζ b.val u := by
      ext g
      change u (g*k.val) = u (g*b.val)
      rw [he]
      change u (g * (quotientHom F ζ hζ (archProjection F ζ hζ x) * b.val)) = _
      rw [(archProjection_commutes_finite F ζ hζ x b).eq,← mul_assoc]
      exact harch ⟨x,hx⟩ _
    change rightAction F ζ hζ k.val u ∈ T
    rw [hv]
    exact Submodule.subset_span ⟨⟨b,⟨x,hx,rfl⟩⟩,rfl⟩
  haveI : Module.Finite ℂ W := Module.Finite.of_injective (Submodule.inclusion hWT) (Submodule.inclusion_injective _)
  refine ⟨W,inferInstance,Submodule.subset_span ⟨1,?_⟩,?_⟩
  · ext g; simp [rightAction]
  · intro k v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨l,rfl⟩ := hv; exact Submodule.subset_span ⟨k*l,by ext g; simp [rightAction,mul_assoc]⟩
    | zero => simpa using W.zero_mem
    | add u v hu hv ih ih' => simpa only [map_add] using W.add_mem ih ih'
    | smul c v hv ih => simpa only [map_smul] using W.smul_mem c ih

variable {F ζ hζ}
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
open MomentSources ThetaExpansion

 theorem normalized_tensor_complex_fixed {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (D : SphericalTransportData R A) (P : NormalizedSphericalTensor R A D) :
    ∀ w k g, tensorFunction R A.factorization D.tensor.stage P.entries
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) =
      tensorFunction R A.factorization D.tensor.stage P.entries g := by
  intro w k g
  rw [P.realization_exact]
  change P.scalar * D.tensor.value _ = P.scalar * D.tensor.value g
  rw [D.tensor.complex_compact]

 theorem normalized_tensor_flat_preimage {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (D : SphericalTransportData R A) (P : NormalizedSphericalTensor R A D) :
    ∃ (f : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
      (C : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 f),
      C.numerator 0 = tensorFunction R A.factorization D.tensor.stage P.entries := by
  have hm := A.factorization.core_same_residue
    (RestrictedTensorSimple.stageInclusion _ A.factorization.references A.factorization.bad D.tensor.stage
      (PiTensorProduct.tprod ℂ P.entries))
  have hs := smooth_of_hcHeckeSpan F A.realization hm.1
  exact hcHecke_kfinite_flat_preimage R A.realization _ hm.1 hs.1
    (kfinite_of_complex_fixed F R.A.zeta12 R.A.primitive_zeta12 _ hs (normalized_tensor_complex_fixed R A D P))

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Spherical.ExteriorInvariance
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPLiteralRaw
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

 theorem tensorFunction_exterior {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) (q : KPFinitePlace F)
    (hq : Sum.inr q ∉ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (ha : a ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    ∀ g, tensorFunction R D s x (g * finiteInjection R q a) = tensorFunction R D s x g := by
  have hqS : q ∉ R.A.Sf := by
    intro h
    exact hq (s.property ((D.bad_exact _).mpr (Or.inr ⟨q,rfl,h⟩)))
  let t : RestrictedTensorSimple.Level D.bad := ⟨insert (Sum.inr q) s.val,
    s.property.trans (Finset.subset_insert _ _)⟩
  have hst : s ≤ t := Finset.subset_insert _ _
  let y : ∀ p : t.val, actualLocal R D.finiteData p := fun p =>
    if h : p.val ∈ s.val then x ⟨p.val,h⟩ else D.references p.val
  have he : tensorFunction R D t y = tensorFunction R D s x := by
    unfold tensorFunction
    have hy' : PiTensorProduct.tprod ℂ y =
        RestrictedTensorSimple.transition _ D.references D.bad s t hst (PiTensorProduct.tprod ℂ x) := by
      simp only [RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure]
      congr 1
      funext p
      dsimp only [y]
      split_ifs <;> rfl
    rw [hy']
    change D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad t
      (RestrictedTensorSimple.transition _ D.references D.bad s t hst (PiTensorProduct.tprod ℂ x))) = _
    rw [RestrictedTensorSimple.stageInclusion, RestrictedTensorSimple.stageInclusion,
      Module.DirectLimit.of_f]
  have hqt : Sum.inr q ∈ t.val := Finset.mem_insert_self _ _
  have hy : y ⟨Sum.inr q,hqt⟩ = D.references (Sum.inr q) := by simp [y,hq]
  intro g
  rw [← he]
  have hi := D.finite_intertwining q a t hqt y g
  rw [hy,(D.spherical_reference q hqS).2 a ha] at hi
  have hup : Function.update y ⟨Sum.inr q,hqt⟩ (D.references (Sum.inr q)) = y := by
    rw [← hy,Function.update_eq_self]
  rw [hup] at hi
  exact hi.symm

 theorem normalized_tensor_exterior {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (D : ThetaExpansion.SphericalTransportData R A)
    (P : ThetaExpansion.NormalizedSphericalTensor R A D) :
    ExteriorFixed R (tensorFunction R A.factorization D.tensor.stage P.entries) := by
  intro q hq a ha
  apply tensorFunction_exterior R A.factorization D.tensor.stage P.entries q _ a ha
  rw [D.tensor.stage_exact]
  intro h
  rcases (A.factorization.bad_exact _).mp h with ⟨w,h⟩ | ⟨p,h,hp⟩
  · cases h
  · cases h; exact hq hp

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.CompactTranslation
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

 theorem canonical_compact_translate
    (f : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K)
    (C : FlatScalarResidue F ζ hζ f)
    (hf : ∀ s g, f.val s g = scalarWeight F ζ hζ s (f.val 0) g)
    (a : (KPContFlatSourceRecipe.D F ζ hζ).K) :
    ∃ (v : Flat F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K)
      (Cv : FlatScalarResidue F ζ hζ v),
      (∀ s g, v.val s g = scalarWeight F ζ hζ s (v.val 0) g) ∧
      v.val 0 = rightAction F ζ hζ a.val (f.val 0) ∧
      Cv.numerator 0 = rightAction F ζ hζ a.val (C.numerator 0) := by
  let u := rightAction F ζ hζ a.val (f.val 0)
  have hu : Induced F ζ hζ 0 u := by
    refine ⟨KPLiteralPeriod.NonzeroResidue.smooth_right_translate F ζ hζ _ (f.property.1 0).1 a.val,?_⟩
    intro r x g
    change f.val 0 (_ * a.val) = _ * f.val 0 (g*a.val)
    rw [mul_assoc,(f.property.1 0).2]
  have hk : KFinite F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ).K u := by
    obtain ⟨W,hW,hfW,hs⟩ := f.property.2.2
    exact ⟨W,hW,hs a _ hfW,hs⟩
  obtain ⟨v,hv⟩ := scalar_reflatten F ζ hζ u hu hk
  have hv0 : v.val 0 = u := by ext g; simp [hv,scalarWeight]
  let Cv := Classical.choice (flatScalarResidue_nonempty F ζ hζ _
    (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ) v)
  refine ⟨v,Cv,?_,hv0,?_⟩
  · intro s g; rw [hv,hv0]
  · ext g
    have he (s : ℂ) (g : G F ζ hζ) : f.val s (g*a.val) = v.val s g := by
      rw [hf,hv]
      unfold scalarWeight u
      change Complex.exp _ * f.val 0 (g*a.val) = Complex.exp _ * f.val 0 (g*a.val)
      dsimp only [KPContFlatSourceRecipe.alpha]
      rw [KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ g a]
    have hh := flat_finite_residue
      (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ) C
      (Finset.univ : Finset Unit) (fun _ => v) (fun _ => Cv)
      (fun _ _ => 1) (fun _ _ => analyticOnNhd_const) a.val
      (by intro s g; simpa using he s g) g
    change Cv.numerator 0 g = C.numerator 0 (g*a.val)
    simpa using hh.symm

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ExteriorCompactSubgroup
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPLiteralRaw
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : T2Space (Group R) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).1
local instance : IsTopologicalGroup (Group R) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1

 def exteriorCompactGenerators : Subgroup (Group R) :=
  Subgroup.closure {a | ∃ (q : KPFinitePlace F), q ∉ R.A.Sf ∧
    ∃ b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q),
      b ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) ∧
      a = finiteInjection R q b}

 def exteriorCompact : Subgroup (Group R) := (exteriorCompactGenerators R).topologicalClosure

 theorem exteriorCompact_le_K : exteriorCompact R ≤
    (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K := by
  apply Subgroup.topologicalClosure_minimal
  · apply (Subgroup.closure_le _).mpr
    rintro a ⟨q,hq,b,hb,rfl⟩
    exact finiteInjection_compact_mem R q b hb
  · exact (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12).1.isClosed

 theorem exteriorCompact_le_finite : exteriorCompact R ≤
    KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 := by
  apply Subgroup.topologicalClosure_minimal
  · apply (Subgroup.closure_le _).mpr
    rintro a ⟨q,hq,b,hb,rfl⟩
    exact finiteInjection_mem_finitePart R q b
  · rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure]
    exact Subgroup.isClosed_topologicalClosure _

 theorem exteriorCompact_compact : IsCompact (exteriorCompact R : Set (Group R)) :=
  ((PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12).1).of_isClosed_subset
    (Subgroup.isClosed_topologicalClosure _) (exteriorCompact_le_K R)

 theorem finiteInjection_mem_exteriorCompact (q : KPFinitePlace F) (hq : q ∉ R.A.Sf)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (hb : b ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    finiteInjection R q b ∈ exteriorCompact R :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨q,hq,b,hb,rfl⟩)

 theorem exteriorCompact_fixed (u : Functions R) (hc : Continuous u) (hu : ExteriorFixed R u) :
    ∀ a : exteriorCompact R, rightAction F R.A.zeta12 R.A.primitive_zeta12 a.val u = u := by
  let J : Subgroup (Group R) := {
    carrier := {a | ∀ g, u (g*a) = u g}
    one_mem' := by simp
    mul_mem' := by intro a b ha hb g; rw [← mul_assoc,hb,ha]
    inv_mem' := by intro a ha g; have h := ha (g*a⁻¹); simpa using h.symm }
  have hJ : IsClosed (J : Set (Group R)) := by
    change IsClosed {a | ∀ g, u (g*a) = u g}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro g
    exact isClosed_eq (hc.comp (continuous_const.mul continuous_id)) continuous_const
  have hle : exteriorCompact R ≤ J := by
    apply Subgroup.topologicalClosure_minimal _ _ hJ
    apply (Subgroup.closure_le _).mpr
    rintro a ⟨q,hq,b,hb,rfl⟩
    exact hu q hq b hb
  intro a
  ext g
  exact hle a.property g

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.ExteriorAveraging
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPLiteralRaw SharedSource
open _root_.DedekindZetaZeroFree renaming finiteAverage_left → finiteAverage_left
open _root_.DedekindZetaZeroFree renaming finiteAverage_constant → finiteAverage_constant
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : T2Space (Group R) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).1
local instance : IsTopologicalGroup (Group R) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1

 def exteriorSmoothAction : Representation ℂ (exteriorCompact R)
    (nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12) :=
  Representation.subrepresentation
    ((rightAction F R.A.zeta12 R.A.primitive_zeta12).comp (exteriorCompact R).subtype)
    (nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12)
    (by
      intro a f hf
      exact KPLiteralPeriod.NonzeroResidue.smooth_right_translate
        F R.A.zeta12 R.A.primitive_zeta12 f hf a.val)

 theorem exterior_flat_preimage
    (f : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
    (C : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 f)
    (hf : ∀ s g, f.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (f.val 0) g)
    (hC : ExteriorFixed R (C.numerator 0)) :
    ∃ (v : Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K)
      (Cv : FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 v),
      (∀ s g, v.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (v.val 0) g) ∧
      ExteriorFixed R (v.val 0) ∧ Cv.numerator 0 = C.numerator 0 := by
  let H := exteriorCompact R
  letI : CompactSpace H := isCompact_iff_compactSpace.mp (exteriorCompact_compact R)
  let U : CompactOpenLevel H := ⟨⊤,by simpa using (isCompact_univ : IsCompact (Set.univ : Set H))⟩
  let ρ := exteriorSmoothAction R
  let u : nativeSmoothSpace F R.A.zeta12 R.A.primitive_zeta12 := ⟨f.val 0,(f.property.1 0).1⟩
  obtain ⟨L,hL⟩ := (f.property.1 0).1.2.2
  let incl : U.toOpenSubgroup →* KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 :=
    ((H.subtype.comp U.toOpenSubgroup.subtype).codRestrict _ (fun a => exteriorCompact_le_finite R a.val.property))
  have hincl : Continuous incl := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (fun a : H => (a : Group R))).comp
      (continuous_subtype_val : Continuous (fun a : U.toOpenSubgroup => (a : H)))
  let J : OpenSubgroup U.toOpenSubgroup := L.toOpenSubgroup.comap incl hincl
  have hJ : ∀ a : J, ρ (a.val.val : H) u = u := by
    intro a
    apply Subtype.ext
    ext g
    exact hL g _ ⟨incl a.val,a.property,rfl⟩
  obtain ⟨ho,hn,hfix⟩ := compactOpen_stabilizer_core ρ U u J hJ
  let K : FiniteAveragingLevel ρ U u := ⟨J.toSubgroup.normalCore,ho,inferInstance,hn,hfix⟩
  letI := K.finite
  letI := K.isNormal
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
  let r : (U.toOpenSubgroup ⧸ K.subgroup) → U.toOpenSubgroup := Quotient.out
  let c : ℂ := (Nat.card (U.toOpenSubgroup ⧸ K.subgroup) : ℂ)⁻¹
  have hb (i : U.toOpenSubgroup ⧸ K.subgroup) := canonical_compact_translate F R.A.zeta12
    R.A.primitive_zeta12 f C hf ⟨(r i).val.val,exteriorCompact_le_K R (r i).val.property⟩
  choose b D hb hb0 hD using hb
  let v := FiniteWhittakerProjectors.FlatFiniteSum.sum F R.A.zeta12 R.A.primitive_zeta12 Finset.univ (fun _ => c) b
  let Cv := Classical.choice (flatScalarResidue_nonempty F R.A.zeta12 R.A.primitive_zeta12 _
    (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12) v)
  have hv (s) (g) : v.val s g = ∑ i, c * (b i).val s g := FiniteWhittakerProjectors.FlatFiniteSum.sum_val _ _ _ _ _ _ _ _
  have hv0 : v.val 0 = (finiteQuotientAverage ρ U K.subgroup r u).val := by
    ext g
    rw [hv]
    simp_rw [hb0]
    unfold finiteQuotientAverage
    simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  refine ⟨v,Cv,?_,?_,?_⟩
  · intro s g
    rw [hv]
    simp_rw [hb]
    simp only [scalarWeight]
    rw [hv,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · intro q hq a ha g
    have h := finiteAverage_left ρ U u K r (fun i => Quotient.out_eq i)
      ⟨⟨finiteInjection R q a,finiteInjection_mem_exteriorCompact R q hq a ha⟩,by trivial⟩
    have hh := congrArg (fun z => z.val g) h
    change (finiteQuotientAverage ρ U K.subgroup r u).val (g * finiteInjection R q a) =
      (finiteQuotientAverage ρ U K.subgroup r u).val g at hh
    rw [← hv0] at hh
    exact hh
  · ext g
    rw [flat_sum_residue (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12)
      Finset.univ (fun _ => c) b Cv D]
    have hfixC := exteriorCompact_fixed R (C.numerator 0)
      (flatScalarResidue_smooth F R.A.zeta12 R.A.primitive_zeta12
        (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12) f C).1 hC
    simp_rw [hD,hfixC]
    simp only [Finset.sum_const,Finset.card_univ]
    rw [← Nat.card_eq_fintype_card]
    have hn' : (Nat.card (U.toOpenSubgroup ⧸ K.subgroup) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    change _ • (c * C.numerator 0 g) = _
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    dsimp [c]
    simp [smul_eq_mul,← mul_assoc,hn']

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Spherical.FlatSources
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPLiteralRaw
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

 theorem normalized_spherical_flat_sources {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
    (D : ThetaExpansion.SphericalTransportData R A)
    (P : ThetaExpansion.NormalizedSphericalTensor R A D) :
    ∃ Q : AdmissibleFlatSources R, Q.dq = A.sources.dq ∧
      ∃ C : ∀ v, FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (Q.flat v),
        (∀ v, (C v).numerator 0 = tensorFunction R A.factorization D.tensor.stage P.entries) ∧
        (∀ v, (Q.flat v).val 0 ≠ 0) ∧
        (∀ v, (C v).numerator 0 ≠ 0) ∧
        (∀ v, fourier R Q.dq ((C v).numerator 0) 1 ≠ 0) := by
  have hK := PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F R.A.zeta12 R.A.primitive_zeta12
  obtain ⟨f,C,hC⟩ := normalized_tensor_flat_preimage R A D P
  obtain ⟨f',C',hf',hC'⟩ := canonical_flat_residue F R.A.zeta12 R.A.primitive_zeta12 hK f C
  have hf'0 : f'.val 0 = f.val 0 := by ext g; simp [hf']
  have hflat' (s) (g) : f'.val s g = scalarWeight F R.A.zeta12 R.A.primitive_zeta12 s (f'.val 0) g := by
    rw [hf'0,hf']; rfl
  have hext' : ExteriorFixed R (C'.numerator 0) := by
    have he : C'.numerator 0 = tensorFunction R A.factorization D.tensor.stage P.entries :=
      (funext hC').trans hC
    rw [he]
    exact normalized_tensor_exterior R A D P
  obtain ⟨z,Cz,hz,hext,hCz⟩ := exterior_flat_preimage R f' C' hflat' hext'
  have hp : Cz.numerator 0 = tensorFunction R A.factorization D.tensor.stage P.entries :=
    hCz.trans ((funext hC').trans hC)
  letI := A.sources.finite_companions
  let w : R.A.UnitQuotient → Flat F R.A.zeta12 R.A.primitive_zeta12
      (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K := fun _ => z
  obtain ⟨V,hV⟩ := FiniteWhittakerProjectors.canonical_family_level R w (fun _ => hz)
  let Q : AdmissibleFlatSources R := {
    K := (KPContFlatSourceRecipe.D F R.A.zeta12 R.A.primitive_zeta12).K
    iwasawa := hK
    flat := w
    finite_companions := A.sources.finite_companions
    level := V
    common_level := hV
    ordinary := fun _ s ε g => ThetaExpansion.induced_ordinary_central_covariance R s _ (z.property.1 s) ε g
    exterior_spherical := ?_
    dq := A.sources.dq
    quotientHaar := A.sources.quotientHaar
    probability := A.sources.probability }
  · refine ⟨Q,rfl,(fun _ => Cz),(fun _ => hp),?_,?_,?_⟩
    · intro v
      exact Cz.zero_section_ne_zero hK (hp ▸ P.realization_nonzero)
    · intro v
      exact hp ▸ P.realization_nonzero
    · intro v
      change fourier R A.sources.dq (Cz.numerator 0) 1 ≠ 0
      rw [hp]
      exact P.period_nonzero
  · intro v s q hq a ha g
    change z.val s (g * finiteInjection R q a) = z.val s g
    rw [hz,hz]
    unfold scalarWeight
    rw [hext q hq a ha]
    have hα := KPContFlatFullProductIwasawa.alpha_mul_compact F R.A.zeta12 R.A.primitive_zeta12 g
      ⟨finiteInjection R q a,finiteInjection_compact_mem R q a ha⟩
    change KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 (g * finiteInjection R q a) =
      KPContFlatSourceRecipe.alpha F R.A.zeta12 R.A.primitive_zeta12 g at hα
    rw [hα]

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.SphericalTensor.FlatPreimages
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory RootDerivatives
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure SphericalFlatPreimages (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N) (D : SphericalTransportData R A)
    (P : NormalizedSphericalTensor R A D) where
  sources : AdmissibleFlatSources R
  dq_exact : sources.dq = A.sources.dq
  residue : ∀ v, FlatScalarResidue F R.A.zeta12 R.A.primitive_zeta12 (sources.flat v)
  residue_exact : ∀ v, (residue v).numerator 0 =
    tensorFunction R A.factorization D.tensor.stage P.entries
  source_nonzero : ∀ v, (sources.flat v).val 0 ≠ 0
  residue_nonzero : ∀ v, (residue v).numerator 0 ≠ 0
  period_nonzero : ∀ v, fourier R sources.dq ((residue v).numerator 0) 1 ≠ 0

theorem sphericalFlatPreimages_nonempty
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (A : JointExteriorCoefficientSources R N) (D : SphericalTransportData R A)
    (P : NormalizedSphericalTensor R A D) :
    Nonempty (SphericalFlatPreimages R A D P) := by
  obtain ⟨Q,hQ,C,hC,hf,hne,hper⟩ := normalized_spherical_flat_sources R A D P
  exact ⟨{
    sources := Q
    dq_exact := hQ
    residue := C
    residue_exact := hC
    source_nonzero := hf
    residue_nonzero := hne
    period_nonzero := hper }⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.SphericalRealizationAndCommonGerms
section







noncomputable section
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory RootDerivatives
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem spherical_word_smul
    (R : PrincipalMellin.ActualRecipe S η) (c : ℂ) (f : Functions R)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w (c • f) =
      c • KPContActualSphericalRightFieldIdentification.actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [KPContActualSphericalRightFieldIdentification.actualRightWord, ih]
    funext g
    simp only [KPContActualSphericalRightFieldIdentification.actualRight, Pi.smul_apply, smul_eq_mul]
    exact deriv_const_mul_field c

theorem normalized_spherical_factorization_exists
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (A : JointExteriorCoefficientSources R N) (D : SphericalTransportData R A)
    (P : NormalizedSphericalTensor R A D) (L : SphericalFlatPreimages R A D P)
    (hNative : SourceNativeLie R A.factorization) :
    ∃ B : JointExteriorCoefficientSources R N, SourceNativeLie R B.factorization ∧ B.sources.dq = A.sources.dq ∧
      (∀ v, B.realization.theta v = tensorFunction R A.factorization D.tensor.stage P.entries) ∧
      (∀ v, (B.sources.flat v).val 0 ≠ 0) ∧
      (∀ v, B.realization.theta v ≠ 0) ∧
      (∀ v, fourier R B.sources.dq (B.realization.theta v) 1 ≠ 0) := by
  let B5 : JointRootAlignedSources R N := ⟨A.aligned, N, rfl, L.sources⟩
  obtain ⟨C, ⟨H⟩⟩ := selected_scalar_source_exists  R B5
  choose G hG using fun v => selected_source_smooth_germ_of_scalar_germ  R B5 C v (H v)
  let T := EisensteinSmoothGerms.assemble C G
  have hpin (v) : T.theta v = tensorFunction R A.factorization D.tensor.stage P.entries :=
    (funext (fun g => FlatScalarResidue.value_unique (realizationScalarResidue T v) (L.residue v) g)).trans
      (L.residue_exact v)
  have hscaled : T.theta 1 = P.scalar • D.tensor.value := (hpin 1).trans P.realization_exact
  have hspan : sphericalHCSpan R D.tensor.value ≤ hcHeckeSpan T := by
    apply Submodule.span_le.mpr
    rintro f ⟨a, w, rfl⟩
    have hm : KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a
        (KPContActualSphericalRightFieldIdentification.actualRightWord
          F R.A.zeta12 R.A.primitive_zeta12 w (T.theta 1)) ∈ hcHeckeSpan T :=
      Submodule.subset_span ⟨1, a, w, by
        have h : KPContActualSphericalRightFieldIdentification.actualRightWord
            F R.A.zeta12 R.A.primitive_zeta12 w (T.theta 1) =
            AdelicRightLieWords.actualRightWord
              F R.A.zeta12 R.A.primitive_zeta12 w (T.theta 1) := by
          induction w with
          | nil => rfl
          | cons b w ih =>
            simp only [KPContActualSphericalRightFieldIdentification.actualRightWord,
              AdelicRightLieWords.actualRightWord]
            rw [ih]
            rfl
        rw [h]⟩
    rw [hscaled, spherical_word_smul, map_smul] at hm
    have hi := Submodule.smul_mem (hcHeckeSpan T) P.scalar⁻¹ hm
    exact (by simpa only [smul_smul, inv_mul_cancel₀ P.scalar_nonzero, one_smul] using hi :
      KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a
        (KPContActualSphericalRightFieldIdentification.actualRightWord
          F R.A.zeta12 R.A.primitive_zeta12 w D.tensor.value) ∈ hcHeckeSpan T)
  let core := RestrictedTensorSimple.stageInclusion _ A.factorization.references A.factorization.bad
    D.tensor.stage (PiTensorProduct.tprod ℂ P.entries)
  let E : SourceFactorization R L.sources T := {
    finiteData := A.factorization.finiteData
    references := A.factorization.references
    bad := A.factorization.bad
    bad_exact := A.factorization.bad_exact
    ell := A.factorization.ell
    reference_value := A.factorization.reference_value
    scalarSlot := A.factorization.scalarSlot
    coreMap := A.factorization.coreMap
    selected := fun _ => core
    selected_eq := fun v => (hpin v).symm
    selected_frozen_stage := fun _ => ⟨D.tensor.stage, P.entries, D.tensor.stage_exact, rfl⟩
    core_injective := A.factorization.core_injective
    core_same_residue := fun x => ⟨hspan (D.core_generated x), (A.factorization.core_same_residue x).2⟩
    finite_intertwining := A.factorization.finite_intertwining
    complex_intertwining := A.factorization.complex_intertwining
    product_integrable := by rw [L.dq_exact]; exact A.factorization.product_integrable
    product_exact := by rw [L.dq_exact]; exact A.factorization.product_exact
    spherical_reference := A.factorization.spherical_reference
    detected_tensor := by rw [L.dq_exact]; exact A.factorization.detected_tensor
    period_integrable := fun v g => FourierContinuation.theta_period_integrable T v g
    detected := ⟨1, by rw [L.dq_exact, hpin]; exact P.period_nonzero⟩ }
  let B : JointExteriorCoefficientSources R N := {
    toJointRootAlignedSources := B5
    realization := T
    factorization := E
    localHaarTransport := ?_
    exterior := ⟨A.exterior.rational_exact, A.exterior.crt_product, A.exterior.local_exact⟩ }
  · refine ⟨B, hNative, L.dq_exact, hpin, L.source_nonzero, ?_, ?_⟩
    · intro v
      rw [hpin]
      exact P.realization_nonzero
    · intro v
      rw [L.dq_exact, hpin]
      exact P.period_nonzero
  · intro q
    change N.finiteHaar q = ENNReal.ofReal (PoissonS.integerVolume F q) •
      (A.factorization.finiteData q).haar
    exact (congrArg (fun M : TraceHaarTransport R => M.finiteHaar q) A.transport_exact).symm.trans
      (A.localHaarTransport q)

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SphericalSeed
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
theorem spherical_seed_exists_of_transport

    (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (A : JointExteriorCoefficientSources R N)
    (D : SphericalTransportData R A)
    (hNative : RootDerivatives.SourceNativeLie R A.factorization) :
    ∃ B : FirstRootSphericalSeed R N, RootDerivatives.SourceNativeLie R B.base.factorization := by
  obtain ⟨P⟩ := normalizedSphericalTensor_nonempty R A D
  obtain ⟨L⟩ := sphericalFlatPreimages_nonempty  R A D P
  obtain ⟨B,hB,hdq,hpin,hsource,htheta,hperiod⟩ :=
    normalized_spherical_factorization_exists  R A D P L hNative
  let B' : FirstRootSphericalSeed R N := {
    base := B
    neighborhood := D.tensor.neighborhood
    open_neighborhood := D.tensor.open_neighborhood
    one_neighborhood := D.tensor.one_neighborhood
    spherical_near := by
      intro v y hy
      rw [hdq,hpin v]
      exact P.spherical_near y hy }
  exact ⟨B',hB⟩
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactRestrictionUpperRootPeriods
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation
open MomentSources ThetaExpansion.ChamberPeriods
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem selected_upper_period_continuation_proved (C : JointForwardIdentitySources R N) :
    ∃ (U : Set ℂ) (r : ℝ) (I : R.A.UnitQuotient → ℂ → Group R → ℂ),
      IsOpen U ∧ IsConnected U ∧ U ⊆ KPContinuation.spectralDomain ∧
      {s : ℂ | (1 / 3 : ℝ) < s.re} ⊆ U ∧
      0 < r ∧ r ≤ C.realization.radius ∧ Metric.ball (0 : ℂ) r ⊆ U ∧
      (∀ v g, MeromorphicOn (fun s => I v s g) U) ∧
      (∀ v s, (1 / 3 : ℝ) < s.re → ∀ g,
        Integrable (fun q => KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
          C.sources.K (C.sources.flat v) s
          (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq ∧
        I v s g = chamberPeriod C v s g) ∧
      (∀ v s, s ∈ Metric.ball (0 : ℂ) r → s ≠ 0 → ∀ g,
        Integrable (fun q => C.realization.cleared v s
          (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq ∧
        clearedPeriod C v s g = s * I v s g) := by
  choose I hm hch hclear using native_period_exists C
  refine ⟨KPContinuation.spectralDomain, C.realization.radius, fun v s g => I v g s,
    KPContinuation.spectralDomain_isOpen, KPContinuation.spectralDomain_isConnected,
    Set.Subset.rfl, KPContinuation.convergenceHalfPlane_subset_spectralDomain,
    C.realization.radius_pos, le_rfl, C.realization.disc_domain, hm, ?_, ?_⟩
  · intro v s hs g
    exact ⟨selected_chamber_period_integrable C v s hs g, hch v g s hs⟩
  · intro v s hs hn g
    exact ⟨CompactPeriod.cleared_integrable C.realization v s hs g, hclear v g s hs hn⟩

end DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.UpperRootPeriods
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem selected_upper_period_continuation
    (C : JointForwardIdentitySources R N) :
    ∃ (U : Set ℂ) (r : ℝ) (I : R.A.UnitQuotient → ℂ → Group R → ℂ),
      IsOpen U ∧ IsConnected U ∧ U ⊆ KPContinuation.spectralDomain ∧
      {s : ℂ | (1 / 3 : ℝ) < s.re} ⊆ U ∧
      0 < r ∧ r ≤ C.realization.radius ∧ Metric.ball (0 : ℂ) r ⊆ U ∧
      (∀ v g, MeromorphicOn (fun s => I v s g) U) ∧
      (∀ v s, (1 / 3 : ℝ) < s.re → ∀ g,
        Integrable (fun q => KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
          C.sources.K (C.sources.flat v) s
          (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq ∧
        I v s g = chamberPeriod C v s g) ∧
      (∀ v s, s ∈ Metric.ball (0 : ℂ) r → s ≠ 0 → ∀ g,
        Integrable (fun q => C.realization.cleared v s
          (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq ∧
        clearedPeriod C v s g = s * I v s g) := by
  exact DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation.selected_upper_period_continuation_proved C

end DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.BruhatCellExpansion
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming standard_integrable → standard_integrable
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming literal_two_cells → literal_two_cells

def outgoing (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient) (s : ℂ) (g : Group R) : ℂ :=
  ∫ x : KPAdeles F, incoming C v s
    (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)
    ∂KPAdditiveHaar.adelicMeasure F

theorem chamber_norm_summable (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    Summable (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
      ‖incoming C v s (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out c) * g)‖) := by
  obtain ⟨b, hb, hbound⟩ := KPLiteralChamber.chamber_scalar_compact_majorants
    F R.A.zeta12 R.A.primitive_zeta12 C.sources.K C.sources.iwasawa (C.sources.flat v)
    {s} isCompact_singleton (by rintro t rfl; exact hs) {g} isCompact_singleton
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
  intro c
  exact hbound c s (Set.mem_singleton s) g (Set.mem_singleton g)

theorem outgoing_integrable (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    Integrable (fun x : KPAdeles F => incoming C v s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g))
      (KPAdditiveHaar.adelicMeasure F) :=
  standard_integrable F R.A.zeta12 R.A.primitive_zeta12 C.sources.K
    C.sources.iwasawa (C.sources.flat v) s hs g

theorem chamber_two_cells_identity (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    chamberPeriod C v s g = incoming C v s g + outgoing C v s g := by
  have hmass : C.sources.dq.real Set.univ = 1 := by
    simp [Measure.real, C.sources.probability]
  have h := literal_two_cells F R.A.zeta12 R.A.primitive_zeta12 C.sources.K
    C.sources.iwasawa C.sources.dq C.sources.quotientHaar (C.sources.flat v) s hs g
  rw [hmass, Complex.ofReal_one, one_mul] at h
  exact h

theorem chamber_upper_integrable (C : JointForwardIdentitySources R N) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    Integrable (fun q => KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
      C.sources.K (C.sources.flat v) s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out q) * g)) C.sources.dq :=
  DedekindZetaZeroFree.CompactPeriodAnalyticity.Chamber.upper_integrable F R.A.zeta12 R.A.primitive_zeta12
    C.sources.K C.sources.iwasawa (C.sources.flat v) C.sources.dq C.sources.quotientHaar s hs g

theorem selected_chamber_two_cells (C : JointForwardIdentitySources R N) :
    ∀ v s, (1 / 3 : ℝ) < s.re → ∀ g,
      Summable (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
        ‖incoming C v s (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12
          (Quotient.out c) * g)‖) ∧
      Integrable (fun q => KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        C.sources.K (C.sources.flat v) s
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) C.sources.dq ∧
      Integrable (fun x : KPAdeles F => incoming C v s
        (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
          KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g))
        (KPAdditiveHaar.adelicMeasure F) ∧
      chamberPeriod C v s g = incoming C v s g + outgoing C v s g := by
  intro v s hs g
  refine ⟨chamber_norm_summable C v s hs g, ?_,
    outgoing_integrable C v s hs g, chamber_two_cells_identity C v s hs g⟩
  exact chamber_upper_integrable C v s hs g

end DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.ComplexWeylIntegralWeight
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem selected_outgoing_weyl_weight (C : JointForwardIdentitySources R N)
    (v : R.A.UnitQuotient) (s : ℂ) (hs : (1 / 3 : ℝ) < s.re)
    (w : InfinitePlace F) (z : w.Completionˣ) (g : Group R)
    (hi : Integrable (fun x : KPAdeles F => incoming C v s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g))
      (KPAdditiveHaar.adelicMeasure F))
    (hia : Integrable (fun x : KPAdeles F => incoming C v s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * (archDiagonal w z * g)))
      (KPAdditiveHaar.adelicMeasure F)) :
    outgoing C v s (archDiagonal w z * g) = weylWeight w z s * outgoing C v s g := by
  exact DedekindZetaZeroFree.CompactPeriodAnalyticity.WeylIntegral.completion_weyl_integral_weight
    F R.A.zeta12 R.A.primitive_zeta12 C.sources.K (C.sources.flat v) s w z g hi hia

end DedekindZetaZeroFree.ThetaExpansion.ChamberPeriods

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.PositiveSheetSmoothing
section








set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def positiveProfile {Q : AdmissibleFlatSources R} (P : Packet R Q) (y : R.A.G) : ℝ :=
  (if ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p then 1 else 0) *
    ∏ w : InfinitePlace F, ‖(y.1 w : w.Completion)‖ ^ 2 *
      KThird (P.scale w * Real.sqrt (‖(y.1 w : w.Completion)‖ ^ 2))

lemma forwardProfile_branch {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) :
    P.forwardProfile v y = P.branch v y * (positiveProfile R P y : ℂ) := by
  by_cases hc : ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p
  · rw [Packet.forwardProfile, positiveProfile, if_pos hc, if_pos hc,
      P.branch_exact v y hc]
    push_cast
    simp only [one_mul, Finset.prod_mul_distrib]
    ring
  · rw [Packet.forwardProfile, positiveProfile, if_neg hc, if_neg hc]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero]

lemma cutoff_class_one {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (y : R.A.G) (hc : ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p) :
    QuotientGroup.mk' R.A.sixthPowers y = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  choose tf htf using fun p => P.cutoff_sixth p (y.2 p) (hc p)
  have hi (w : InfinitePlace F) : ∃ t : w.Completionˣ, t ^ 6 = y.1 w := by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e (y.1 w : w.Completion)) (by decide : 0 < 6)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide)] at hz
      exact (y.1 w).ne_zero (e.injective (hz.symm.trans (map_zero e).symm))
    refine ⟨Units.mk0 (e.symm z) (by simpa using hz0), ?_⟩
    apply Units.ext
    apply e.injective
    simpa using hz
  choose ti hti using hi
  refine ⟨(ti, tf), ?_⟩
  apply Prod.ext
  · funext w; exact hti w
  · funext p; exact htf p

lemma positive_uniform_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (x : PositiveAxis) :
    letI : MeasurableSpace R.A.G1 := borel _;
    Integrable (fun z : R.A.G1 => (positiveProfile R C.packet
      (z.val * R.A.radialSection x.val x.property) : ℂ)) R.probe.domain.measure := by
  letI : MeasurableSpace R.A.G1 := borel _
  exact Complex.ofRealCLM.integrable_comp (C.mellin.positive_sheet_integrable x)

lemma positive_sheet_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (x : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    Integrable (fun y : Sheet R.A x => (positiveProfile R C.packet y.val : ℂ))
      (sheetHaar R.A C.packet.v₀ C.transport.groupHaar x) := by
  letI := C.transport.groupHaar_isHaar
  have hu := (GaussianSmoothing.probeHaar_integrable _).mpr (positive_uniform_integrable R C x)
  have ht := (complex_integrable_uniform_iff R C.transport C.packet.v₀ x
    (fun y => (positiveProfile R C.packet y : ℂ))).mpr hu
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe]
  exact (sheetTranslation R.A C.packet.v₀ x).toMeasurableEquiv.measurableEmbedding.integrable_map_iff.mpr ht

lemma positive_sheet_integral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (x : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    (∫ y : Sheet R.A x, (positiveProfile R C.packet y.val : ℂ)
      ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar x) =
      (C.packet.positiveSheet x : ℂ) := by
  letI := C.transport.groupHaar_isHaar
  rw [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe,
    integral_map (sheetTranslation R.A C.packet.v₀ x).measurable.aemeasurable]
  · change (∫ z : R.A.G1, (positiveProfile R C.packet
        (normSection R.A C.packet.v₀ x * z.val) : ℂ) ∂GaussianSmoothing.probeHaar R) = _
    rw [complex_integral_uniform_eq R C.transport C.packet.v₀ x
      (fun y => (positiveProfile R C.packet y : ℂ))
      ((GaussianSmoothing.probeHaar_integrable _).mpr (positive_uniform_integrable R C x)),
      GaussianSmoothing.probeHaar_integral]
    letI : MeasurableSpace R.A.G1 := borel _
    change (∫ z : R.A.G1, (positiveProfile R C.packet
      (z.val * R.A.radialSection x.val x.property) : ℂ) ∂(R.probe.domain.measure)) = _
    rw [integral_complex_ofReal]
    rfl
  · have hm := (positive_sheet_integrable R C x).aestronglyMeasurable
    simpa only [sheetHaar, GaussianSmoothing.kernelHaar_eq_probe] using hm

def forwardSheetWord {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (x : Fˣ)
    (γ : ThetaReflectionData.rationalGamma R.A) (y : R.A.G) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then 1 else 0) *
    (P.branch v y)⁻¹ *
    (R.σ ((R.probe.correction.H
      (QuotientGroup.mk' R.A.sixthPowers (R.A.diagonal (γ.val * x)))
      (QuotientGroup.mk' R.A.sixthPowers y) : Fˣ) : F) ^ 2)⁻¹ *
    P.forwardProfile v (R.A.diagonal (γ.val * x) * y)

lemma forwardSheetWord_eq {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (x : Fˣ)
    (hx : ThetaReflectionData.rationalClass R.A x ∈ R.probe.correction.B)
    (γ : ThetaReflectionData.rationalGamma R.A) (y : R.A.G) :
    forwardSheetWord R P v x γ y = Characters.L R v x *
      (positiveProfile R P (R.A.diagonal (γ.val * x) * y) : ℂ) := by
  let z := R.A.diagonal (γ.val * x) * y
  let k : R.A.G →* R.A.V := QuotientGroup.mk' R.A.sixthPowers
  have hkγ : k (R.A.diagonal γ.val) = 1 := rational_gamma_class R γ
  have hkx : k (R.A.diagonal (γ.val * x)) = k (R.A.diagonal x) := by
    rw [map_mul R.A.diagonal, map_mul k, hkγ]
    exact one_mul (k (R.A.diagonal x))
  have hb : P.branch v z = Characters.L R v x * P.branch v y := by
    dsimp [z]
    rw [map_mul, map_mul R.A.diagonal, map_mul, packet_branch_gamma,
      one_mul, packet_branch_rational]
  by_cases hc : ∀ p : R.A.Sf, z.2 p ∈ P.cutoff p
  · have hkz : k z = 1 := cutoff_class_one R P z hc
    have hprod : k (R.A.diagonal x) * k y = 1 := by
      simpa only [z, map_mul k, hkx] using hkz
    have hy : k y ∈ R.probe.correction.B := by
      have heq : k y = (k (R.A.diagonal x))⁻¹ := by
        exact @eq_inv_of_mul_eq_one_right R.A.V _ _ _ hprod
      rw [heq]
      exact R.probe.correction.B.inv_mem hx
    have hh : R.probe.correction.H (k (R.A.diagonal (γ.val * x))) (k y) = 1 := by
      rw [hkx]
      exact R.probe.correction.B_complement.2.1 _ hx _ hy
    unfold forwardSheetWord
    rw [if_pos hy, one_mul, hh]
    simp only [Units.val_one, map_one, one_pow, inv_one, mul_one]
    rw [forwardProfile_branch, hb]
    change (P.branch v y)⁻¹ * ((Characters.L R v x * P.branch v y) * _) = _
    calc
      _ = Characters.L R v x * (((P.branch v y)⁻¹ * P.branch v y) *
        (positiveProfile R P (R.A.diagonal (γ.val * x) * y) : ℂ)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (packet_branch_ne_zero R P v y), one_mul]
  · have hf : P.forwardProfile v z = 0 := by
      simp only [Packet.forwardProfile, if_neg hc, zero_mul]
    have hp : positiveProfile R P z = 0 := by
      simp only [positiveProfile, if_neg hc, zero_mul]
    unfold forwardSheetWord
    change _ * P.forwardProfile v z = _
    rw [hf, hp, Complex.ofReal_zero, mul_zero, mul_zero]

theorem forward_sheet_orbit {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x : Fˣ)
    (hx : ThetaReflectionData.rationalClass R.A x ∈ R.probe.correction.B)
    (l : PositiveAxis) (Ω : Set (Sheet R.A l))
    (hΩ : letI := C.transport.groupHaar_isHaar;
      IsFundamentalDomain R.A.Gamma1 Ω (sheetHaar R.A C.packet.v₀ C.transport.groupHaar l)) :
    letI := C.transport.groupHaar_isHaar;
    Summable (fun γ : ThetaReflectionData.rationalGamma R.A => ∫ y in Ω,
      ‖forwardSheetWord R C.packet v x γ y.val‖
        ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar l) ∧
    (∑' γ : ThetaReflectionData.rationalGamma R.A, ∫ y in Ω,
      forwardSheetWord R C.packet v x γ y.val
        ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar l) =
      Characters.L R v x * (C.packet.positiveSheet (q R.A x * l) : ℂ) := by
  letI := C.transport.groupHaar_isHaar
  let f : R.A.G → ℂ := fun z => Characters.L R v x * (positiveProfile R C.packet z : ℂ)
  have hf : Integrable (fun y : Sheet R.A (q R.A x * l) => f y.val)
      (sheetHaar R.A C.packet.v₀ C.transport.groupHaar (q R.A x * l)) :=
    (positive_sheet_integrable R C _).const_mul _
  have he (γ : ThetaReflectionData.rationalGamma R.A) (y : Sheet R.A l) :
      forwardSheetWord R C.packet v x γ y.val =
        f ((gammaEquiv R γ).val.val * R.A.diagonal x * y.val) := by
    rw [forwardSheetWord_eq R C.packet v x hx, gammaEquiv_val, ← map_mul]
  have hi := integral_mul_unfold R.A C.packet.v₀ C.transport.groupHaar x l Ω hΩ f hf
  have ha := integral_mul_unfold R.A C.packet.v₀ C.transport.groupHaar x l Ω hΩ
    (fun y => (‖f y‖ : ℂ)) (Complex.ofRealCLM.integrable_comp hf.norm)
  have hn := ha.1.map Complex.reCLM Complex.reCLM.continuous
  simp only [integral_complex_ofReal, Function.comp_def, Complex.reCLM_apply,
    Complex.ofReal_re] at hn
  refine ⟨?_, ?_⟩
  · have h := hn.comp_injective (gammaEquiv R).injective
    simpa only [Function.comp_def, he] using h
  · simp_rw [he]
    have hsum := (gammaEquiv R).toEquiv.tsum_eq (fun γ : R.A.Gamma1 =>
      ∫ y in Ω, f (γ.val.val * R.A.diagonal x * y.val)
        ∂sheetHaar R.A C.packet.v₀ C.transport.groupHaar l)
    refine hsum.trans (hi.2.trans ?_)
    dsimp [f]
    rw [integral_const_mul, positive_sheet_integral]

theorem forward_sheet_smoothing {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (x : Fˣ) (Z : ℝ) (hZ : 0 < Z) :
    Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      (C.packet.positiveSheet (q R.A x * ⟨t.val / Z, div_pos t.property hZ⟩) : ℂ)) positiveHaar ∧
    (∫ t : PositiveAxis, C.packet.kernel t.val *
      (C.packet.positiveSheet (q R.A x * ⟨t.val / Z, div_pos t.property hZ⟩) : ℂ) ∂positiveHaar) =
      (thetaReflectionGaussian ((q R.A x).val / Z) : ℂ) := by
  let a : PositiveAxis := ⟨(q R.A x).val / Z, div_pos (q R.A x).property hZ⟩
  have he (t : PositiveAxis) :
      q R.A x * ⟨t.val / Z, div_pos t.property hZ⟩ =
        (⟨a.val * t.val, mul_pos a.property t.property⟩ : PositiveAxis) := by
    apply Subtype.ext
    change (q R.A x).val * (t.val / Z) = ((q R.A x).val / Z) * t.val
    ring
  simp_rw [he]
  exact ⟨C.mellin.smoothing_integrable a, C.mellin.smoothing a⟩

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.RankOneSlotPeriods
section









noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

lemma core_period_integrable
    (x : RestrictedTensorSimple.Core (actualLocal R D.finiteData) D.references D.bad)
    (g : Group R) :
    Integrable (fun q => D.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
      star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  exact FourierContinuation.sameResidue_period_integrable T (D.core_same_residue x) g

def corePeriod (g : Group R) :
    RestrictedTensorSimple.Core (actualLocal R D.finiteData) D.references D.bad →ₗ[ℂ] ℂ where
  toFun x := fourier R Q.dq (D.coreMap x) g
  map_add' x y := by
    simp only [map_add, MomentSources.fourier, Pi.add_apply, add_mul]
    exact integral_add (core_period_integrable R D x g) (core_period_integrable R D y g)
  map_smul' a x := by
    simp only [map_smul, MomentSources.fourier, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul a _

def finiteLift (p : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) : Group R :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a)

def slotPeriod (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (p : KPFinitePlace F) (hp : Sum.inr p ∈ s.val) (g : Group R) :
    actualLocal R D.finiteData (Sum.inr p) →ₗ[ℂ] ℂ :=
  (corePeriod R D g).comp
    ((RestrictedTensorSimple.stageInclusion _ D.references D.bad s).comp
      ((PiTensorProduct.tprod ℂ).toLinearMap x ⟨Sum.inr p, hp⟩))

lemma slotPeriod_finite_action (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j)
    (p : KPFinitePlace F) (hp : Sum.inr p ∈ s.val) (g : Group R)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (b : actualLocal R D.finiteData (Sum.inr p)) :
    slotPeriod R D s x p hp g
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
        (D.finiteData p).haar (D.finiteData p).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a) b) =
      slotPeriod R D s x p hp (g * finiteLift R p a) b := by
  let i : s.val := ⟨Sum.inr p, hp⟩
  let y := Function.update x i b
  have hu : Function.update x i
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
        (D.finiteData p).haar (D.finiteData p).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a) b) =
    Function.update y i
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
        (D.finiteData p).haar (D.finiteData p).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) a) (y i)) := by
    simp only [y, Function.update_self, Function.update_idem]
  change fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
    (PiTensorProduct.tprod ℂ (Function.update x i _)))) g = _
  rw [hu]
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with q
  rw [D.finite_intertwining, mul_assoc]
  rfl

lemma slotPeriod_root (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j)
    (p : KPFinitePlace F) (hp : Sum.inr p ∈ s.val) (g : Group R)
    (hg : ∀ t : p.adicCompletion F, Commute g
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localAdele F (Sum.inr p) t)))
    (t : p.adicCompletion F) (b : actualLocal R D.finiteData (Sum.inr p)) :
    slotPeriod R D s x p hp g
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
        (D.finiteData p).haar (D.finiteData p).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) t) b) =
      (ResidueTrace.localTraceCharacter p t : ℂ) * slotPeriod R D s x p hp g b := by
  let y := Function.update x ⟨Sum.inr p, hp⟩ b
  let core := RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ y)
  have ha := slotPeriod_finite_action R D s x p hp g
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) t) b
  change slotPeriod R D s x p hp g
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      p (D.finiteData p).inducing (D.finiteData p).inducing.polarization
      (D.finiteData p).haar (D.finiteData p).haar_integer
      (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) t) b) = _ at ha
  rw [ha]
  change fourier R Q.dq (D.coreMap core)
    (g * finiteLift R p (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) t)) = _
  rw [show finiteLift R p (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) t) =
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localAdele F (Sum.inr p) t) from
      ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R p t, (hg t).eq]
  letI := Q.quotientHaar
  rw [ExteriorWhittakerValues.StoredWhittaker.fourier_left_root R Q.dq (D.coreMap core)
    (ExteriorWhittakerValues.StoredWhittaker.core_rational_root R D core) _ g (core_period_integrable R D core g)]
  have htrace : adelicTraceQuotientCharacter F (QuotientAddGroup.mk
      (KPRationalAdelicSplitting.localAdele F (Sum.inr p) t)) = ResidueTrace.localTraceCharacter p t := by
    rw [CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter]
    exact (adelicTraceQuotientCharacter_mk F _).trans (adelicTraceCharacter_finite_single F p t)
  rw [htrace]
  rfl

lemma normalized_form_of_rank_le_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ (V →ₗ[ℂ] ℂ)) (hrank : Module.rank ℂ W ≤ 1)
    (L M : V →ₗ[ℂ] ℂ) (hL : L ∈ W) (hM : M ∈ W) (b : V) (hb : L b = 1) :
    M = (M b) • L := by
  letI : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  letI : Module.Finite ℂ W := Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.one_lt_aleph0)
  let l₀ : W := ⟨L, hL⟩
  have hl₀ : l₀ ≠ 0 := by
    intro he
    have hh := congrArg (fun l : W => l.val b) he
    change L b = 0 at hh
    rw [hb] at hh
    exact one_ne_zero hh
  letI : Nontrivial W := ⟨⟨l₀, 0, hl₀⟩⟩
  have hdim : Module.finrank ℂ W = 1 := le_antisymm
    (Module.finrank_le_of_rank_le (by simpa using hrank : Module.rank ℂ W ≤ (1 : ℕ)))
    (Module.finrank_pos (R := ℂ) (M := W))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hl₀ (⟨M, hM⟩ : W)
  have hc' : c • L = M := congrArg Subtype.val hc
  have hcv := LinearMap.congr_fun hc' b
  simp only [LinearMap.smul_apply, smul_eq_mul, hb, mul_one] at hcv
  rw [← hcv]
  exact hc'.symm

lemma slotPeriod_exterior (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j)
    (p : ThetaBranch.ExteriorPrime R.A) (hp : Sum.inr p.val ∈ s.val) (g : Group R)
    (hg : ∀ t : p.val.adicCompletion F, Commute g
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localAdele F (Sum.inr p.val) t))) :
    slotPeriod R D s x p.val hp g =
      (slotPeriod R D s x p.val hp g (D.references (Sum.inr p.val))) •
        D.ell (Sum.inr p.val) := by
  let ψ : AddChar (p.val.adicCompletion F) ℂ :=
    { toFun := fun t => (ResidueTrace.localTraceCharacter p.val t : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intros; simp [AddChar.map_add_eq_mul] }
  let χ : Multiplicative (p.val.adicCompletion F) →ₜ* ℂˣ :=
    { toFun := fun t => (ψ.val_isUnit t.toAdd).unit
      map_one' := by apply Units.ext; simp
      map_mul' := by intros; apply Units.ext; simp [ψ.map_add_eq_mul]
      continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
        (by
          change Continuous (fun t : Multiplicative (p.val.adicCompletion F) => ψ t.toAdd)
          exact (continuous_subtype_val.comp
            (ResidueTrace.continuous_localTraceCharacter p.val)).comp continuous_toAdd) }
  have hχ (t : Multiplicative (p.val.adicCompletion F)) :
      (χ t : ℂ) = (ResidueTrace.localTraceCharacter p.val t.toAdd : ℂ) :=
    (ψ.val_isUnit _).unit_spec
  have hχne : χ.toMonoidHom ≠ 1 := by
    intro he
    have hh : ∀ t : p.val.adicCompletion F, localFiniteCharacter F p.val (1 * t) = 1 := by
      intro t
      have ht := congrArg (fun c : Multiplicative (p.val.adicCompletion F) →* ℂˣ =>
        (c (Multiplicative.ofAdd t) : ℂ)) he
      change (χ (Multiplicative.ofAdd t) : ℂ) = 1 at ht
      rw [hχ] at ht
      apply Subtype.ext
      rw [CodifferentResidueSieve.localTraceCharacter_eq_localFiniteCharacter] at ht
      simpa using ht
    exact one_ne_zero ((localFiniteCharacter_nondegenerate F p.val 1).mp hh)
  have h6 : IsUnit (6 : (ValuativeRel.valuation (p.val.adicCompletion F)).integer) :=
    (Valuation.integer.integers (ValuativeRel.valuation (p.val.adicCompletion F))).isUnit_iff_valuation_eq_one.mpr
      (by simpa only [map_ofNat] using ExteriorWhittakerValues.exterior_good_six p)
  have h3 : IsUnit (3 : (ValuativeRel.valuation (p.val.adicCompletion F)).integer) := by
    apply isUnit_of_mul_isUnit_right (x := (2 : (ValuativeRel.valuation (p.val.adicCompletion F)).integer))
    convert h6 using 1 <;> norm_num
  have ht3 : (3 : (ValuativeRel.valuation (p.val.adicCompletion F)).integer) ∉
      IsLocalRing.maximalIdeal (ValuativeRel.valuation (p.val.adicCompletion F)).integer := by
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h3
  let ρ := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    p.val (D.finiteData p.val).inducing (D.finiteData p.val).inducing.polarization
    (D.finiteData p.val).haar (D.finiteData p.val).haar_integer
  let W := RootEquivariantMaps ρ (KPLocalJacquetImage.root (D.finiteData p.val).inducing.borel)
    χ.toMonoidHom ℂ
  have hn (t : Multiplicative (p.val.adicCompletion F)) :
      KPLocalJacquetImage.root (D.finiteData p.val).inducing.borel t =
        KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) t.toAdd :=
    ((D.finiteData p.val).inducing.openCell (D.finiteData p.val).inducing.polarization).upper_eq t.toAdd
  have hl : D.ell (Sum.inr p.val) ∈ W := by
    intro t b
    change D.ell (Sum.inr p.val) (ρ (KPLocalJacquetImage.root (D.finiteData p.val).inducing.borel t) b) =
      (χ t : ℂ) * D.ell (Sum.inr p.val) b
    rw [hn, hχ]
    exact ExteriorWhittakerValues.StoredWhittaker.ell_finite_root R D p.val t.toAdd b
  have hs : slotPeriod R D s x p.val hp g ∈ W := by
    intro t b
    change slotPeriod R D s x p.val hp g
      (ρ (KPLocalJacquetImage.root (D.finiteData p.val).inducing.borel t) b) =
        (χ t : ℂ) * slotPeriod R D s x p.val hp g b
    rw [hn, hχ]
    exact slotPeriod_root R D s x p.val hp g hg t.toAdd b
  have hrank : Module.rank ℂ W ≤ 1 := ExteriorWhittakerValues.ActualWhittaker.rank_le_one F
    R.A.zeta12 R.A.primitive_zeta12 p.val (D.finiteData p.val).inducing
    (D.finiteData p.val).inducing.polarization (D.finiteData p.val).haar
    (D.finiteData p.val).haar_integer ht3 χ hχne
  have hval : D.ell (Sum.inr p.val) (D.references (Sum.inr p.val)) = 1 := by
    apply D.reference_value
    intro hbad
    rcases (D.bad_exact _).mp hbad with ⟨w, hw⟩ | ⟨q, hq, hqS⟩
    · cases hw
    · exact p.property (Sum.inr.inj hq ▸ hqS)
  exact normalized_form_of_rank_le_one W hrank _ _ hl hs _ hval

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorCompactInvariance
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

abbrev rawToGroup : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 →* Group R :=
  (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12).comp
    (amalgamation F R.A.zeta12 R.A.primitive_zeta12)

lemma raw_commute_single (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (p : KPHilbert.Place F) (hp : a p = 1)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) :
    Commute a (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 p b) := by
  apply RestrictedProduct.ext
  intro w
  by_cases hw : w = p
  · subst w
    simp [RestrictedProduct.mul_apply, hp, localToRestricted]
  · simp [RestrictedProduct.mul_apply, localToRestricted,
      RestrictedProduct.mulSingle_eq_of_ne, hw]

lemma group_commute_single (a : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (p : KPFinitePlace F) (hp : a (Sum.inr p) = 1)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p)) :
    Commute (rawToGroup R a) (finiteLift R p b) :=
  (raw_commute_single R a (Sum.inr p) hp b).map (rawToGroup R)

lemma diagonal_commute_exterior (y : R.A.G) (p : ThetaBranch.ExteriorPrime R.A)
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) :
    Commute (diagonal R y) (finiteLift R p.val b) := by
  apply group_commute_single R
    (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (MomentSources.localIdele R y)) p.val
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
    (Units.map (adeleEval F (Sum.inr p.val)) (MomentSources.localIdele R y)) = 1
  have he := DigitMasks.localIdele_exterior R y p.val p.property
  change Units.map (adeleEval F (Sum.inr p.val)).toMonoidHom (MomentSources.localIdele R y) = 1 at he
  exact (congrArg (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) he).trans
    (KPStandardLocalRootLifts.A_one F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))

lemma diagonal_commute_exterior_root (y : R.A.G) (p : ThetaBranch.ExteriorPrime R.A)
    (t : p.val.adicCompletion F) :
    Commute (diagonal R y) (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (KPRationalAdelicSplitting.localAdele F (Sum.inr p.val) t)) := by
  rw [← ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R p.val t]
  exact diagonal_commute_exterior R y p (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12
    (Sum.inr p.val) t)

lemma fourier_full_exterior {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (k : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (hk : ∀ w, k w ∈ DigitMasks.exteriorFactor R w) (g : Group R) :
    fourier R Q.dq (T.theta v) (g * rawToGroup R k) = fourier R Q.dq (T.theta v) g := by
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with q
  rw [← mul_assoc]
  exact congrArg (fun z : ℂ => z * star (adelicTraceQuotientCharacter F q : ℂ))
    (DigitMasks.theta_full_exterior R T v k hk _)

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorLiftExtraction
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)

lemma selected_exterior_stage (v : R.A.UnitQuotient) (p : ThetaBranch.ExteriorPrime R.A) :
    ∃ (s : RestrictedTensorSimple.Level D.bad)
      (x : ∀ j : s.val, actualLocal R D.finiteData j)
      (hp : Sum.inr p.val ∈ s.val),
      D.selected v = RestrictedTensorSimple.stageInclusion _ D.references D.bad s
        (PiTensorProduct.tprod ℂ x) ∧ x ⟨Sum.inr p.val, hp⟩ = D.references (Sum.inr p.val) := by
  obtain ⟨s, x, hs, hx⟩ := D.selected_frozen_stage v
  let t : RestrictedTensorSimple.Level D.bad :=
    ⟨insert (Sum.inr p.val) s.val, by rw [hs]; exact Finset.subset_insert _ _⟩
  have hst : s ≤ t := Finset.subset_insert _ _
  let y : ∀ j : t.val, actualLocal R D.finiteData j :=
    fun j => if h : (j : KPHilbert.Place F) ∈ s.val then x ⟨j, h⟩ else D.references j
  have hp : Sum.inr p.val ∈ t.val := Finset.mem_insert_self _ _
  refine ⟨t, y, hp, ?_, ?_⟩
  · rw [hx]
    have he : RestrictedTensorSimple.stageInclusion _ D.references D.bad t
      (RestrictedTensorSimple.insert _ D.references s.val t.val hst (PiTensorProduct.tprod ℂ x)) =
      RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x) :=
      Module.DirectLimit.of_f
    rw [RestrictedTensorSimple.insert_pure] at he
    refine he.symm.trans ?_
    congr 2
    funext j
    dsimp only [y]
    split_ifs <;> rfl
  · have hn : Sum.inr p.val ∉ s.val := by
      rw [hs, D.bad_exact]
      simp only [Sum.inr_ne_inl, false_and, exists_false, Sum.inr.injEq, false_or]
      rintro ⟨q, hq, hqS⟩
      subst q
      exact p.property hqS
    exact dif_neg hn

lemma fourier_forward_exterior_single (v : R.A.UnitQuotient)
    (p : ThetaBranch.ExteriorPrime R.A) (g : Group R)
    (hg : ∀ t : p.val.adicCompletion F, Commute g
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localAdele F (Sum.inr p.val) t)))
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) :
    fourier R Q.dq (T.theta v) (g * finiteLift R p.val a) =
      D.ell (Sum.inr p.val)
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          p.val (D.finiteData p.val).inducing (D.finiteData p.val).inducing.polarization
          (D.finiteData p.val).haar (D.finiteData p.val).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) a)
          (D.references (Sum.inr p.val))) * fourier R Q.dq (T.theta v) g := by
  obtain ⟨s, x, hp, hx, href⟩ := selected_exterior_stage R D v p
  rw [← D.selected_eq v, hx]
  let b := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    p.val (D.finiteData p.val).inducing (D.finiteData p.val).inducing.polarization
    (D.finiteData p.val).haar (D.finiteData p.val).haar_integer
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) a)
    (D.references (Sum.inr p.val))
  have he := slotPeriod_finite_action R D s x p.val hp g a (D.references (Sum.inr p.val))
  have hr := LinearMap.congr_fun (slotPeriod_exterior R D s x p hp g hg) b
  simp only [LinearMap.smul_apply, smul_eq_mul] at hr
  have hx' : Function.update x ⟨Sum.inr p.val, hp⟩ (D.references (Sum.inr p.val)) = x := by
    rw [← href, Function.update_eq_self]
  change fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
    (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr p.val, hp⟩ b)))) g =
    fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr p.val, hp⟩ (D.references (Sum.inr p.val))))))
      (g * finiteLift R p.val a) at he
  rw [hx'] at he
  change fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
    (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr p.val, hp⟩ b)))) g =
    fourier R Q.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr p.val, hp⟩ (D.references (Sum.inr p.val)))))) g *
        D.ell (Sum.inr p.val) b at hr
  rw [hx'] at hr
  exact he.symm.trans (hr.trans (mul_comm _ _))

lemma finiteLift_commute_distinct (p q : KPFinitePlace F) (hpq : p ≠ q)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (b : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    Commute (finiteLift R p a) (finiteLift R q b) := by
  have he : (KPAdelicCoverRestrictedProduct.localToRestricted F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr p) a) (Sum.inr q) = 1 := by
    change Pi.mulSingle (Sum.inr p) a (Sum.inr q) = 1
    exact Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne hpq.symm) a
  exact group_commute_single R _ q he b

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.ForwardMaskInversion
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma rationalValue_left_root {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (a : Fˣ) (g : Group R) (t : KPAdeles F) :
    OrbitFrequencies.rationalValue R C.realization v a
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 t * g) =
      (adelicTraceCharacter F (algebraMap F (KPAdeles F) (a : F) * t) : ℂ) *
        OrbitFrequencies.rationalValue R C.realization v a g := by
  let A := KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
    (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
  have hc := KPRationalAdelicSplitting.quotient_upper_diagonal F R.A.zeta12 R.A.primitive_zeta12
    (algebraMap F (KPAdeles F) (a : F) * t)
    (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)
  have he : (algebraMap F (KPAdeles F) (a : F) * t) *
      algebraMap F (KPAdeles F) (a⁻¹ : Fˣ) = t := by
    rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  change KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (algebraMap F (KPAdeles F) (a : F) * t) * A =
      A * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        ((algebraMap F (KPAdeles F) (a : F) * t) * algebraMap F (KPAdeles F) (a⁻¹ : Fˣ)) at hc
  rw [he] at hc
  rw [OrbitFrequencies.rationalValue_eq_fourier R C.realization, ← mul_assoc, ← hc, mul_assoc]
  letI := C.sources.quotientHaar
  rw [ExteriorWhittakerValues.StoredWhittaker.fourier_left_root R C.sources.dq (C.realization.theta v)
    (ExteriorWhittakerValues.StoredWhittaker.core_rational_root R C.factorization (C.factorization.selected v) |>
      fun h => by simpa only [C.factorization.selected_eq] using h) _ (A * g) (C.factorization.period_integrable v (A * g))]
  have hχ := adelicTraceQuotientCharacter_mk F (algebraMap F (KPAdeles F) (a : F) * t)
  refine congrArg₂ (fun z : Circle => fun c : ℂ => (z : ℂ) * c) hχ ?_
  exact (OrbitFrequencies.rationalValue_eq_fourier R C.realization v a g).symm

lemma diagonal_commute_digit_root (y : R.A.G) (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    Commute (diagonal R y)
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d)) := by
  unfold digitParameter
  have hsum : ∀ (s : Finset (ThetaDigitAverage.rowPrimes R.A m.val m.property))
      (f : (ThetaDigitAverage.rowPrimes R.A m.val m.property) → KPAdeles F),
      (∀ p ∈ s, Commute (diagonal R y)
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (f p))) →
      Commute (diagonal R y)
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (∑ p ∈ s, f p)) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      intro h
      simp only [Finset.sum_empty]
      have hz : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 0 = 1 :=
        (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
      rw [hz]
      exact Commute.one_right (diagonal R y)
    | @insert p s hp ih =>
      intro h
      rw [Finset.sum_insert hp, KPGlobalTorusFunctionData.N_add]
      exact (h p (Finset.mem_insert_self _ _)).mul_right
        (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))
  apply hsum
  intro p hp
  exact diagonal_commute_exterior_root R y
    ⟨p.val, ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1⟩ _

lemma forward_digit_average {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (i : ThetaExpansion.SignedExpansion.OrbitIndex R) (y : R.A.G) :
    (∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
      digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
        (signedArgument R m true y d)) =
    (∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
      digitWeight R m d * (adelicTraceCharacter F
        (algebraMap F (KPAdeles F) ((Quotient.out i.1) * i.2.val : Fˣ) * digitParameter R m d) : ℂ)) *
      orbitFrequencyValue R C.sources C.realization v i (diagonal R y) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hv (g : Group R) : orbitFrequencyValue R C.sources C.realization v i g =
      OrbitFrequencies.rationalValue R C.realization v ((Quotient.out i.1) * i.2.val) g := rfl
  rw [hv, signedArgument]
  simp only [Bool.true_eq, ↓reduceIte, one_mul]
  have hc := congrArg (fun g : Group R => OrbitFrequencies.rationalValue R C.realization v
    ((Quotient.out i.1) * i.2.val) g) (diagonal_commute_digit_root R y m d).eq
  have he := hc.trans (rationalValue_left_root R C v _ _ _)
  exact (congrArg (fun z : ℂ => digitWeight R m d * z) he).trans
    ((mul_assoc _ _ _).symm.trans (congrArg (fun z : ℂ =>
      (digitWeight R m d * (adelicTraceCharacter F
        (algebraMap F (KPAdeles F) ((Quotient.out i.1) * i.2.val : Fˣ) * digitParameter R m d) : ℂ)) * z)
      (hv _).symm))

lemma forward_digit_mask {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (i : ThetaExpansion.SignedExpansion.OrbitIndex R) (y : R.A.G)
    (ha : ∀ p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property,
      p.valuation F ((Quotient.out i.1) * i.2.val : Fˣ) ≤ 1) :
    (∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
      digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
        (signedArgument R m true y d)) =
    (∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
      let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
      sexticUnitPower (ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩)
        (ThetaDigitAverage.rowExponent R.A m.val p.val)
        (ThetaBranch.unitResidue p.val ((Quotient.out i.1) * i.2.val))) *
      orbitFrequencyValue R C.sources C.realization v i (diagonal R y) := by
  rw [forward_digit_average R C, C.descent.mask_frequency m _ ha]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorLiftProducts
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}
variable (D : SourceFactorization R Q T)
lemma commute_list_product {G : Type*} [Group G] (L : List G) (b : G)
    (h : ∀ a ∈ L, Commute a b) : Commute L.prod b := by
  induction L with
  | nil => exact Commute.one_left b
  | cons a L ih =>
      exact (h a (List.mem_cons_self)).mul_left
        (ih (fun c hc => h c (List.mem_cons_of_mem a hc)))
def exteriorLiftValue (p : ThetaBranch.ExteriorPrime R.A)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)) : ℂ :=
  D.ell (Sum.inr p.val)
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      p.val (D.finiteData p.val).inducing (D.finiteData p.val).inducing.polarization
      (D.finiteData p.val).haar (D.finiteData p.val).haar_integer
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) a)
      (D.references (Sum.inr p.val)))

lemma fourier_exterior_list (v : R.A.UnitQuotient)
    (L : List (ThetaBranch.ExteriorPrime R.A)) (hL : L.Nodup)
    (a : ∀ p : ThetaBranch.ExteriorPrime R.A,
      KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val))
    (g : Group R)
    (hg : ∀ p ∈ L, ∀ t : p.val.adicCompletion F, Commute g
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localAdele F (Sum.inr p.val) t))) :
    fourier R Q.dq (T.theta v) (g * (L.map (fun p => finiteLift R p.val (a p))).prod) =
      (L.map (fun p => exteriorLiftValue R D p (a p))).prod * fourier R Q.dq (T.theta v) g := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hn := List.nodup_cons.mp hL
    have hc : Commute (finiteLift R p.val (a p))
        (L.map (fun q => finiteLift R q.val (a q))).prod := by
      apply Commute.symm
      apply commute_list_product
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact finiteLift_commute_distinct R q.val p.val
        (by intro he; exact hn.1 ((Subtype.ext he) ▸ hq)) _ _
    have hr (t : p.val.adicCompletion F) :
        Commute (g * (L.map (fun q => finiteLift R q.val (a q))).prod)
          (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
            (KPRationalAdelicSplitting.localAdele F (Sum.inr p.val) t)) := by
      apply (hg p (List.mem_cons_self) t).mul_left
      change Commute (L.map (fun q => finiteLift R q.val (a q))).prod _
      rw [← ExteriorWhittakerValues.StoredWhittaker.finite_root_injection R p.val t]
      apply commute_list_product
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact finiteLift_commute_distinct R q.val p.val
        (by intro he; exact hn.1 ((Subtype.ext he) ▸ hq)) _ _
    simp only [List.map_cons, List.prod_cons]
    rw [hc.eq, ← mul_assoc, fourier_forward_exterior_single R D v p _ hr,
      ih hn.2 (fun q hq => hg q (List.mem_cons_of_mem _ hq))]
    exact (mul_assoc _ _ _).symm

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.CentralEquivariance
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma rawToGroup_local_center (w : KPHilbert.Place F) (e : rootsOfUnity 3 F) :
    rawToGroup R (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 w
      (KPLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12 w e)) =
      pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 e := by
  exact congrArg (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
    (localInjection_central F R.A.zeta12 R.A.primitive_zeta12 w e)

lemma fourier_center {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (e : rootsOfUnity 3 F) (g : Group R) :
    fourier R Q.dq (T.theta v) (pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 e * g) =
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12 e : ℂ) *
        fourier R Q.dq (T.theta v) g := by
  unfold MomentSources.fourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  have hc := Subgroup.mem_center_iff.mp
    (pglCentralInjection_central F R.A.zeta12 R.A.primitive_zeta12 ⟨e, rfl⟩)
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q))
  rw [← mul_assoc, hc, mul_assoc]
  exact (congrArg (fun z : ℂ => z * star (adelicTraceQuotientCharacter F q : ℂ))
    ((T.automorphic v).2.2 e _)).trans (mul_assoc _ _ _)

lemma rawToGroup_central_tuple (e : CentralTuples F) :
    rawToGroup R (centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 e) =
      pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 (centralProduct F e) := by
  let w := distinguishedPlace F
  let s : CentralTuples F := RestrictedProduct.mulSingle
    (fun _ => (⊥ : Subgroup (rootsOfUnity 3 F))) w (centralProduct F e)
  have hs : centralProduct F s = centralProduct F e := by
    change (∏ᶠ v, s v) = _
    rw [finprod_eq_single _ w]
    · exact RestrictedProduct.mulSingle_eq_same _ _ _
    · intro v hv
      exact RestrictedProduct.mulSingle_eq_of_ne _ _ hv
  have hker : e / s ∈ (centralProduct F).ker := by
    rw [MonoidHom.mem_ker, map_div, hs]
    exact div_self' _
  have hm : centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 e /
      centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 s ∈ KPAdelicCoverRestrictedProduct.M F R.A.zeta12 R.A.primitive_zeta12 := by
    rw [← map_div]
    exact ⟨e / s, hker, rfl⟩
  have he : amalgamation F R.A.zeta12 R.A.primitive_zeta12
      (centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 e) =
      amalgamation F R.A.zeta12 R.A.primitive_zeta12
        (centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 s) :=
    QuotientGroup.eq_iff_div_mem.mpr hm
  have ht : centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 s =
      localToRestricted F R.A.zeta12 R.A.primitive_zeta12 w
        (KPLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12 w (centralProduct F e)) := by
    apply RestrictedProduct.ext
    intro v
    by_cases hv : v = w
    · subst v
      simp [centralTupleMap, s, localToRestricted, RestrictedProduct.mulSingleMonoidHom]
    · simp [centralTupleMap, s, localToRestricted, RestrictedProduct.mulSingleMonoidHom,
        RestrictedProduct.mulSingle_eq_of_ne, hv]
  exact (congrArg (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12) he).trans
    ((congrArg (rawToGroup R) ht).trans (rawToGroup_local_center R w _))

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.DiagonalMultiplicationPeriods
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

 def sDefect (x y : R.A.G) : CentralTuples F :=
  ⟨fun w => match w with
    | .inl _ => 1
    | .inr p => if hp : p ∈ R.A.Sf then
        KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (.inr p) (x.2 ⟨p, hp⟩) (y.2 ⟨p, hp⟩) ^ 2
      else 1,
    by
      rw [Filter.eventually_cofinite]
      apply Set.Finite.subset (R.A.Sf.finite_toSet.image Sum.inr)
      intro w hw
      cases w with
      | inl w => exact False.elim (hw rfl)
      | inr p =>
        by_cases hp : p ∈ R.A.Sf
        · exact ⟨p, hp, rfl⟩
        · exact False.elim (hw (dif_neg hp))⟩

private lemma sDefect_arch (x y : R.A.G) (w : InfinitePlace F) :
    sDefect R x y (Sum.inl w) = 1 := rfl
private lemma sDefect_finite (x y : R.A.G) (p : KPFinitePlace F) (hp : p ∈ R.A.Sf) :
    sDefect R x y (Sum.inr p) =
      KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (.inr p) (x.2 ⟨p, hp⟩) (y.2 ⟨p, hp⟩) ^ 2 := by
  change (if h : p ∈ R.A.Sf then _ else _) = _
  exact dif_pos hp
private lemma sDefect_exterior (x y : R.A.G) (p : KPFinitePlace F) (hp : p ∉ R.A.Sf) :
    sDefect R x y (Sum.inr p) = 1 := by
  change (if h : p ∈ R.A.Sf then _ else _) = _
  exact dif_neg hp

lemma raw_diagonal_mul (x y : R.A.G) :
    KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R x) *
      KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y) =
    centralTupleMap F R.A.zeta12 R.A.primitive_zeta12 (sDefect R x y) *
      KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R (x * y)) := by
  apply RestrictedProduct.ext
  intro w
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
    (Units.map (adeleEval F w) (localIdele R x)) *
    KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
    (Units.map (adeleEval F w) (localIdele R y)) =
    KPLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12 w (sDefect R x y w) *
    KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
    (Units.map (adeleEval F w) (localIdele R (x * y)))
  cases w with
  | inl w =>
    rw [DigitMasks.localIdele_arch, DigitMasks.localIdele_arch, DigitMasks.localIdele_arch,
      KPStandardLocalRootLifts.A_mul]
    rw [sDefect_arch]
    simp only [KPHilbert.B3, KPHilbert.B6_infinite, map_one, one_pow, one_mul,
      Prod.fst_mul, Pi.mul_apply]
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · rw [DigitMasks.localIdele_finite R _ p hp, DigitMasks.localIdele_finite R _ p hp,
        DigitMasks.localIdele_finite R _ p hp, KPStandardLocalRootLifts.A_mul]
      rw [sDefect_finite R x y p hp]
      rfl
    · have hx := DigitMasks.localIdele_exterior R x p hp
      have hy := DigitMasks.localIdele_exterior R y p hp
      have hxy := DigitMasks.localIdele_exterior R (x * y) p hp
      change Units.map (adeleEval F (.inr p)).toMonoidHom (localIdele R x) = 1 at hx
      change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (.inr p)
          (Units.map (adeleEval F (.inr p)).toMonoidHom (localIdele R x)) *
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (.inr p)
          (Units.map (adeleEval F (.inr p)).toMonoidHom (localIdele R y)) =
        KPLocalCover.centralInjection F R.A.zeta12 R.A.primitive_zeta12 (.inr p)
          (sDefect R x y (.inr p)) *
        KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (.inr p)
          (Units.map (adeleEval F (.inr p)).toMonoidHom (localIdele R (x * y)))
      rw [hx, hy, hxy, sDefect_exterior R x y p hp]
      simp only [KPStandardLocalRootLifts.A_one, one_mul, map_one]

lemma diagonal_mul_center (x y : R.A.G) :
    diagonal R x * diagonal R y =
      pglCentralInjection F R.A.zeta12 R.A.primitive_zeta12 (centralProduct F (sDefect R x y)) *
        diagonal R (x * y) := by
  have h := congrArg (rawToGroup R) (raw_diagonal_mul R x y)
  rw [map_mul, map_mul, rawToGroup_central_tuple] at h
  exact h

lemma fourier_forward_diagonal_mul {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (x y : R.A.G) :
    fourier R Q.dq (T.theta v) (diagonal R x * diagonal R y) =
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12
        (centralProduct F (sDefect R x y)) : ℂ) *
      fourier R Q.dq (T.theta v) (diagonal R (x * y)) := by
  rw [diagonal_mul_center, fourier_center]

lemma sDefect_product (x y : R.A.G) :
    centralProduct F (sDefect R x y) =
      ∏ p : R.A.Sf, KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (.inr p.val)
        (x.2 p) (y.2 p) ^ 2 := by
  change (∏ᶠ w, sDefect R x y w) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := R.A.Sf.image Sum.inr)]
  · rw [Finset.prod_image (by intro p hp q hq he; exact Sum.inr.inj he),
      ← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p hp
    exact sDefect_finite R x y p.val p.property
  · intro w hw
    cases w with
    | inl w => exact False.elim (hw (sDefect_arch R x y w))
    | inr p =>
      by_cases hp : p ∈ R.A.Sf
      · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      · exact False.elim (hw (sDefect_exterior R x y p hp))

lemma fourier_diagonal_mul_actual {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (x y : R.A.G) :
    fourier R C.sources.dq (C.realization.theta v) (diagonal R x * diagonal R y) =
      (R.σ ((R.A.H_S x y : Fˣ) : F) ^ 2)⁻¹ * C.packet.forwardProfile v (x * y) := by
  rw [fourier_forward_diagonal_mul, sDefect_product, map_prod]
  have he (p : R.A.Sf) :
      (KPGlobalTorusFunctionData.iota F R.A.zeta12 R.A.primitive_zeta12
        (KPHilbert.B3 F R.A.zeta12 R.A.primitive_zeta12 (.inr p.val) (x.2 p) (y.2 p) ^ 2) : ℂ) =
      KPSourceConvention.sourceC F R.A.zeta12 R.A.primitive_zeta12 (.inr p.val) (x.2 p) (y.2 p) := rfl
  rw [Units.coe_prod]
  simp_rw [he]
  rw [KPSourceConvention.prod_sourceC_arithmetic]
  have ha : R.σ ((R.A.H_S x y : Fˣ) : F) =
      (KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12 (R.A.H_S x y) : ℂ) := by
    have h := C.aligned (R.A.H_S x y)
    have hr : KPLocalCover.coefficientEmbedding F S.zeta12 S.primitive_zeta12 =
        KPLocalCover.coefficientEmbedding F R.A.zeta12 R.A.primitive_zeta12 := by
      congr 1
      exact R.sameRoot.symm
    rwa [hr] at h
  rw [← ha, C.forward]
  simp only [zpow_neg, zpow_ofNat]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.RationalDiagonalFactorization
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory KPAdelicCoverRestrictedProduct
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def rationalLocalA (a : Fˣ) (w : KPHilbert.Place F) :=
  KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w
    (Units.map (algebraMap F (KPHilbert.Completion F w)).toMonoidHom a)

def exteriorAList (a : Fˣ) (L : List (ThetaBranch.ExteriorPrime R.A)) :=
  (L.map (fun p => localToRestricted F R.A.zeta12 R.A.primitive_zeta12
    (.inr p.val) (rationalLocalA R a (.inr p.val)))).prod

lemma list_single_value {I G : Type*} [DecidableEq I] [Group G]
    (L : List I) (hL : L.Nodup) (p : I) (a : G) :
    (L.map (fun q => if q = p then a else 1)).prod = if p ∈ L then a else 1 := by
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨hq, hn⟩ := List.nodup_cons.mp hL
    rw [List.map_cons, List.prod_cons, ih hn]
    by_cases h : q = p
    · subst q
      simp [hq]
    · simp [h, Ne.symm h]

lemma exteriorAList_eval (a : Fˣ) (L : List (ThetaBranch.ExteriorPrime R.A))
    (hL : L.Nodup) (w : KPHilbert.Place F) :
    exteriorAList R a L w =
      if ∃ p ∈ L, w = Sum.inr p.val then rationalLocalA R a w else 1 := by
  change (RestrictedProduct.evalMonoidHom _ w) _ = _
  rw [exteriorAList, map_list_prod]
  simp only [List.map_map, Function.comp_def, RestrictedProduct.evalMonoidHom_apply]
  by_cases hw : ∃ p ∈ L, w = Sum.inr p.val
  · obtain ⟨p, hp, rfl⟩ := hw
    have he (q : ThetaBranch.ExteriorPrime R.A) :
        localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (.inr q.val)
          (rationalLocalA R a (.inr q.val)) (.inr p.val) =
        if q = p then rationalLocalA R a (.inr p.val) else 1 := by
      by_cases h : q = p
      · subst q; simp [localToRestricted]
      · rw [if_neg h]
        exact RestrictedProduct.mulSingle_eq_of_ne _ _
          (by intro he; exact h (Subtype.ext (Sum.inr.inj he).symm))
    simp_rw [he]
    rw [list_single_value L hL, if_pos hp, if_pos ⟨p, hp, rfl⟩]
  · rw [if_neg hw]
    apply List.prod_eq_one
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun he => hw ⟨p, hp, he⟩)

lemma rationalATuple_eval (a : Fˣ) (w : KPHilbert.Place F) :
    KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) w = rationalLocalA R a w := by
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 w _ = _
  congr 1
  apply Units.ext
  cases w <;> rfl

lemma sATuple_eval (a : Fˣ) (w : KPHilbert.Place F) :
    KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (localIdele R (R.A.diagonal a)) w =
      match w with
      | .inl w => rationalLocalA R a (.inl w)
      | .inr p => if p ∈ R.A.Sf then rationalLocalA R a (.inr p) else 1 := by
  cases w with
  | inl w =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 _ _ = _
    rw [DigitMasks.localIdele_arch]
    rfl
  | inr p =>
    dsimp only
    by_cases hp : p ∈ R.A.Sf
    · rw [if_pos hp]
      change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 _ _ = _
      rw [DigitMasks.localIdele_finite R _ p hp]
      rfl
    · rw [if_neg hp]
      change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 _
        (Units.map (adeleEval F (.inr p)).toMonoidHom (localIdele R (R.A.diagonal a))) = _
      rw [DigitMasks.localIdele_exterior R _ p hp, KPStandardLocalRootLifts.A_one]

def rationalTail (a : Fˣ) (L : List (ThetaBranch.ExteriorPrime R.A)) :=
  (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (localIdele R (R.A.diagonal a)) * exteriorAList R a L)⁻¹ *
    KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a)

lemma rationalTail_mem (a : Fˣ) (L : List (ThetaBranch.ExteriorPrime R.A))
    (hL : L.Nodup)
    (ha : ∀ p : ThetaBranch.ExteriorPrime R.A, p ∉ L → p.val.valuation F (a : F) = 1) :
    ∀ w, rationalTail R a L w ∈ DigitMasks.exteriorFactor R w := by
  intro w
  simp only [rationalTail, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
    rationalATuple_eval, sATuple_eval, exteriorAList_eval R a L hL]
  cases w with
  | inl w =>
    simp [DigitMasks.exteriorFactor, Sum.inl_ne_inr]
  | inr p =>
    dsimp only
    by_cases hp : p ∈ R.A.Sf
    · have hn : ¬ ∃ q ∈ L, (Sum.inr p : KPHilbert.Place F) = Sum.inr q.val := by
        rintro ⟨q, hq, he⟩
        exact q.property (Sum.inr.inj he ▸ hp)
      simp [if_pos hp, if_neg hn, DigitMasks.exteriorFactor, hp]
    · by_cases hl : (⟨p, hp⟩ : ThetaBranch.ExteriorPrime R.A) ∈ L
      · have he : ∃ q ∈ L, (Sum.inr p : KPHilbert.Place F) = Sum.inr q.val := ⟨⟨p, hp⟩, hl, rfl⟩
        rw [if_neg hp, if_pos he]
        simp only [one_mul, inv_mul_cancel]
        exact Subgroup.one_mem _
      · have he : ¬ ∃ q ∈ L, (Sum.inr p : KPHilbert.Place F) = Sum.inr q.val := by
          rintro ⟨q, hq, hq'⟩
          have hqp : q = (⟨p, hp⟩ : ThetaBranch.ExteriorPrime R.A) :=
            Subtype.ext (Sum.inr.inj hq').symm
          exact hl (hqp ▸ hq)
        simp only [if_neg hp, if_neg he, one_mul, inv_one]
        let p' : ThetaBranch.ExteriorPrime R.A := ⟨p, hp⟩
        have hu : ∃ u : KPHilbert.LocalIntegerUnits F p,
            KPHilbert.integerUnitInclusion F p u =
              Units.map (algebraMap F (p.adicCompletion F)).toMonoidHom a := by
          let x := Units.map (algebraMap F (p.adicCompletion F)).toMonoidHom a
          have hv : ValuativeRel.valuation (p.adicCompletion F) (x : p.adicCompletion F) = 1 := by
            letI : (Valued.v : Valuation (p.adicCompletion F)
                (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
            rw [← (ValuativeRel.isEquiv (Valued.v : Valuation (p.adicCompletion F)
              (WithZero (Multiplicative ℤ))) (ValuativeRel.valuation (p.adicCompletion F))).eq_one_iff_eq_one]
            change Valued.v (algebraMap F (p.adicCompletion F) (a : F)) = 1
            exact (p.valuedAdicCompletion_eq_valuation' (K := F) (a : F)).trans (ha p' hl)
          let o : (ValuativeRel.valuation (p.adicCompletion F)).integer := ⟨x, hv.le⟩
          have ho : IsUnit o := (Valuation.integer.integers
            (ValuativeRel.valuation (p.adicCompletion F))).isUnit_iff_valuation_eq_one.mpr hv
          refine ⟨ho.unit, ?_⟩
          apply Units.ext
          exact congrArg Subtype.val ho.unit_spec
        obtain ⟨u, hu⟩ := hu
        rw [rationalLocalA, ← hu]
        rw [DigitMasks.exteriorFactor, dif_pos hp]
        exact ⟨KPStandardLocalRootLifts.integralA F p u,
          (KPStandardLocalRootLifts.A_eq_compact F R.A.zeta12 R.A.primitive_zeta12 p
            (fun h3 => DigitMasks.exterior_not_bad R p hp (Or.inr h3)) u).symm⟩

lemma raw_s_commute (y : R.A.G)
    (e : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12)
    (he : ∀ w, e w ∈ DigitMasks.exteriorFactor R w) :
    Commute (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12 (localIdele R y)) e := by
  apply RestrictedProduct.ext
  intro w
  change _ * e w = e w * _
  cases w with
  | inl w =>
    have hh : e (.inl w) = 1 := he (.inl w)
    rw [hh, mul_one, one_mul]
  | inr p =>
    by_cases hp : p ∈ R.A.Sf
    · have hh : e (.inr p) = 1 := by
        simpa only [DigitMasks.exteriorFactor, dif_neg (not_not.mpr hp), Subgroup.mem_bot] using he (.inr p)
      rw [hh, mul_one, one_mul]
    · have hh : KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
          (localIdele R y) (.inr p) = 1 := by
        change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (.inr p)
          (Units.map (adeleEval F (.inr p)).toMonoidHom (localIdele R y)) = _
        rw [DigitMasks.localIdele_exterior R y p hp, KPStandardLocalRootLifts.A_one]
      rw [hh, mul_one, one_mul]

lemma rationalLift_decomposition (a : Fˣ) (L : List (ThetaBranch.ExteriorPrime R.A)) :
    KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) =
      diagonal R (R.A.diagonal a) *
        (L.map (fun p => finiteLift R p.val (rationalLocalA R a (.inr p.val)))).prod *
        rawToGroup R (rationalTail R a L) := by
  have ht : KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
      (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) =
      (KPRationalAdelicSplitting.ATuple F R.A.zeta12 R.A.primitive_zeta12
        (localIdele R (R.A.diagonal a)) * exteriorAList R a L) * rationalTail R a L := by
    unfold rationalTail
    group
  have h := congrArg (rawToGroup R) ht
  rw [map_mul, map_mul] at h
  have hl : rawToGroup R (exteriorAList R a L) =
      (L.map (fun p => finiteLift R p.val (rationalLocalA R a (.inr p.val)))).prod := by
    rw [exteriorAList, map_list_prod, List.map_map]
    rfl
  rw [hl] at h
  exact h

lemma exteriorLiftValue_rational {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (a : Fˣ) (p : ThetaBranch.ExteriorPrime R.A) :
    exteriorLiftValue R D p (rationalLocalA R a (.inr p.val)) = D.exteriorValue R p a := by
  unfold exteriorLiftValue SourceFactorization.exteriorValue
  congr 4
  change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (.inr p.val) _ = _
  congr 1
  have he := eval_localIdele F (.inr p.val) (.inr p.val)
    (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom a)
  simp only [Pi.mulSingle_eq_same] at he
  refine (show Units.map (algebraMap F (KPHilbert.Completion F (.inr p.val))).toMonoidHom a =
    Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom a from ?_).trans he.symm
  apply Units.ext
  rfl

lemma fourier_rational_diagonal {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (a : Fˣ) (y : R.A.G)
    (L : List (ThetaBranch.ExteriorPrime R.A)) (hL : L.Nodup)
    (ha : ∀ p : ThetaBranch.ExteriorPrime R.A, p ∉ L → p.val.valuation F (a : F) = 1) :
    fourier R C.sources.dq (C.realization.theta v)
      (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (Units.map (algebraMap F (KPAdeles F)).toMonoidHom a) * diagonal R y) =
      (L.map (fun p => C.factorization.exteriorValue R p a)).prod *
        (R.σ ((R.A.H_S (R.A.diagonal a) y : Fˣ) : F) ^ 2)⁻¹ *
        C.packet.forwardProfile v (R.A.diagonal a * y) := by
  have ht := rationalTail_mem R a L hL ha
  have htc := (raw_s_commute R y _ ht).map (rawToGroup R)
  change Commute (diagonal R y) (rawToGroup R (rationalTail R a L)) at htc
  have hlc : Commute (diagonal R y)
      (L.map (fun p => finiteLift R p.val (rationalLocalA R a (.inr p.val)))).prod := by
    apply (commute_list_product _ _ _).symm
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact (diagonal_commute_exterior R y p _).symm
  rw [rationalLift_decomposition, mul_assoc, ← htc.eq, ← mul_assoc,
    fourier_full_exterior R C.realization v _ ht,
    mul_assoc, ← hlc.eq, ← mul_assoc]
  rw [fourier_exterior_list R C.factorization v L hL _ _]
  · simp_rw [exteriorLiftValue_rational]
    rw [fourier_diagonal_mul_actual]
    exact (mul_assoc _ _ _).symm
  · intro p hp t
    exact (diagonal_commute_exterior_root R _ p t).mul_left
      (diagonal_commute_exterior_root R _ p t)

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorValuationSupport
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming order_finite_support → order_finite_support
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

lemma order_eq_zero_iff (p : KPFinitePlace F) (a : Fˣ) :
    ThetaBranch.order p a = 0 ↔ p.valuation F (a : F) = 1 := by
  have hn : p.valuation F (a : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
  constructor
  · intro h
    have hh : WithZero.log (p.valuation F (a : F)) = 0 := neg_eq_zero.mp h
    rw [← WithZero.exp_log hn, hh, WithZero.exp_zero]
  · intro h
    simp [ThetaBranch.order, h]

lemma exterior_order_support_finite (a : Fˣ) :
    {p : ThetaBranch.ExteriorPrime R.A | ThetaBranch.order p.val a ≠ 0}.Finite :=
  (order_finite_support a).preimage Subtype.val_injective.injOn

lemma sphericalFactor_order_zero (p : ThetaBranch.ExteriorPrime R.A) (a : Fˣ)
    (ha : ThetaBranch.order p.val a = 0) :
    ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p a = 1 := by
  simp [ThetaBranch.sphericalFactor, ha, sexticSphericalCoefficient]

lemma exteriorValue_unit {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (p : ThetaBranch.ExteriorPrime R.A) (a : Fˣ) (ha : p.val.valuation F (a : F) = 1) :
    C.factorization.exteriorValue R p a = 1 := by
  rw [C.exterior.rational_exact]
  exact sphericalFactor_order_zero R p a ((order_eq_zero_iff p.val a).mpr ha)

def forwardExterior {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N) (a : Fˣ) : ℂ :=
  ∏ᶠ p : ThetaBranch.ExteriorPrime R.A, C.factorization.exteriorValue R p a

lemma forwardExterior_finite {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N) (a : Fˣ) :
    Function.HasFiniteMulSupport (fun p => C.factorization.exteriorValue R p a) := by
  apply (exterior_order_support_finite R a).subset
  intro p hp
  by_contra hn
  simp only [Set.mem_setOf_eq, not_not] at hn
  exact hp (exteriorValue_unit R C p a ((order_eq_zero_iff p.val a).mp hn))

lemma forwardExterior_eq_prod {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (a : Fˣ) (P : Finset (ThetaBranch.ExteriorPrime R.A))
    (hP : ∀ p ∉ P, p.val.valuation F (a : F) = 1) :
    forwardExterior R C a = ∏ p ∈ P, C.factorization.exteriorValue R p a := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  by_contra hn
  exact hp (exteriorValue_unit R C p a (hP p hn))

lemma fourier_rational_finprod {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (a : Fˣ) (y : R.A.G) :
    OrbitFrequencies.rationalValue R C.realization v a (diagonal R y) =
      forwardExterior R C a * (R.σ ((R.A.H_S (R.A.diagonal a) y : Fˣ) : F) ^ 2)⁻¹ *
        C.packet.forwardProfile v (R.A.diagonal a * y) := by
  let P := (exterior_order_support_finite R a).toFinset
  have hp (p : ThetaBranch.ExteriorPrime R.A) (h : p ∉ P) :
      p.val.valuation F (a : F) = 1 := by
    apply (order_eq_zero_iff p.val a).mp
    simpa only [P, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using h
  rw [OrbitFrequencies.rationalValue_eq_fourier]
  rw [fourier_rational_diagonal R C v a y P.toList P.nodup_toList
    (by simpa only [Finset.mem_toList] using hp)]
  rw [forwardExterior_eq_prod R C a P hp]
  congr 2
  exact Finset.prod_map_toList _ _

lemma order_negative_of_valuation_gt_one (p : KPFinitePlace F) (a : Fˣ)
    (ha : 1 < p.valuation F (a : F)) : ThetaBranch.order p a < 0 := by
  have hn : p.valuation F (a : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
  have he : WithZero.exp (0 : ℤ) < WithZero.exp (WithZero.log (p.valuation F (a : F))) := by
    simpa only [WithZero.exp_zero, WithZero.exp_log hn] using ha
  have hl : 0 < WithZero.log (p.valuation F (a : F)) := WithZero.exp_lt_exp.mp he
  exact neg_neg_of_pos hl

lemma forwardExterior_nonintegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (a : Fˣ) (p : ThetaBranch.ExteriorPrime R.A) (ha : 1 < p.val.valuation F (a : F)) :
    forwardExterior R C a = 0 := by
  unfold forwardExterior
  apply finprod_eq_zero _ p _ (forwardExterior_finite R C a)
  rw [C.exterior.rational_exact]
  simp only [ThetaBranch.sphericalFactor, sexticSphericalCoefficient,
    if_pos (order_negative_of_valuation_gt_one p.val a ha), zero_mul]

lemma rationalValue_nonintegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (a : Fˣ) (y : R.A.G)
    (ha : (a : F) ∉ R.A.R) :
    OrbitFrequencies.rationalValue R C.realization v a (diagonal R y) = 0 := by
  have hn : ∃ p : ThetaBranch.ExteriorPrime R.A, 1 < p.val.valuation F (a : F) := by
    change ¬ (∀ p, p ∉ R.A.Sf → p.valuation F (a : F) ≤ 1) at ha
    push Not at ha
    obtain ⟨p, hp, hv⟩ := ha
    exact ⟨⟨p, hp⟩, hv⟩
  obtain ⟨p, hp⟩ := hn
  rw [fourier_rational_finprod, forwardExterior_nonintegral R C a p hp, zero_mul, zero_mul]

lemma forward_digits_nonintegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (i : ThetaExpansion.SignedExpansion.OrbitIndex R) (y : R.A.G)
    (ha : (orbitFrequency R i : F) ∉ R.A.R) :
    (∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
      digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
        (signedArgument R m true y d)) = 0 := by
  rw [forward_digit_average]
  have hv : orbitFrequencyValue R C.sources C.realization v i (diagonal R y) = 0 :=
    rationalValue_nonintegral R C v (orbitFrequency R i) y ha
  rw [hv, mul_zero]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ForwardFiberSupport
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.ThetaBranch renaming ord_mul → ThetaBranch.ord_mul
open _root_.DedekindZetaZeroFree.ThetaBranch renaming ord_zpow → ThetaBranch.ord_zpow
open _root_.DedekindZetaZeroFree.ThetaBranch renaming unit_ord → ThetaBranch.unit_ord
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_mul → ThetaBranch.reduction_mul
open _root_.DedekindZetaZeroFree.ThetaBranch renaming reduction_pow → ThetaBranch.reduction_pow
open _root_.DedekindZetaZeroFree.ThetaBranch renaming char_order → ThetaBranch.char_order
open _root_.DedekindZetaZeroFree.ThetaBranch renaming char_pow_six → ThetaBranch.char_pow_six
private alias ord_mul := ThetaBranch.ord_mul
private alias ord_zpow := ThetaBranch.ord_zpow
private alias unit_ord := ThetaBranch.unit_ord
private alias reduction_pow := ThetaBranch.reduction_pow
private alias char_order := ThetaBranch.char_order
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def forwardMask (m : ThetaReflectionData.Row R.A) (a : Fˣ) : ℂ :=
  ∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
    let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
    sexticUnitPower (ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩)
      (ThetaDigitAverage.rowExponent R.A m.val p.val) (ThetaBranch.unitResidue p.val a)

lemma gamma_integral (γ : ThetaReflectionData.rationalGamma R.A) : γ.val ∈ R.A.U := by
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp γ.property
  rw [← he]
  exact R.A.U.pow_mem hu 6

lemma gamma_valuation (γ : ThetaReflectionData.rationalGamma R.A)
    (p : ThetaBranch.ExteriorPrime R.A) : p.val.valuation F (γ.val : F) = 1 :=
  gamma_integral R γ p.val p.property

lemma sphericalFactor_gamma (p : ThetaBranch.ExteriorPrime R.A) (a : Fˣ)
    (γ : ThetaReflectionData.rationalGamma R.A) :
    ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p (a * γ.val) =
      ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p a := by
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp γ.property
  let u' : R.A.U := ⟨u, hu⟩
  change u ^ 6 = γ.val at he
  rw [← he]
  have ho : ThetaBranch.order p.val (a * u ^ 6) = ThetaBranch.order p.val a := by
    rw [ThetaBranch.ord_mul, ← zpow_natCast, ThetaBranch.ord_zpow, unit_ord R.A p u', mul_zero, add_zero]
  have hl : ThetaBranch.localUnit R.A R.probe.allowed p (a * u ^ 6) =
      ThetaBranch.localUnit R.A R.probe.allowed p a * u ^ 6 := by
    simp only [ThetaBranch.localUnit, ho, div_eq_mul_inv]; ac_rfl
  have hr : ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed p (a * u ^ 6)) =
      ThetaBranch.unitResidue p.val (ThetaBranch.localUnit R.A R.probe.allowed p a) *
        ThetaBranch.unitResidue p.val u ^ 6 := by
    rw [hl, ThetaBranch.reduction_mul, reduction_pow p.val u (unit_ord R.A p u')]
    · exact ThetaBranch.localUnit_order R.A R.probe.allowed p a
    · rw [← zpow_natCast, ord_zpow, unit_ord R.A p u', mul_zero]
  have hc : ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p (a * u ^ 6)) =
      ThetaBranch.symbol R.A R.σ p (ThetaBranch.localUnit R.A R.probe.allowed p a) := by
    simp only [ThetaBranch.symbol, hr, map_mul, map_pow]
    rw [ThetaBranch.char_pow_six _ (char_order R.A R.σ p) _
      (ThetaBranch.unitResidue_ne_zero _ _ (unit_ord R.A p u')), mul_one]
  simp only [ThetaBranch.sphericalFactor, ho, hc]

lemma forwardExterior_gamma {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (a : Fˣ) (γ : ThetaReflectionData.rationalGamma R.A) :
    forwardExterior R C (a * γ.val) = forwardExterior R C a := by
  unfold forwardExterior
  apply finprod_congr
  intro p
  simp_rw [C.exterior.rational_exact]
  exact sphericalFactor_gamma R p a γ

lemma forwardMask_gamma (m : ThetaReflectionData.Row R.A) (a : Fˣ)
    (γ : ThetaReflectionData.rationalGamma R.A) :
    forwardMask R m (a * γ.val) = forwardMask R m a := by
  obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp γ.property
  let u' : R.A.U := ⟨u, hu⟩
  change u ^ 6 = γ.val at he
  rw [← he]
  apply Finset.prod_congr rfl
  intro p hp
  let p' : ThetaBranch.ExteriorPrime R.A := ⟨p.val,
    ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1⟩
  change sexticUnitPower (ThetaBranch.residueCharacter R.A R.σ p') _ _ = _
  by_cases ha : ThetaBranch.order p.val a = 0
  · have hu0 : ThetaBranch.order p.val (u ^ 6) = 0 := by
      rw [← zpow_natCast, ord_zpow, unit_ord R.A p' u', mul_zero]
    rw [ThetaBranch.reduction_mul p.val a (u ^ 6) ha hu0,
      reduction_pow p.val u (unit_ord R.A p' u')]
    have hn := ThetaBranch.unitResidue_ne_zero p.val a ha
    have hun := ThetaBranch.unitResidue_ne_zero p.val u (unit_ord R.A p' u')
    simp only [sexticUnitPower, isUnit_iff_ne_zero, hn, hun, pow_ne_zero,
      mul_ne_zero, ↓reduceIte, map_mul, map_pow]
    rw [ThetaBranch.char_pow_six _ (char_order R.A R.σ p') _ hun, mul_one]
    rw [if_pos (mul_ne_zero hn (pow_ne_zero 6 hun)), if_pos hn]
  · have haa : ThetaBranch.order p.val (a * u ^ 6) ≠ 0 := by
      rw [ord_mul, ← zpow_natCast, ord_zpow]
      change ThetaBranch.order p.val a + (6 : ℤ) * ThetaBranch.order p'.val u'.val ≠ 0
      rw [unit_ord R.A p' u', mul_zero, add_zero]
      exact ha
    simp only [ThetaBranch.unitResidue, dif_neg ha, dif_neg haa,
      sexticUnitPower, isUnit_iff_ne_zero, ne_eq, not_true_eq_false, ↓reduceIte]

lemma orbitSheet_forward_factor {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (i : OrbitIndex R) (l : PositiveAxis) (y : Sheet R.A l)
    (ha : (orbitFrequency R i : F) ∈ R.A.R) :
    orbitSheet R C v m true i l y =
      (forwardMask R m (orbitFrequency R i) * forwardExterior R C (orbitFrequency R i)) *
        forwardSheetWord R C.packet v (Quotient.out i.1) i.2 y.val := by
  have hi (p : KPFinitePlace F) (hp : p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property) :
      p.valuation F (orbitFrequency R i : F) ≤ 1 :=
    ha p ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp hp).1
  have hv : orbitFrequencyValue R C.sources C.realization v i (diagonal R y.val) =
      OrbitFrequencies.rationalValue R C.realization v (orbitFrequency R i) (diagonal R y.val) := rfl
  unfold orbitSheet
  rw [forward_digit_mask R C v m i y.val hi, hv, fourier_rational_finprod]
  unfold forwardSheetWord
  rw [R.probe.correction.H_actual]
  change _ = _ * (_ * _ * (R.σ ((R.A.H_S (R.A.diagonal (i.2.val * Quotient.out i.1)) y.val : Fˣ) : F) ^ 2)⁻¹ * _)
  rw [mul_comm i.2.val, ← orbitFrequency]
  unfold forwardMask
  ring

lemma orbitSheet_forward_nonintegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (i : OrbitIndex R) (l : PositiveAxis) (y : Sheet R.A l)
    (ha : (orbitFrequency R i : F) ∉ R.A.R) : orbitSheet R C v m true i l y = 0 := by
  unfold orbitSheet
  rw [forward_digits_nonintegral R C v m i y.val ha, mul_zero]

lemma forwardSheetWord_nonallowed {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (x : Fˣ)
    (hx : ThetaReflectionData.rationalClass R.A x ∉ R.probe.correction.B)
    (γ : ThetaReflectionData.rationalGamma R.A) (y : R.A.G) :
    forwardSheetWord R P v x γ y = 0 := by
  let z := R.A.diagonal (γ.val * x) * y
  by_cases hc : ∀ p : R.A.Sf, z.2 p ∈ P.cutoff p
  · have hz := cutoff_class_one R P z hc
    have hkγ := rational_gamma_class R γ
    have hp : ThetaReflectionData.rationalClass R.A x *
        QuotientGroup.mk' R.A.sixthPowers y = 1 := by
      dsimp only [z] at hz
      rw [map_mul, map_mul R.A.diagonal, map_mul, hkγ] at hz
      change (1 : R.A.V) * ThetaReflectionData.rationalClass R.A x *
        QuotientGroup.mk' R.A.sixthPowers y = 1 at hz
      rwa [@one_mul R.A.V _ (ThetaReflectionData.rationalClass R.A x)] at hz
    have hy : QuotientGroup.mk' R.A.sixthPowers y ∉ R.probe.correction.B := by
      intro h
      apply hx
      have he : ThetaReflectionData.rationalClass R.A x =
          (QuotientGroup.mk' R.A.sixthPowers y)⁻¹ :=
        @eq_inv_of_mul_eq_one_left R.A.V _ _ _ hp
      rw [he]
      exact R.probe.correction.B.inv_mem h
    unfold forwardSheetWord
    rw [if_neg hy]
    simp only [zero_mul]
  · have hf : P.forwardProfile v z = 0 := by
      simp only [Packet.forwardProfile, if_neg hc, zero_mul]
    change _ * P.forwardProfile v z = 0
    rw [hf, mul_zero]

lemma orbitFrequency_integral_iff (ξ : ThetaReflectionData.Frequency R.A)
    (γ : ThetaReflectionData.rationalGamma R.A) :
    (orbitFrequency R (ξ, γ) : F) ∈ R.A.R ↔ (Quotient.out ξ : Fˣ).val ∈ R.A.R := by
  constructor
  · intro h p hp
    have hg := gamma_valuation R γ ⟨p, hp⟩
    have hv := h p hp
    simpa only [orbitFrequency, Units.val_mul, map_mul, hg, mul_one] using hv
  · intro h p hp
    have hg := gamma_valuation R γ ⟨p, hp⟩
    simpa only [orbitFrequency, Units.val_mul, map_mul, hg, mul_one] using h p hp

lemma orbitIntegral_forward_factor {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (γ : ThetaReflectionData.rationalGamma R.A)
    (l : PositiveAxis) (ha : (Quotient.out ξ : Fˣ).val ∈ R.A.R) :
    letI := C.transport.groupHaar_isHaar;
    orbitIntegral R C v m true (ξ, γ) l =
      (forwardMask R m (Quotient.out ξ) * forwardExterior R C (Quotient.out ξ)) *
        (∫ y : Sheet R.A l, forwardSheetWord R C.packet v (Quotient.out ξ) γ y.val
          ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
  letI := C.transport.groupHaar_isHaar
  unfold orbitIntegral
  simp_rw [orbitSheet_forward_factor R C v m (ξ, γ) l _
    ((orbitFrequency_integral_iff R ξ γ).mpr ha)]
  simp_rw [orbitFrequency, forwardMask_gamma, forwardExterior_gamma]
  exact integral_const_mul _ _

lemma orbitIntegral_forward_nonintegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (γ : ThetaReflectionData.rationalGamma R.A)
    (l : PositiveAxis) (ha : (Quotient.out ξ : Fˣ).val ∉ R.A.R) :
    orbitIntegral R C v m true (ξ, γ) l = 0 := by
  letI := C.transport.groupHaar_isHaar
  unfold orbitIntegral
  simp_rw [orbitSheet_forward_nonintegral R C v m (ξ, γ) l _
    (fun h => ha ((orbitFrequency_integral_iff R ξ γ).mp h))]
  exact integral_zero _ _

lemma groupedOrbitTerm_forward_allowed {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (hx : AbsoluteExtraction R C) (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (Z : ℝ) (hZ : 0 < Z)
    (ha : (Quotient.out ξ : Fˣ).val ∈ R.A.R)
    (hb : ThetaReflectionData.rationalClass R.A (Quotient.out ξ) ∈ R.probe.correction.B) :
    groupedOrbitTerm R C v m true Z hZ ξ =
      (forwardMask R m (Quotient.out ξ) * forwardExterior R C (Quotient.out ξ) *
        Characters.L R v (Quotient.out ξ)) *
        (thetaReflectionGaussian ((q R.A (Quotient.out ξ)).val / Z) : ℂ) := by
  letI := C.transport.groupHaar_isHaar
  rw [groupedOrbitTerm_eq_integral R C hx]
  simp_rw [orbitIntegral_forward_factor R C v m ξ _ _ ha, tsum_mul_left]
  have he (l : PositiveAxis) := (forward_sheet_orbit R C v (Quotient.out ξ) hb l
    (pregroupingSheet R.A C.packet.v₀ l)
    (pregroupingSheet_fundamental R.A C.packet.v₀ C.transport.groupHaar l)).2
  simp_rw [pregroupingSheetHaar, he]
  have hm (t : PositiveAxis) : C.packet.kernel t.val *
      ((forwardMask R m (Quotient.out ξ) * forwardExterior R C (Quotient.out ξ)) *
        (Characters.L R v (Quotient.out ξ) *
          (C.packet.positiveSheet (q R.A (Quotient.out ξ) *
            ⟨t.val / Z, div_pos t.property hZ⟩) : ℂ))) =
      (forwardMask R m (Quotient.out ξ) * forwardExterior R C (Quotient.out ξ) *
        Characters.L R v (Quotient.out ξ)) *
        (C.packet.kernel t.val * (C.packet.positiveSheet (q R.A (Quotient.out ξ) *
          ⟨t.val / Z, div_pos t.property hZ⟩) : ℂ)) := by ring
  simp_rw [hm]
  rw [integral_const_mul, (forward_sheet_smoothing R C (Quotient.out ξ) Z hZ).2]

lemma groupedOrbitTerm_forward_nonintegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (Z : ℝ) (hZ : 0 < Z)
    (ha : (Quotient.out ξ : Fˣ).val ∉ R.A.R) :
    groupedOrbitTerm R C v m true Z hZ ξ = 0 := by
  unfold groupedOrbitTerm orbitTerm
  simp_rw [orbitIntegral_forward_nonintegral R C v m ξ _ _ ha, mul_zero]
  simp

lemma groupedOrbitTerm_forward_nonallowed {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A)
    (ξ : ThetaReflectionData.Frequency R.A) (Z : ℝ) (hZ : 0 < Z)
    (ha : (Quotient.out ξ : Fˣ).val ∈ R.A.R)
    (hb : ThetaReflectionData.rationalClass R.A (Quotient.out ξ) ∉ R.probe.correction.B) :
    groupedOrbitTerm R C v m true Z hZ ξ = 0 := by
  letI := C.transport.groupHaar_isHaar
  unfold groupedOrbitTerm orbitTerm
  simp_rw [orbitIntegral_forward_factor R C v m ξ _ _ ha,
    forwardSheetWord_nonallowed R C.packet v (Quotient.out ξ) hb]
  simp

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.FirstRootDifferentiation
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem first_root_derivative_period (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B) :
    (∀ v g, Integrable (fun q => firstRootDerivatives R J.cutoffs (J.base.realization.theta v)
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) J.base.sources.dq) ∧
    (∀ v y, fourier R J.base.sources.dq
      (firstRootDerivatives R J.cutoffs (J.base.realization.theta v)) (diagonal R y) =
        firstRootMultiplier R J.cutoffs y *
          fourier R J.base.sources.dq (J.base.realization.theta v) (diagonal R y)) := by
  exact ⟨RootDerivatives.firstRootDerivatives_integrable R N A B J,
    RootDerivatives.firstRootDerivatives_period R N A B J⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FirstRootLifts
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical Topology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure FirstRootLift (R : PrincipalMellin.ActualRecipe S η)
    (N : TraceHaarTransport R) (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R)
    (J : FirstRootProjected R N A B) where
  base : JointExteriorCoefficientSources R N
  dq_exact : base.sources.dq = J.base.sources.dq
  residue_exact : ∀ v, base.realization.theta v =
    firstRootDerivatives R J.cutoffs (J.base.realization.theta v)

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.WordCutoff
section







noncomputable section
open scoped Classical NumberField Topology TensorProduct
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open MomentSources ThetaExpansion NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N)
variable (I : R.A.Sf → Type) [∀ q, Fintype (I q)]
variable (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F)

theorem rootWord_fourier (l : List R.A.Sf) (v : R.A.UnitQuotient) (y : R.A.G) :
    fourier R A.sources.dq (rootProjectorWord R I c t l (A.realization.theta v)) (diagonal R y) =
      (l.map (fun q => ∑ i, c q i * (actualFiniteCharacter q.val).toAddChar
        ((y.2 q : q.val.adicCompletion F) * t q i))).prod *
        fourier R A.sources.dq (A.realization.theta v) (diagonal R y) := by
  obtain ⟨s,x,hs,hx⟩ := A.factorization.selected_frozen_stage v
  have hS (q : R.A.Sf) : Sum.inr q.val ∈ s.val := by
    rw [hs]
    exact (A.factorization.bad_exact _).mpr (Or.inr ⟨q.val,rfl,q.property⟩)
  have hx' : tensorFunction R A.factorization s x = A.realization.theta v := by
    change A.factorization.coreMap _ = _
    rw [← hx]
    exact A.factorization.selected_eq v
  induction l with
  | nil => simp [rootProjectorWord]
  | cons q l ih =>
    have hint := rootTensorWord_integrable R A.factorization I c t s hS l x
    have hi : ∀ g, PeriodIntegrable R A.sources.dq
        (rootProjectorWord R I c t l (A.realization.theta v)) g := by
      rw [← hx']; exact hint
    have hr := (A.factorization.core_same_residue
      (RestrictedTensorSimple.stageInclusion _ A.factorization.references A.factorization.bad s
        (PiTensorProduct.tprod ℂ (rootTensorWord R A.factorization I c t s hS l x)))).2.2.1
    have hr' : ∀ γ g, rootProjectorWord R I c t l (A.realization.theta v)
        (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12 γ * g) =
          rootProjectorWord R I c t l (A.realization.theta v) g := by
      rw [← hx', ← rootTensorWord_function]
      exact hr
    change fourier R A.sources.dq
      (rightTranslateSum R Finset.univ (c q) (fun i => finiteRoot R q.val (t q i))
        (rootProjectorWord R I c t l (A.realization.theta v))) (diagonal R y) = _
    rw [fourier_rightTranslateSum R A.sources.dq Finset.univ (c q)
      (fun i => finiteRoot R q.val (t q i))
      (rootProjectorWord R I c t l (A.realization.theta v)) (diagonal R y) (fun i _ => hi _)]
    letI := A.sources.quotientHaar
    have htr (i : I q) : fourier R A.sources.dq
        (rootProjectorWord R I c t l (A.realization.theta v))
          (diagonal R y * finiteRoot R q.val (t q i)) =
        (actualFiniteCharacter q.val).toAddChar ((y.2 q : q.val.adicCompletion F) * t q i) *
          fourier R A.sources.dq (rootProjectorWord R I c t l (A.realization.theta v)) (diagonal R y) := by
      unfold finiteRoot
      rw [diagonal_upper_projector, fourier_upper R _ _ hr' _ _ (hi _) (hi _), trace_finite_diagonal]
    simp only [List.map_cons, List.prod_cons]
    simp_rw [htr, ih]
    simp only [← mul_assoc, Finset.sum_mul]

theorem sphericalProduct_one_ne_zero : firstRootSphericalProduct R 1 ≠ 0 := by
  unfold firstRootSphericalProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro w _
  have hn : ‖((1 : R.A.G).1 w : w.Completion)‖ = 1 := by simp
  rw [hn]
  simp only [Complex.ofReal_one, one_mul, one_pow, Real.sqrt_one, mul_one]
  exact Complex.ofReal_ne_zero.mpr (KThird_pos (4 * Real.pi) (mul_pos (by norm_num) Real.pi_pos)).ne'

theorem radialProfile_one_ne_zero (C : FirstRootCutoffs R) : firstRootRadialProfile R C 1 ≠ 0 := by
  have hc : ∀ q : R.A.Sf, (1 : R.A.G).2 q ∈ C.cutoff q := fun q => (C.cutoff q).one_mem
  simpa only [firstRootRadialProfile, if_pos hc, one_mul] using sphericalProduct_one_ne_zero R

theorem cutoff_word_exists (A : FirstRootSphericalSeed R N) (B : FirstRootCutoffs R) :
    ∃ (C : FirstRootCutoffs R) (I : R.A.Sf → Type) (inst : ∀ q, Fintype (I q))
      (c : ∀ q, I q → ℂ) (t : ∀ q, I q → q.val.adicCompletion F),
      C.exponent = B.exponent ∧ (∀ q, C.cutoff q ≤ B.cutoff q) ∧
      (∀ q, (C.cutoff q : Set _) ⊆ A.neighborhood q) ∧
      ∀ v y, letI := inst;
        fourier R A.base.sources.dq (rootProjectorWord R I c t
          (Finset.univ : Finset R.A.Sf).toList (A.base.realization.theta v)) (diagonal R y) =
            firstRootRadialProfile R C y := by
  obtain ⟨C,he,hle,hsub,hmask⟩ := prepare_cutoffs A B
  have hh := fun q => selected_cutoff_weights R A.base q (C.cutoff q) (C.congruence q)
    (C.compact_congruence q) (C.open_congruence q) (C.congruence_exact q)
  choose I inst c t ht using hh
  letI := inst
  refine ⟨C,I,inst,c,t,he,hle,hsub,?_⟩
  intro v y
  rw [rootWord_fourier]
  by_cases hw : fourier R A.base.sources.dq (A.base.realization.theta v) (diagonal R y) = 0
  · rw [hw,mul_zero]
    exact (hmask v y).symm.trans (by rw [hw,mul_zero]) |>.symm
  · simp_rw [ht _ v y hw]
    have hp : ((Finset.univ : Finset R.A.Sf).toList.map (fun q =>
        if y.2 q ∈ C.cutoff q then (1 : ℂ) else 0)).prod =
          if ∀ q : R.A.Sf, y.2 q ∈ C.cutoff q then 1 else 0 := by
      rw [Finset.prod_map_toList]
      by_cases hc : ∀ q : R.A.Sf, y.2 q ∈ C.cutoff q
      · simp [hc]
      · obtain ⟨q,hq⟩ := not_forall.mp hc
        rw [if_neg hc]
        exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
    rw [hp]
    exact hmask v y
end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

end
