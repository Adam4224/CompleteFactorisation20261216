-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0331
public import DZ436.P0321
public import DZ436.P0319
public import DZ436.P0311
public import DZ436.P0053
public import DZ436.P0292
public import DZ436.P0255
public import DZ436.P0252
public import DZ436.P0246
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralIdealClasses
public import DZ436.P0222
public import DZ436.P0348
public import DZ436.P0234
public import DZ436.P0171

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.FundamentalDomains.AffineLatticeAction
section






noncomputable section
open scoped Classical Matrix Pointwise
open MeasureTheory Set

namespace DedekindZetaZeroFree.KPCuspChart.SectionConstruction

theorem measurable_fundamental_domain_of_countable_slices
    {H X : Type*} [Group H] [Countable H] [MeasurableSpace X]
    [MulAction H X] [MeasurableConstSMul H X]
    (ν : Measure X) (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n))
    (hslice : ∀ n (g : H), g ≠ 1 → Disjoint (g • U n) (U n))
    (hcover : ∀ᵐ x ∂ν, ∃ n, ∃ g : H, g • x ∈ U n) :
    ∃ Ω : Set X, MeasurableSet Ω ∧ IsFundamentalDomain H Ω ν := by
  let V : ℕ → Set X := fun n => U n \ ⋃ (j : ℕ), ⋃ (_ : j < n), ⋃ (g : H), g • U j
  let Ω : Set X := ⋃ n, V n
  have hV : ∀ n, MeasurableSet (V n) := fun n =>
    (hU n).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun g => (hU j).const_smul g)
  have hΩ : MeasurableSet Ω := MeasurableSet.iUnion hV
  have unique : ∀ x (a b : H), a • x ∈ Ω → b • x ∈ Ω → a = b := by
    intro x a b ha hb
    obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := mem_iUnion.mp hb
    have hij : i = j := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · apply hj.2
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr
          ⟨b * a⁻¹, ⟨a • x, hi.1, by simp [mul_smul]⟩⟩⟩⟩
      · apply hi.2
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, mem_iUnion.mpr
          ⟨a * b⁻¹, ⟨b • x, hj.1, by simp [mul_smul]⟩⟩⟩⟩
    subst j
    by_contra hab
    have hne : b * a⁻¹ ≠ 1 := by
      intro h
      apply hab
      exact (mul_inv_eq_one.mp h).symm
    exact Set.disjoint_left.mp (hslice i (b * a⁻¹) hne)
      ⟨a • x, hi.1, by simp [mul_smul]⟩ hj.1
  refine ⟨Ω, hΩ, ?_⟩
  refine ⟨hΩ.nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [hcover] with x hx
    let n := Nat.find hx
    obtain ⟨g, hg⟩ := Nat.find_spec hx
    refine ⟨g, mem_iUnion.mpr ⟨n, hg, ?_⟩⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjn, hj⟩ := mem_iUnion.mp hj
    obtain ⟨a, y, hy, heq⟩ := mem_iUnion.mp hj
    have hsmall : ∃ b : H, b • x ∈ U j := by
      refine ⟨a⁻¹ * g, ?_⟩
      have : a⁻¹ • (g • x) = y := by rw [← heq]; simp
      simpa [mul_smul] using this.symm ▸ hy
    exact Nat.find_min hx hjn hsmall
  · intro a b hab
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    rw [mem_smul_set_iff_inv_smul_mem] at hxa hxb
    exact hab (inv_injective (unique x a⁻¹ b⁻¹ hxa hxb))

theorem measurable_fundamental_domain_of_properly_discontinuous_ae_free
    {H X : Type*} [Group H] [Countable H] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MulAction H X]
    [ContinuousConstSMul H X] [ProperlyDiscontinuousSMul H X]
    (ν : Measure X)
    (hfree : ∀ᵐ x ∂ν, ∀ g : H, g • x = x → g = 1) :
    ∃ Ω : Set X, MeasurableSet Ω ∧ IsFundamentalDomain H Ω ν := by
  let T := {x : X // ∀ g : H, g • x = x → g = 1}
  have hlocal : ∀ x : T, ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ g : H, g ≠ 1 → Disjoint (g • U) U := by
    intro x
    obtain ⟨V, hV, hdisj⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image H x.val
    obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.mp hV
    refine ⟨U, hU, hxU, fun g hg => ?_⟩
    exact (hdisj g (fun h => hg (x.property g h))).mono (Set.image_mono hUV) hUV
  choose U hU hxU hslice using hlocal
  obtain ⟨C, hC, hcoverC⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  by_cases hT : Nonempty T
  · letI := hT
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hC
    apply measurable_fundamental_domain_of_countable_slices ν (U ∘ f)
      (fun n => (hU _).measurableSet) (fun n g hg => hslice _ g hg)
    filter_upwards [hfree] with x hx
    have hxW : x ∈ ⋃ t, U t := mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    rw [← hcoverC] at hxW
    obtain ⟨t, ht⟩ := mem_iUnion.mp hxW
    obtain ⟨htC, hxt⟩ := mem_iUnion.mp ht
    obtain ⟨n, hn⟩ := hf htC
    refine ⟨n, 1, ?_⟩
    simpa [Function.comp_def, hn] using hxt
  · have hempty : ∀ᵐ x ∂ν, False := by
      filter_upwards [hfree] with x hx
      exact hT ⟨⟨x, hx⟩⟩
    refine ⟨∅, MeasurableSet.empty, ?_⟩
    refine ⟨MeasurableSet.empty.nullMeasurableSet, ?_, ?_⟩
    · exact hempty.mono fun x hx => hx.elim
    · intro a b hab
      simp only [smul_set_empty]
      exact (disjoint_bot_left : Disjoint (∅ : Set X) ∅).aedisjoint

theorem properlyDiscontinuous_of_equivariant
    {H J X Y : Type*} [Group H] [Group J]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction H X] [MulAction J Y]
    [ContinuousConstSMul H X] [ProperlyDiscontinuousSMul J Y]
    (r : H →* J) [ProperlyDiscontinuousSMul r.ker X]
    (f : X → Y) (hf : Continuous f) (he : ∀ g x, f (g • x) = r g • f x) :
    ProperlyDiscontinuousSMul H X := by
  constructor
  intro K L hK hL
  let T : Set H := {g | ((g • ·) '' K ∩ L).Nonempty}
  have himage : (r '' T).Finite := by
    apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (hK.image hf) (hL.image hf)).subset
    rintro _ ⟨g, ⟨y, ⟨x, hx, hxy⟩, hyL⟩, rfl⟩
    refine ⟨f y, ⟨f x, ⟨x, hx, rfl⟩, ?_⟩, ⟨y, hyL, rfl⟩⟩
    change r g • f x = f y
    change g • x = y at hxy
    rw [← he, hxy]
  apply Set.Finite.of_finite_fibers r himage
  intro j hj
  obtain ⟨a, ha, haj⟩ := hj
  ·
    let b : {g : H // g ∈ T ∧ r g = j} → r.ker := fun g =>
      ⟨a⁻¹ * g, by change r (a⁻¹ * g) = 1; simp [haj, g.property.2]⟩
    have hb : Function.Injective b := by
      intro g g' h
      apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val h)
    have hfinite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := r.ker) hK (hL.image (continuous_const_smul a⁻¹))
    have hsub : range b ⊆ {n : r.ker | ((n • ·) '' K ∩ (a⁻¹ • ·) '' L).Nonempty} := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := g.property.1
      refine ⟨a⁻¹ • y, ⟨x, hx, ?_⟩, ⟨y, hy, rfl⟩⟩
      change (a⁻¹ * g.val) • x = a⁻¹ • y
      change g.val • x = y at hxy
      rw [mul_smul, hxy]
    letI : Fintype (range b) := (hfinite.subset hsub).fintype
    letI : Finite {g : H // g ∈ T ∧ r g = j} :=
      Finite.of_injective (fun g => (⟨b g, mem_range_self g⟩ : range b))
        (fun g g' h => hb (congrArg Subtype.val h))
    have hfin : {g : H | g ∈ T ∧ r g = j}.Finite := by
      rw [← Set.finite_coe_iff]
      change Finite {g : H // g ∈ T ∧ r g = j}
      infer_instance
    convert hfin using 1
    ext g
    simp

private theorem translation_formula
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (x : D.L) (p : Cross F) :
    G.crossAction (D.inclusion (Multiplicative.ofAdd x)) p =
      (p.1 + embedding F x.val, p.2) := by
  obtain ⟨A, hA, hc⟩ := D.upper
    (D.inclusion (Multiplicative.ofAdd x)).val
    (D.inclusion (Multiplicative.ofAdd x)).property
  obtain ⟨_, hd, ht⟩ := D.unipotentFormula x A hA
  have hn : A 1 1 ≠ 0 := by
    intro hz
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, hc, hd, hz])
  have hv : A 0 1 / A 1 1 = x.val := by
    rw [ht, hd, mul_div_cancel_right₀ _ hn]
  have hr : D.ratio (D.inclusion (Multiplicative.ofAdd x)) = 1 := by
    have hm : D.inclusion (Multiplicative.ofAdd x) ∈ D.ratio.ker := by
      rw [← D.exact]
      exact ⟨Multiplicative.ofAdd x, rfl⟩
    exact hm
  rw [G.crossAction_formula _ A hA hc, hv, hr]
  apply Prod.ext
  · ext i
    simp [crossAffine, affine, embedding]
  · simp [crossAffine, affine]

set_option synthInstance.maxHeartbeats 180000 in
theorem actual_ratio_kernel_properly_discontinuous
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule)
    (G : GeometryData F hF S D) :
    letI := homeomorphAction G.crossAction
    ProperlyDiscontinuousSMul D.ratio.ker (Cross F) := by
  letI := homeomorphAction G.crossAction
  let N := translationLattice F D.L
  letI : DiscreteTopology N := hdisc
  have hd : ProperlyDiscontinuousVAdd N (Horizontal F) :=
    N.properlyDiscontinuousVAdd_of_tendsto_cofinite
      (N.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr inferInstance))
  constructor
  intro K L hK hL
  have hx : ∀ g : D.ratio.ker, ∃ x : D.L, D.inclusion (Multiplicative.ofAdd x) = g.val := by
    intro g
    have hm : g.val ∈ D.inclusion.range := by rw [D.exact]; exact g.property
    obtain ⟨x, hx⟩ := hm
    exact ⟨x.toAdd, hx⟩
  choose x hx using hx
  let b : D.ratio.ker → N := fun g => ⟨embedding F (x g).val, ⟨(x g).val, (x g).property, rfl⟩⟩
  have hb : Function.Injective b := by
    intro g g' h
    apply Subtype.ext
    rw [← hx g, ← hx g']
    congr 1
    apply Subtype.ext
    let i : Fin (KPCuspLogShape.dimension F) := ⟨0, KPCuspLogShape.dimension_pos F hF⟩
    apply (KPCusp.complexPlace F i).embedding.injective
    exact congrArg (fun y : N => y.val i) h
  letI := hd
  have hfin : Set.Finite _ := ProperlyDiscontinuousVAdd.finite_disjoint_inter_image
    (Γ := N) (hK.image continuous_fst) (hL.image continuous_fst)
  apply (Set.Finite.preimage hb.injOn hfin).subset
  rintro g ⟨p, ⟨q, hq, hqp⟩, hp⟩
  refine ⟨p.1, ⟨q.1, ⟨q, hq, rfl⟩, ?_⟩, ⟨p, hp, rfl⟩⟩
  have he := translation_formula F hF S D G (x g) q
  rw [hx g] at he
  have heq : G.crossAction g.val q = p := hqp
  change (b g : Horizontal F) + q.1 = p.1
  rw [heq] at he
  have := congrArg Prod.fst he
  simpa [b, add_comm] using this.symm

theorem actual_cross_action_properly_discontinuous
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule)
    (G : GeometryData F hF S D) :
    letI := homeomorphAction G.crossAction
    ProperlyDiscontinuousSMul S (Cross F) := by
  letI := homeomorphAction G.crossAction
  letI : ContinuousConstSMul S (Cross F) := ⟨fun g => (G.crossAction g).continuous⟩
  let Λ := KPCuspLogShape.logLattice F hF D.E D.integralUnits
  let ell := KPCuspLogShape.logarithm F hF D.E D.integralUnits
  letI : DiscreteTopology Λ := KPCuspLogShape.logarithm_discrete F hF D.E D.integralUnits
  let r : D.E →* Multiplicative Λ :=
    { toFun := fun u => Multiplicative.ofAdd ⟨ell (Additive.ofMul u), ⟨Additive.ofMul u, rfl⟩⟩
      map_one' := by apply Multiplicative.toAdd.injective; apply Subtype.ext; exact ell.map_zero
      map_mul' := by intro a b; apply Multiplicative.toAdd.injective; apply Subtype.ext; exact ell.map_add _ _ }
  letI : ProperlyDiscontinuousSMul (Multiplicative Λ) (Shape F) := by
    have hd : ProperlyDiscontinuousVAdd Λ (Shape F) :=
      Λ.toAddSubgroup.properlyDiscontinuousVAdd_of_tendsto_cofinite
        (Λ.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr inferInstance))
    constructor
    intro K L hK hL
    have hfin : Set.Finite _ := @ProperlyDiscontinuousVAdd.finite_disjoint_inter_image Λ (Shape F) _ _ hd K L hK hL
    apply (Set.Finite.preimage Multiplicative.toAdd.injective.injOn hfin).subset
    rintro u ⟨y, ⟨x, hx, hxy⟩, hy⟩
    refine ⟨y, ⟨x, hx, ?_⟩, hy⟩
    change u.toAdd.val + x = y
    change u.toAdd.val + x = y at hxy
    simpa only [add_comm] using hxy
  letI : MulAction D.E (Shape F) := MulAction.compHom _ r
  letI : ContinuousConstSMul D.E (Shape F) := ⟨fun u => by change Continuous (fun b : Shape F => (r u).toAdd.val + b); fun_prop⟩
  letI : Finite r.ker := by
    let f : r.ker → kernelUnits F hF D.E D.integralUnits := fun u => ⟨u.val, by
      have h := congrArg (fun v : Multiplicative Λ => v.toAdd.val) u.property
      exact h⟩
    letI := G.finite_isotropy
    exact Finite.of_injective f (fun a b h => Subtype.ext (congrArg (fun u : kernelUnits F hF D.E D.integralUnits => u.val) h))
  letI : ProperlyDiscontinuousSMul D.E (Shape F) :=
    properlyDiscontinuous_of_equivariant r id continuous_id (fun _ _ => rfl)
  letI : ProperlyDiscontinuousSMul D.ratio.ker (Cross F) :=
    actual_ratio_kernel_properly_discontinuous F hF S D hdisc G
  apply properlyDiscontinuous_of_equivariant D.ratio Prod.snd continuous_snd
  intro g p
  obtain ⟨A, hA, hc⟩ := D.upper g g.property
  change (G.crossAction g p).2 = ell (Additive.ofMul (D.ratio g)) + p.2
  rw [G.crossAction_formula g A hA hc]
  change p.2 + ell (Additive.ofMul (D.ratio g)) = ell (Additive.ofMul (D.ratio g)) + p.2
  exact add_comm _ _

private theorem actual_group_countable (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) : Countable S := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) := Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  infer_instance

theorem actual_fixed_locus_null
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (μ : Measure (Shape F)) [SFinite μ]
    (g : S) (hg : g ≠ 1) :
    (volume.prod μ) {p : Cross F | G.crossAction g p = p} = 0 := by
  let i : Fin (KPCuspLogShape.dimension F) := ⟨0, KPCuspLogShape.dimension_pos F hF⟩
  by_cases hr : D.ratio g = 1
  · have hmem : g ∈ D.inclusion.range := by rw [D.exact]; exact hr
    obtain ⟨x, hx⟩ := hmem
    have hx0 : (x.toAdd : F) ≠ 0 := by
      intro hz
      have he : x = 1 := by apply Multiplicative.toAdd.injective; exact Subtype.ext hz
      apply hg
      rw [← hx, he, map_one]
    obtain ⟨A, hA, hc⟩ := D.upper g g.property
    have hAi : Matrix.ProjGenLinGroup.mk A = (D.inclusion x : KPCuspArithmetic.PGL2 F) := by rw [hA, hx]
    obtain ⟨_, hd, ht⟩ := D.unipotentFormula x.toAdd A hAi
    have hn : A 1 1 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, hc, hd, hz])
    have hv : A 0 1 / A 1 1 = (x.toAdd : F) := by rw [ht, hd, mul_div_cancel_right₀ _ hn]
    have hempty : {p : Cross F | G.crossAction g p = p} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hi := congrArg (fun q : Cross F => q.1 i) hp
      rw [G.crossAction_formula g A hA hc, hr] at hi
      simp only [crossAffine, affine, embedding, OneMemClass.coe_one, Units.val_one,
        map_one, one_mul] at hi
      rw [hv] at hi
      change (KPCusp.complexPlace F i).embedding 1 * p.1 i +
        (KPCusp.complexPlace F i).embedding (x.toAdd : F) = p.1 i at hi
      simp only [map_one, one_mul] at hi
      have hz : (KPCusp.complexPlace F i).embedding (x.toAdd : F) = 0 := by linear_combination hi
      exact hx0 ((map_eq_zero (KPCusp.complexPlace F i).embedding).mp hz)
    rw [hempty, measure_empty]
  · obtain ⟨A, hA, hc⟩ := D.upper g g.property
    let a : ℂ := embedding F ((D.ratio g : Fˣ) : F) i
    let v : ℂ := embedding F (A 0 1 / A 1 1) i
    have ha : a - 1 ≠ 0 := by
      intro h
      apply hr
      apply Subtype.ext
      apply Units.ext
      apply (KPCusp.complexPlace F i).embedding.injective
      simpa [a, embedding] using sub_eq_zero.mp h
    have hsub : {p : Cross F | G.crossAction g p = p} ⊆
        {x : Horizontal F | x i = -v / (a - 1)} ×ˢ (univ : Set (Shape F)) := by
      intro p hp
      refine ⟨?_, mem_univ _⟩
      have hi := congrArg (fun q : Cross F => q.1 i) hp
      rw [G.crossAction_formula g A hA hc] at hi
      change a * p.1 i + v = p.1 i at hi
      change p.1 i = -v / (a - 1)
      apply (eq_div_iff ha).mpr
      linear_combination hi
    apply measure_mono_null hsub
    rw [Measure.prod_prod]
    have hz : (volume : Measure (Horizontal F)) {x : Horizontal F | x i = -v / (a - 1)} = 0 :=
      Measure.pi_hyperplane (fun _ => (volume : Measure ℂ)) i _
    rw [hz, zero_mul]

theorem actual_cross_action_ae_free
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (μ : Measure (Shape F)) [SFinite μ] :
    ∀ᵐ p ∂(volume.prod μ), ∀ g : S, G.crossAction g p = p → g = 1 := by
  letI : Countable S := actual_group_countable F S
  rw [ae_all_iff]
  intro g
  by_cases hg : g = 1
  · exact Filter.Eventually.of_forall fun p _ => hg
  · have hn : ∀ᵐ p ∂(volume.prod μ), G.crossAction g p ≠ p := by
      rw [ae_iff]
      simpa only [not_not] using actual_fixed_locus_null F hF S D G μ g hg
    exact hn.mono fun p hp he => (hp he).elim

theorem actual_measurable_fundamental_domain
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule)
    (hlattice : letI := hdisc; IsZLattice ℝ (translationLattice F D.L).toIntSubmodule)
    (G : GeometryData F hF S D)
    (μ : Measure (Shape F)) [μ.IsAddHaarMeasure] :
    ∃ Ω : Set (Cross F), MeasurableSet Ω ∧
      (letI := homeomorphAction G.crossAction;
       IsFundamentalDomain S Ω (volume.prod μ)) := by
  letI := homeomorphAction G.crossAction
  letI : Countable S := actual_group_countable F S
  letI : ContinuousConstSMul S (Cross F) := ⟨fun g => (G.crossAction g).continuous⟩
  letI : ProperlyDiscontinuousSMul S (Cross F) :=
    actual_cross_action_properly_discontinuous F hF S D hdisc G
  exact measurable_fundamental_domain_of_properly_discontinuous_ae_free
    (volume.prod μ) (actual_cross_action_ae_free F hF S D G μ)

end DedekindZetaZeroFree.KPCuspChart.SectionConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.AffineTorusBundles.FiniteOrbifoldAtlas
section






section
noncomputable section
open scoped Classical Matrix
namespace DedekindZetaZeroFree.KPCuspChart

 def placeRing (F : Type*) [Field F] [NumberField F] : F →+* Horizontal F where
  toFun := embedding F
  map_zero' := (embedding F).map_zero
  map_add' := (embedding F).map_add
  map_one' := by ext i; simp [embedding]
  map_mul' := by intro x y; ext i; simp [embedding]

theorem raw_translation_lattice_stable (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S) :
    ∀ (u : D.E) (x : F), x ∈ D.L → ((u : Fˣ) : F) * x ∈ D.L :=
  KPCuspLogShape.actual_translation_lattice_stable F S D.upper D.L D.E
    D.inclusion D.ratio D.surjective D.exact D.unipotentFormula D.ratioFormula

section
variable (F : Type*) [Field F] [NumberField F]
variable (L : AddSubgroup F) (E : Subgroup Fˣ)
variable (hinv : ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L)

 def scalarMap (u : E) : Torus F L →+ Torus F L :=
  QuotientAddGroup.map (translationLattice F L) (translationLattice F L)
    (AddMonoidHom.mulLeft (placeRing F ((u : Fˣ) : F))) (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨((u : Fˣ) : F) * a, hinv u a ha, (placeRing F).map_mul _ _⟩)

private theorem scalarMap_mk (u : E) (x : Horizontal F) :
    scalarMap F L E hinv u (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (placeRing F ((u : Fˣ) : F) * x) := rfl

private theorem scalarMap_one : scalarMap F L E hinv 1 = AddMonoidHom.id _ := by
  ext x
  simp [scalarMap_mk]

private theorem scalarMap_mul (u v : E) : scalarMap F L E hinv (u * v) =
    (scalarMap F L E hinv u).comp (scalarMap F L E hinv v) := by
  ext x
  simp [scalarMap_mk, mul_assoc]

private theorem scalarMap_continuous (u : E) : Continuous (scalarMap F L E hinv u) := by
  rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)
end

theorem raw_parabolic_torus_action (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S) :
    ∃ α : S →* (Torus F D.L ≃ₜ Torus F D.L),
      ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F) (x : Horizontal F),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
        α g (QuotientAddGroup.mk x) = QuotientAddGroup.mk
          (fun i => embedding F ((D.ratio g : Fˣ) : F) i * x i +
            embedding F (A 0 1 / A 1 1) i) := by
  let hinv := raw_translation_lattice_stable F S D
  obtain ⟨τ, hτ1, hτmul, hτformula⟩ :=
    KPCuspLogShape.upper_translation_cocycle F S D.upper D.E D.ratio D.ratioFormula
  let b : S → Torus F D.L → Torus F D.L := fun g x =>
    scalarMap F D.L D.E hinv (D.ratio g) x + QuotientAddGroup.mk (placeRing F (τ g))
  have hb1 (x : Torus F D.L) : b 1 x = x := by
    simp only [b, map_one, hτ1, map_zero, QuotientAddGroup.mk_zero, add_zero]
    exact DFunLike.congr_fun (scalarMap_one F D.L D.E hinv) x
  have hbmul (g k : S) (x : Torus F D.L) : b (g * k) x = b g (b k x) := by
    simp only [b, map_mul, hτmul, map_add, QuotientAddGroup.mk_add]
    rw [scalarMap_mul]
    change scalarMap F D.L D.E hinv (D.ratio g)
      (scalarMap F D.L D.E hinv (D.ratio k) x) +
      (QuotientAddGroup.mk (placeRing F ((D.ratio g : Fˣ) : F) * placeRing F (τ k)) +
        QuotientAddGroup.mk (placeRing F (τ g))) = _
    rw [scalarMap_mk]
    abel
  have hbcont (g : S) : Continuous (b g) :=
    (scalarMap_continuous F D.L D.E hinv (D.ratio g)).add continuous_const
  let e : S → (Torus F D.L ≃ₜ Torus F D.L) := fun g => {
    toFun := b g
    invFun := b g⁻¹
    left_inv := fun x => by rw [← hbmul, inv_mul_cancel, hb1]
    right_inv := fun x => by rw [← hbmul, mul_inv_cancel, hb1]
    continuous_toFun := hbcont g
    continuous_invFun := hbcont g⁻¹ }
  let α : S →* (Torus F D.L ≃ₜ Torus F D.L) := {
    toFun := e
    map_one' := by apply Homeomorph.ext; exact hb1
    map_mul' := fun g k => by apply Homeomorph.ext; exact hbmul g k }
  refine ⟨α, ?_⟩
  intro g A x hA hc
  change b g (QuotientAddGroup.mk x) = _
  simp only [b, scalarMap_mk, ← QuotientAddGroup.mk_add, hτformula g A hA]
  rfl

theorem raw_parabolic_torus_kernel (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (α : S →* (Torus F D.L ≃ₜ Torus F D.L))
    (hα : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F) (x : Horizontal F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      α g (QuotientAddGroup.mk x) = QuotientAddGroup.mk
        (fun i => embedding F ((D.ratio g : Fˣ) : F) i * x i +
          embedding F (A 0 1 / A 1 1) i)) : D.ratio.ker ≤ α.ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  have hgr : g ∈ D.inclusion.range := by rw [D.exact]; exact hg
  obtain ⟨v, rfl⟩ := hgr
  obtain ⟨A, hA, hc⟩ := D.upper _ (D.inclusion v).property
  obtain ⟨_, hd, ht⟩ := D.unipotentFormula v.toAdd A hA
  have hn : A 1 1 ≠ 0 := by
    intro hz
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, hc, hz])
  have hv : A 0 1 / A 1 1 = (v.toAdd : F) := by rw [ht, hd, mul_div_cancel_right₀ _ hn]
  apply Homeomorph.ext
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [hα _ A x hA hc, hg, hv]
  change QuotientAddGroup.mk (placeRing F 1 * x + placeRing F (v.toAdd : F)) = _
  rw [map_one, one_mul, QuotientAddGroup.mk_add]
  have hz : (QuotientAddGroup.mk (placeRing F (v.toAdd : F)) : Torus F D.L) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨v.toAdd, v.toAdd.property, rfl⟩
  rw [hz, add_zero]
  rfl

theorem raw_ratio_torus_action (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S) :
    ∃ β : D.E →* (Torus F D.L ≃ₜ Torus F D.L),
      ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F) (x : Horizontal F),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
        β (D.ratio g) (QuotientAddGroup.mk x) = QuotientAddGroup.mk
          (fun i => embedding F ((D.ratio g : Fˣ) : F) i * x i +
            embedding F (A 0 1 / A 1 1) i) := by
  obtain ⟨α, hα⟩ := raw_parabolic_torus_action F S D
  have hk := raw_parabolic_torus_kernel F S D α hα
  choose σ hσ using D.surjective
  have heq (g k : S) (h : D.ratio g = D.ratio k) : α g = α k :=
    (α.eq_iff).mpr (hk ((D.ratio.eq_iff).mp h))
  let β : D.E →* (Torus F D.L ≃ₜ Torus F D.L) := {
    toFun := fun u => α (σ u)
    map_one' := by
      rw [heq (σ 1) 1 (by rw [hσ, map_one]), map_one]
    map_mul' := fun u v => by
      rw [heq (σ (u * v)) (σ u * σ v) (by rw [hσ, map_mul, hσ, hσ]), map_mul] }
  refine ⟨β, ?_⟩
  intro g A x hA hc
  change α (σ (D.ratio g)) (QuotientAddGroup.mk x) = _
  rw [heq _ g (hσ _)]
  exact hα g A x hA hc

end DedekindZetaZeroFree.KPCuspChart

end

end

section
noncomputable section
open scoped Classical Matrix
namespace DedekindZetaZeroFree.KPCuspChart

private theorem upper_action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 = 0) (u : ℂ) (hu : u ≠ 0) (ha : g 0 0 = u * g 1 1)
    (z : KPArch.H3) :
    KPArch.action g z = (u * z.1 + g 0 1 / g 1 1, z.2 + Real.log ‖u‖) := by
  have hd : g 1 1 ≠ 0 := by
    intro h
    apply g.det_ne_zero
    simp [Matrix.det_fin_two, hc, h]
  have hdR : ‖g 1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have huR : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  apply Prod.ext
  · simp only [KPArch.action, KPArch.actionDenominator, hc, zero_mul, zero_add,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), star_zero, mul_zero, add_zero]
    have hn : (‖g 1 1‖ ^ 2 : ℝ) = (g 1 1 * star (g 1 1) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (g 1 1)).symm
    rw [hn, ha]
    have hds : star (g 1 1) ≠ 0 := star_ne_zero.mpr hd
    field_simp
  · exact KPCuspLogShape.upper_action_snd g hc u hu ha z

theorem raw_actual_cross_action (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F))
    (hc : A 1 0 = 0) (p : Cross F) :
    g • toArch F (p, 0) = toArch F
      (crossAffine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p, 0) := by
  change KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) _ = _
  rw [← hA, KPCuspSiegel.action_mk]
  funext i
  let σ := (KPCusp.complexPlace F i).embedding
  have hi : (Matrix.GeneralLinearGroup.map σ A) 1 0 = 0 := by
    change σ (A 1 0) = 0
    simp [hc]
  have hu : σ ((D.ratio g : Fˣ) : F) ≠ 0 :=
    (map_ne_zero σ).mpr (Units.ne_zero _)
  have ha : (Matrix.GeneralLinearGroup.map σ A) 0 0 =
      σ ((D.ratio g : Fˣ) : F) * (Matrix.GeneralLinearGroup.map σ A) 1 1 := by
    change σ (A 0 0) = _
    rw [D.ratioFormula g A hA hc, map_mul]
    rfl
  change KPArch.action (Matrix.GeneralLinearGroup.map σ A) (toArch F (p, 0) i) = _
  rw [upper_action _ hi _ hu ha]
  apply Prod.ext
  · change σ ((D.ratio g : Fˣ) : F) * p.1 i + σ (A 0 1) / σ (A 1 1) =
      σ ((D.ratio g : Fˣ) : F) * p.1 i + σ (A 0 1 / A 1 1)
    rw [map_div₀]
  · change 0 + (p.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i + Real.log ‖σ _‖ =
      0 + ((p.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
        Real.log ((KPCusp.complexPlace F i) ((D.ratio g : Fˣ) : F)))
    rw [NumberField.InfinitePlace.norm_embedding_eq]
    ring

theorem raw_toArch_cross_injective (F : Type*) [Field F] [NumberField F] :
    Function.Injective (fun p : Cross F => toArch F (p, 0)) := by
  intro p q h
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (congrFun h i)
  · apply Subtype.ext
    funext i
    simpa [toArch] using congrArg Prod.snd (congrFun h i)

theorem raw_cross_action (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S) :
    ∃ α : S →* (Cross F ≃ₜ Cross F),
      ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
        ∀ p : Cross F, α g p =
          crossAffine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p := by
  obtain ⟨τ, hτ1, hτmul, hτformula⟩ :=
    KPCuspLogShape.upper_translation_cocycle F S D.upper D.E D.ratio D.ratioFormula
  let b : S → Cross F → Cross F := fun g =>
    crossAffine F hF D.E D.integralUnits (D.ratio g) (τ g)
  have hb1 (p : Cross F) : b 1 p = p := by
    ext i <;> simp [b, crossAffine, affine, embedding, hτ1]
  have hbmul (g k : S) (p : Cross F) : b (g * k) p = b g (b k p) := by
    apply Prod.ext
    · funext i
      dsimp [b, crossAffine, affine, embedding]
      simp only [map_mul, hτmul, Subgroup.coe_mul, Units.val_mul, map_add]
      ring
    · change p.2 + KPCuspLogShape.logarithm F hF D.E D.integralUnits
        (Additive.ofMul (D.ratio (g * k))) =
          (p.2 + KPCuspLogShape.logarithm F hF D.E D.integralUnits
            (Additive.ofMul (D.ratio k))) +
              KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul (D.ratio g))
      rw [map_mul, ofMul_mul, map_add]
      abel
  have hbcont (g : S) : Continuous (b g) := by
    unfold b crossAffine affine
    fun_prop
  let e : S → (Cross F ≃ₜ Cross F) := fun g => {
    toFun := b g
    invFun := b g⁻¹
    left_inv := fun p => by rw [← hbmul, inv_mul_cancel, hb1]
    right_inv := fun p => by rw [← hbmul, mul_inv_cancel, hb1]
    continuous_toFun := hbcont g
    continuous_invFun := hbcont g⁻¹ }
  refine ⟨{ toFun := e
            map_one' := by apply Homeomorph.ext; exact hb1
            map_mul' := fun g k => by apply Homeomorph.ext; exact hbmul g k }, ?_⟩
  intro g A hA _ p
  change b g p = _
  dsimp only [b]
  rw [hτformula g A hA]

theorem raw_cross_relation_iff (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (α : S →* (Cross F ≃ₜ Cross F))
    (hα : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      ∀ p : Cross F, α g p =
        crossAffine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p)
    (p q : Cross F) : crossRelation F S p q ↔ ∃ g : S, α g p = q := by
  have heq (g : S) (p : Cross F) :
      g • toArch F (p, 0) = toArch F (α g p, 0) := by
    obtain ⟨A, hA, hc⟩ := D.upper g g.property
    rw [hα g A hA hc]
    exact raw_actual_cross_action F hF S D g A hA hc p
  change MulAction.orbitRel S _ _ _ ↔ _
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, raw_toArch_cross_injective F ((heq g p).symm.trans hg)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, heq g p⟩

end DedekindZetaZeroFree.KPCuspChart

end

end

section
noncomputable section
open scoped Classical Matrix
namespace DedekindZetaZeroFree.KPCuspChart

section
variable (F : Type*) [Field F] [NumberField F]
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
variable (α : S →* (Cross F ≃ₜ Cross F))
variable (hα : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
  Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
  ∀ p : Cross F, α g p =
    crossAffine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p)
include hα

theorem raw_cross_action_shape (g : S) (p : Cross F) :
    (α g p).2 = p.2 +
      KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul (D.ratio g)) := by
  obtain ⟨A, hA, hc⟩ := D.upper g g.property
  rw [hα g A hA hc]
  rfl

theorem raw_cross_action_translation (v : D.L) (p : Cross F) :
    α (D.inclusion (Multiplicative.ofAdd v)) p = (p.1 + embedding F v, p.2) := by
  obtain ⟨A, hA, hc⟩ := D.upper _ (D.inclusion (Multiplicative.ofAdd v)).property
  obtain ⟨_, hd, ht⟩ := D.unipotentFormula v A hA
  have hn : A 1 1 ≠ 0 := by
    intro hz
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, hc, hz])
  have hv : A 0 1 / A 1 1 = (v : F) := by rw [ht, hd, mul_div_cancel_right₀ _ hn]
  have hr : D.ratio (D.inclusion (Multiplicative.ofAdd v)) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← D.exact]
    exact ⟨_, rfl⟩
  rw [hα _ A hA hc, hv, hr]
  ext i <;> simp [crossAffine, affine, embedding]

theorem raw_cross_action_torus
    (β : D.E →* (Torus F D.L ≃ₜ Torus F D.L))
    (hβ : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F) (x : Horizontal F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      β (D.ratio g) (QuotientAddGroup.mk x) = QuotientAddGroup.mk
        (fun i => embedding F ((D.ratio g : Fˣ) : F) i * x i +
          embedding F (A 0 1 / A 1 1) i))
    (g : S) (p : Cross F) :
    (QuotientAddGroup.mk (α g p).1 : Torus F D.L) = β (D.ratio g) (QuotientAddGroup.mk p.1) := by
  obtain ⟨A, hA, hc⟩ := D.upper g g.property
  rw [hα g A hA hc, hβ g A p.1 hA hc]
  rfl

theorem raw_cross_eq_of_torus_eq (x y : Horizontal F) (b : Shape F)
    (h : (QuotientAddGroup.mk x : Torus F D.L) = QuotientAddGroup.mk y) :
    (Quotient.mk (crossRelation F S) (x, b) : CrossQuotient F S) = Quotient.mk _ (y, b) := by
  have hm : y - x ∈ translationLattice F D.L := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_sub, h, sub_self]
  obtain ⟨v, hv, hvec⟩ := hm
  apply Quotient.sound
  apply (raw_cross_relation_iff F hF S D α hα _ _).mpr
  refine ⟨D.inclusion (Multiplicative.ofAdd (⟨v, hv⟩ : D.L)), ?_⟩
  rw [raw_cross_action_translation F hF S D α hα]
  apply Prod.ext
  · change x + embedding F v = y
    rw [hvec]
    abel
  · rfl

theorem raw_cross_quotient_open :
    IsOpenQuotientMap (Quotient.mk (crossRelation F S) : Cross F → CrossQuotient F S) := by
  letI := homeomorphAction α
  haveI : ContinuousConstSMul S (Cross F) := ⟨fun g => (α g).continuous⟩
  let e : Quotient (MulAction.orbitRel S (Cross F)) ≃ₜ CrossQuotient F S :=
    Homeomorph.Quotient.congrRight (fun p q => by
      rw [raw_cross_relation_iff F hF S D α hα]
      change p ∈ MulAction.orbit S q ↔ ∃ g : S, α g p = q
      rw [MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
      rfl)
  exact e.isOpenQuotientMap.comp MulAction.isOpenQuotientMap_quotientMk

def rawProjection : CrossQuotient F S → Base F hF D.E D.integralUnits :=
  Quotient.lift (fun p : Cross F => QuotientAddGroup.mk p.2) (by
    intro p q hpq
    obtain ⟨g, rfl⟩ := (raw_cross_relation_iff F hF S D α hα p q).mp hpq
    rw [raw_cross_action_shape F hF S D α hα, QuotientAddGroup.mk_add]
    have hz : (QuotientAddGroup.mk
        (KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul (D.ratio g))) :
        Base F hF D.E D.integralUnits) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul (D.ratio g), rfl⟩
    rw [hz, add_zero])

@[simp] theorem rawProjection_mk (p : Cross F) :
    rawProjection F hF S D α hα (Quotient.mk _ p) = QuotientAddGroup.mk p.2 := rfl

theorem rawProjection_continuous : Continuous (rawProjection F hF S D α hα) :=
  (QuotientAddGroup.continuous_mk.comp continuous_snd).quotient_lift _

def rawLift : Torus F D.L × Shape F → CrossQuotient F S := fun p =>
  Quotient.liftOn p.1 (fun x => Quotient.mk _ (x, p.2)) (fun x y h =>
    raw_cross_eq_of_torus_eq F hF S D α hα x y p.2 (Quotient.sound h))

@[simp] theorem rawLift_mk (x : Horizontal F) (b : Shape F) :
    rawLift F hF S D α hα (QuotientAddGroup.mk x, b) = Quotient.mk _ (x, b) := rfl

theorem rawLift_open : IsOpenQuotientMap (rawLift F hF S D α hα) := by
  have hq := (QuotientAddGroup.isOpenQuotientMap_mk (N := translationLattice F D.L)).prodMap
    (IsOpenQuotientMap.id (X := Shape F))
  exact hq.of_comp_iff.mp (raw_cross_quotient_open F hF S D α hα)

theorem rawProjection_lift (z : Torus F D.L) (b : Shape F) :
    rawProjection F hF S D α hα (rawLift F hF S D α hα (z, b)) = QuotientAddGroup.mk b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rfl

theorem rawLift_orbit_equivalence
    (β : D.E →* (Torus F D.L ≃ₜ Torus F D.L))
    (hβ : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F) (x : Horizontal F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      β (D.ratio g) (QuotientAddGroup.mk x) = QuotientAddGroup.mk
        (fun i => embedding F ((D.ratio g : Fˣ) : F) i * x i +
          embedding F (A 0 1 / A 1 1) i))
    (z z' : Torus F D.L) (b b' : Shape F) :
    rawLift F hF S D α hα (z, b) = rawLift F hF S D α hα (z', b') ↔
      ∃ u : D.E, β u z = z' ∧ b' = b +
        KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z'
  simp only [rawLift_mk, Quotient.eq]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (raw_cross_relation_iff F hF S D α hα _ _).mp h
    refine ⟨D.ratio g, ?_, ?_⟩
    · rw [← raw_cross_action_torus F hF S D α hα β hβ g (x, b), hg]
    · simpa only [hg] using (raw_cross_action_shape F hF S D α hα g (x, b))
  · rintro ⟨u, hu, hb⟩
    obtain ⟨g, rfl⟩ := D.surjective u
    have htor : (QuotientAddGroup.mk (α g (x, b)).1 : Torus F D.L) = QuotientAddGroup.mk y := by
      rw [raw_cross_action_torus F hF S D α hα β hβ, hu]
    have hs : (α g (x, b)).2 = b' :=
      (raw_cross_action_shape F hF S D α hα g (x, b)).trans hb.symm
    have he := raw_cross_eq_of_torus_eq F hF S D α hα (α g (x, b)).1 y b' htor
    have he' : (Quotient.mk (crossRelation F S) (x, b) : CrossQuotient F S) =
        Quotient.mk _ (α g (x, b)) :=
      Quotient.sound ((raw_cross_relation_iff F hF S D α hα _ _).mpr ⟨g, rfl⟩)
    apply Quotient.exact
    exact he'.trans (by simpa only [← hs] using he)
end
end DedekindZetaZeroFree.KPCuspChart

end

end

section
noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPCuspChart

private theorem finite_local_charts {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty Y] [CompactSpace Y] (f : X → Y)
    (hf : IsLocalHomeomorph f) (hs : Function.Surjective f) :
    ∃ (n : ℕ), 0 < n ∧ ∃ e : Fin n → OpenPartialHomeomorph X Y,
      (∀ i, f = e i) ∧ (∀ i, (e i).source.Nonempty) ∧
      (⋃ i, (e i).target) = Set.univ := by
  choose x hx using hs
  choose e he hfe using fun y => hf (x y)
  have hmem (y : Y) : y ∈ (e y).target := by
    have h := (e y).map_source (he y)
    rw [← hfe y, hx y] at h
    exact h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (e y).target)
    (fun y => (e y).open_target) (by
      intro y _
      exact Set.mem_iUnion.mpr ⟨y, hmem y⟩)
  have htn : t.Nonempty := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hy := ht (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨z, hz, _⟩ := hy
    exact ⟨z, hz⟩
  let a : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, by simpa using Finset.card_pos.mpr htn,
    fun i => e (a i).val, fun i => hfe _, fun i => ⟨x _, he _⟩, ?_⟩
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro y hy
  have hy' := ht hy
  simp only [Set.mem_iUnion] at hy'
  obtain ⟨z, hz, hyz⟩ := hy'
  exact Set.mem_iUnion.mpr ⟨a.symm ⟨z, hz⟩, by simpa using hyz⟩

structure RawShapeCover (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) where
  chartCount : ℕ
  positive_chartCount : 0 < chartCount
  shapeLift : Fin chartCount → Set (Shape F)
  open_shapeLift : ∀ i, IsOpen (shapeLift i)
  nonempty_shapeLift : ∀ i, (shapeLift i).Nonempty
  small_shapeLift : ∀ (i : Fin chartCount) (b b' : Shape F) (u : E),
    b ∈ shapeLift i → b' ∈ shapeLift i →
    b' = b + KPCuspLogShape.logarithm F hF E hE (Additive.ofMul u) →
    KPCuspLogShape.logarithm F hF E hE (Additive.ofMul u) = 0
  baseOpen : Fin chartCount → Set (Base F hF E hE)
  open_baseOpen : ∀ i, IsOpen (baseOpen i)
  baseOpen_formula : ∀ i, baseOpen i = QuotientAddGroup.mk '' shapeLift i
  cover : (⋃ i, baseOpen i) = Set.univ
  baseChart : ∀ i, shapeLift i ≃ₜ baseOpen i
  baseChart_formula : ∀ (i : Fin chartCount) (b : shapeLift i),
    (baseChart i b).val = QuotientAddGroup.mk b.val

theorem rawShapeCover_exists (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (hindex : (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex) :
    Nonempty (RawShapeCover F hF E hE) := by
  let Λ := KPCuspLogShape.logLattice F hF E hE
  obtain ⟨hdisc, _⟩ := (kp_cusp_log_unit_shape F hF E hE hindex).1
  letI := hdisc
  letI := (kp_cusp_log_unit_shape F hF E hE hindex).2.1
  let f : Shape F → Base F hF E hE := QuotientAddGroup.mk
  have hf : IsLocalHomeomorph f :=
    (Λ.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isLocalHomeomorph
  obtain ⟨n, hn, e, hfe, hne, hcover⟩ :=
    finite_local_charts f hf QuotientAddGroup.mk_surjective
  refine ⟨{
    chartCount := n
    positive_chartCount := hn
    shapeLift := fun i => (e i).source
    open_shapeLift := fun i => (e i).open_source
    nonempty_shapeLift := hne
    small_shapeLift := ?_
    baseOpen := fun i => (e i).target
    open_baseOpen := fun i => (e i).open_target
    baseOpen_formula := ?_
    cover := hcover
    baseChart := fun i => (e i).toHomeomorphSourceTarget
    baseChart_formula := ?_
  }⟩
  · intro i b b' u hb hb' h
    have hlog : KPCuspLogShape.logarithm F hF E hE (Additive.ofMul u) ∈
        Λ.toAddSubgroup := by
      exact AddMonoidHom.mem_range.mpr ⟨Additive.ofMul u, rfl⟩
    have heq : f b = f b' := by
      rw [h]
      change (QuotientAddGroup.mk b : Base F hF E hE) = QuotientAddGroup.mk (b + _)
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hlog, add_zero]
    rw [hfe i] at heq
    have hbb := (e i).injOn hb hb' heq
    rw [← hbb] at h
    exact add_left_cancel (h.symm.trans (add_zero b).symm)
  · intro i
    change (e i).target = f '' (e i).source
    rw [hfe i]
    exact (e i).image_source_eq_target.symm
  · intro i b
    change e i b.val = f b.val
    rw [hfe i]

end DedekindZetaZeroFree.KPCuspChart

end

end

section
noncomputable section
open scoped Classical
namespace DedekindZetaZeroFree.KPCuspChart

theorem raw_coarse_eq_iff (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (L : AddSubgroup F) (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (β : E →* (Torus F L ≃ₜ Torus F L)) (z z' : Torus F L) :
    coarseProjection F hF L E hE β z = coarseProjection F hF L E hE β z' ↔
      ∃ u : kernelUnits F hF E hE, β u.val z = z' := by
  letI := homeomorphAction (β.comp (kernelUnits F hF E hE).subtype)
  change Quotient.mk _ z = Quotient.mk _ z' ↔ _
  rw [Quotient.eq]
  change z ∈ MulAction.orbit (kernelUnits F hF E hE) z' ↔ _
  rw [MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  rfl

theorem raw_coarse_open (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (L : AddSubgroup F) (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (β : E →* (Torus F L ≃ₜ Torus F L)) :
    IsOpenQuotientMap (coarseProjection F hF L E hE β) := by
  letI := homeomorphAction (β.comp (kernelUnits F hF E hE).subtype)
  haveI : ContinuousConstSMul (kernelUnits F hF E hE) (Torus F L) :=
    ⟨fun u => (β u.val).continuous⟩
  exact MulAction.isOpenQuotientMap_quotientMk

section
variable (F : Type*) [Field F] [NumberField F]
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
variable (β : D.E →* (Torus F D.L ≃ₜ Torus F D.L))
variable (π : CrossQuotient F S → Base F hF D.E D.integralUnits)
variable (l : Torus F D.L × Shape F → CrossQuotient F S)
variable (hlopen : IsOpenQuotientMap l)
variable (hπl : ∀ z b, π (l (z,b)) = QuotientAddGroup.mk b)
variable (heq : ∀ z z' b b', l (z,b) = l (z',b') ↔ ∃ u : D.E,
  β u z = z' ∧ b' = b + KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u))
variable (V : Set (Shape F)) (W : Set (Base F hF D.E D.integralUnits))
variable (hV : IsOpen V) (hW : W = QuotientAddGroup.mk '' V)
variable (hsmall : ∀ b b' (u : D.E), b ∈ V → b' ∈ V →
  b' = b + KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u) →
  KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u) = 0)
include hπl heq hW

 def chartLift : Torus F D.L × V → {c : CrossQuotient F S // π c ∈ W} :=
  fun p => ⟨l (p.1, p.2.val), by rw [hπl, hW]; exact ⟨p.2.val, p.2.property, rfl⟩⟩

include hlopen in
private theorem chartLift_surjective : Function.Surjective (chartLift F hF S D π l hπl V W hW) := by
  intro c
  obtain ⟨⟨z, b⟩, hz⟩ := hlopen.surjective c.val
  have hb : (QuotientAddGroup.mk b : Base F hF D.E D.integralUnits) ∈ W := by
    rw [← hπl z b, hz]; exact c.property
  rw [hW] at hb
  obtain ⟨b', hb', hbb⟩ := hb
  have hm : b' - b ∈ (KPCuspLogShape.logLattice F hF D.E D.integralUnits).toAddSubgroup := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_sub, hbb, sub_self]
  obtain ⟨u, hu⟩ := hm
  have hbu : b' = b + KPCuspLogShape.logarithm F hF D.E D.integralUnits u := by rw [hu]; abel
  refine ⟨(β u.toMul z, ⟨b', hb'⟩), Subtype.ext ?_⟩
  change l (β u.toMul z, b') = c.val
  rw [← hz]
  exact ((heq z (β u.toMul z) b b').mpr ⟨u.toMul, rfl, hbu⟩).symm

include hsmall
 def coarseChartMap : CoarseFiber F hF D.L D.E D.integralUnits β × V →
    {c : CrossQuotient F S // π c ∈ W} := fun p =>
  Quotient.liftOn p.1 (fun z => chartLift F hF S D π l hπl V W hW (z,p.2)) (by
    intro z z' h
    have hc := (raw_coarse_eq_iff F hF D.L D.E D.integralUnits β z z').mp (Quotient.sound h)
    obtain ⟨u, hu⟩ := hc
    apply Subtype.ext
    exact (heq z z' p.2.val p.2.val).mpr ⟨u.val, hu, by rw [u.property, add_zero]⟩)

private theorem coarseChartMap_injective :
    Function.Injective (coarseChartMap F hF S D β π l hπl heq V W hW) := by
  rintro ⟨c,b⟩ ⟨c',b'⟩ h
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective c
  obtain ⟨z', rfl⟩ := Quotient.mk_surjective c'
  have hh : l (z,b.val) = l (z',b'.val) := congrArg Subtype.val h
  obtain ⟨u, hu, hb⟩ := (heq z z' b.val b'.val).mp hh
  have hz := hsmall b.val b'.val u b.property b'.property hb
  have hbb : b' = b := Subtype.ext (by simpa only [hz, add_zero] using hb)
  apply Prod.ext
  · exact (raw_coarse_eq_iff F hF D.L D.E D.integralUnits β z z').mpr ⟨⟨u,hz⟩,hu⟩
  · exact hbb.symm

include hlopen hV in

theorem raw_coarse_chart :
    ∃ e : CoarseFiber F hF D.L D.E D.integralUnits β × V ≃ₜ
      {c : CrossQuotient F S // π c ∈ W},
      ∀ (z : Torus F D.L) (b : V),
        (e (coarseProjection F hF D.L D.E D.integralUnits β z,b)).val = l (z,b.val) := by
  let f := coarseChartMap F hF S D β π l hπl heq V W hW
  let q : Torus F D.L × V → CoarseFiber F hF D.L D.E D.integralUnits β × V :=
    Prod.map (coarseProjection F hF D.L D.E D.integralUnits β) id
  have hq : IsOpenQuotientMap q := (raw_coarse_open F hF D.L D.E D.integralUnits β).prodMap .id
  have hcomp : f ∘ q = chartLift F hF S D π l hπl V W hW := rfl
  have hfcont : Continuous f := by
    apply hq.continuous_comp_iff.mp
    rw [hcomp]
    exact (hlopen.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hfopen : IsOpenMap f := by
    apply hq.isOpenMap_iff.mpr
    rw [hcomp]
    apply IsOpenMap.subtype_mk
    exact hlopen.isOpenMap.comp (IsOpenMap.id.prodMap hV.isOpenMap_subtype_val)
  have hfsurj : Function.Surjective f := by
    intro c
    obtain ⟨p, hp⟩ := chartLift_surjective F hF S D β π l hlopen hπl heq V W hW c
    exact ⟨q p,hp⟩
  let e := Equiv.ofBijective f ⟨coarseChartMap_injective F hF S D β π l hπl heq V W hW hsmall, hfsurj⟩
  exact ⟨e.toHomeomorphOfContinuousOpen hfcont hfopen, fun z b => rfl⟩
end
end DedekindZetaZeroFree.KPCuspChart

end

end

section
noncomputable section
open scoped Classical Matrix
open MeasureTheory
namespace DedekindZetaZeroFree.KPCuspChart

theorem finite_kernelUnits_of_logarithm
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) :
    Finite (kernelUnits F hF E hE) := by
  letI := KPCuspLogShape.finite_logarithm_ker F hF E hE
  refine Finite.of_injective
    (fun u : kernelUnits F hF E hE =>
      (⟨Additive.ofMul u.val, u.property⟩ : (KPCuspLogShape.logarithm F hF E hE).ker)) ?_
  intro u v huv
  have h : Additive.ofMul u.val = Additive.ofMul v.val := congrArg Subtype.val huv
  exact Subtype.ext (Additive.ofMul.injective h)

theorem compact_torus_of_lattice
    (F : Type*) [Field F] [NumberField F]
    (L : AddSubgroup F)
    (hdisc : DiscreteTopology (translationLattice F L).toIntSubmodule)
    (hlattice : letI := hdisc; IsZLattice ℝ (translationLattice F L).toIntSubmodule) :
    CompactSpace (Torus F L) := by
  letI := hdisc
  haveI := hlattice
  exact KPCuspLogShape.compact_quotient_of_isZLattice (translationLattice F L).toIntSubmodule

theorem compact_base_of_shape
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (hindex : (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex) :
    CompactSpace (Base F hF E hE) :=
  (DedekindZetaZeroFree.kp_cusp_log_unit_shape F hF E hE hindex).2.1

theorem finite_affine_bundle_atlas
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule)
    (hlattice : letI := hdisc; IsZLattice ℝ (translationLattice F D.L).toIntSubmodule) :
    Nonempty (GeometryData F hF S D) := by
  obtain ⟨β, hβ⟩ := raw_ratio_torus_action F S D
  obtain ⟨α, hα⟩ := raw_cross_action F hF S D
  obtain ⟨C⟩ := rawShapeCover_exists F hF D.E D.integralUnits D.unitIndex
  let π := rawProjection F hF S D α hα
  let l := rawLift F hF S D α hα
  have hlopen : IsOpenQuotientMap l := rawLift_open F hF S D α hα
  have hπl : ∀ z b, π (l (z,b)) = QuotientAddGroup.mk b :=
    rawProjection_lift F hF S D α hα
  have heq := rawLift_orbit_equivalence F hF S D α hα β hβ
  choose e he using fun i => raw_coarse_chart F hF S D β π l hlopen hπl heq
    (C.shapeLift i) (C.baseOpen i) (C.open_shapeLift i) (C.baseOpen_formula i)
    (C.small_shapeLift i)
  let A : AtlasData F hF S D β := {
    projection := π
    continuous_projection := rawProjection_continuous F hF S D α hα
    projection_formula := fun p => rfl
    lift := l
    continuous_lift := hlopen.continuous
    lift_formula := fun x b => rfl
    orbit_equivalence := heq
    chartCount := C.chartCount
    positive_chartCount := C.positive_chartCount
    shapeLift := C.shapeLift
    open_shapeLift := C.open_shapeLift
    nonempty_shapeLift := C.nonempty_shapeLift
    small_shapeLift := C.small_shapeLift
    baseOpen := C.baseOpen
    open_baseOpen := C.open_baseOpen
    baseOpen_formula := C.baseOpen_formula
    cover := C.cover
    baseChart := C.baseChart
    baseChart_formula := C.baseChart_formula
    coarseChart := e
    coarseChart_formula := he
    transitions := by
      intro i j b b' hbb
      have hm : b'.val - b.val ∈
          (KPCuspLogShape.logLattice F hF D.E D.integralUnits).toAddSubgroup := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        rw [QuotientAddGroup.mk_sub, hbb, sub_self]
      obtain ⟨u, hu⟩ := hm
      obtain ⟨g, hg⟩ := D.surjective u.toMul
      have hb : b'.val = b.val +
          KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul (D.ratio g)) := by
        rw [hg]
        change b'.val = b.val + KPCuspLogShape.logarithm F hF D.E D.integralUnits u
        rw [hu]
        abel
      exact ⟨g, hb, fun z => (heq z (β (D.ratio g) z) b.val b'.val).mpr
        ⟨D.ratio g, rfl, hb⟩⟩ }
  letI := compact_torus_of_lattice F D.L hdisc hlattice
  have hcompact : CompactSpace (CrossQuotient F S) := by
    obtain ⟨_, _, _, _, _, B, _, hB, hcover, _⟩ :=
      kp_cusp_log_unit_shape F hF D.E D.integralUnits D.unitIndex
    have hc := (isCompact_univ (X := Torus F D.L)).prod hB
    have hfull : l '' ((Set.univ : Set (Torus F D.L)) ×ˢ parallelepiped B) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro c
      obtain ⟨⟨z,b⟩, rfl⟩ := hlopen.surjective c
      obtain ⟨u, hu⟩ := hcover b
      have hshift : b - KPCuspLogShape.logarithm F hF D.E D.integralUnits
          (Additive.ofMul u) = b +
            KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u⁻¹) := by
        change b - KPCuspLogShape.logarithm F hF D.E D.integralUnits
          (Additive.ofMul u) = b +
            KPCuspLogShape.logarithm F hF D.E D.integralUnits (-Additive.ofMul u)
        rw [map_neg, sub_eq_add_neg]
      refine ⟨(β u⁻¹ z, b - KPCuspLogShape.logarithm F hF D.E D.integralUnits
        (Additive.ofMul u)), ⟨Set.mem_univ _, hu⟩, ?_⟩
      exact ((heq z (β u⁻¹ z) b _).mpr ⟨u⁻¹, rfl, hshift⟩).symm
    exact ⟨hfull ▸ hc.image hlopen.continuous⟩
  exact ⟨{
    compact_torus := inferInstance
    compact_base := compact_base_of_shape F hF D.E D.integralUnits D.unitIndex
    finite_isotropy := finite_kernelUnits_of_logarithm F hF D.E D.integralUnits
    torusAction := β
    torusAction_formula := hβ
    atlas := A
    compact_cross := hcompact
    crossAction := α
    crossAction_formula := hα }⟩

end DedekindZetaZeroFree.KPCuspChart

end

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.SiegelReduction.CompactComplement
section






noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

theorem isOpenMap_action (g : KPCuspArithmetic.PGL2 F) : IsOpenMap (action F g) := by
  apply IsOpenMap.of_inverse (continuous_action F g⁻¹)
  · intro z
    change g • (g⁻¹ • z) = z
    exact smul_inv_smul g z
  · intro z
    change g⁻¹ • (g • z) = z
    exact inv_smul_smul g z

theorem isOpen_highCusp (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    IsOpen (highCusp F σ T) := by
  apply isOpenMap_action F σ
  apply isOpen_lt continuous_const
  unfold KPCuspLogShape.meanHeight
  fun_prop

theorem isOpenMap_projection (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) :
    IsOpenMap (projection F Γ) := by
  letI : ContinuousConstSMul Γ (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun g => continuous_action F (g : KPCuspArithmetic.PGL2 F)⟩
  exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap

theorem isOpen_projected_highCusps {n : ℕ}
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (σ : Fin n → KPCuspArithmetic.PGL2 F) (T : ℝ) :
    IsOpen (⋃ a : Fin n, projection F Γ '' highCusp F (σ a) T) := by
  apply isOpen_iUnion
  intro a
  exact isOpenMap_projection F Γ _ (isOpen_highCusp F (σ a) T)

theorem meanHeight_box_coordinate (hd : 0 < KPCuspLogShape.dimension F)
    (x : Fin (KPCuspLogShape.dimension F) → ℂ)
    (b : KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)) (t : ℝ) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (fun i => (x i, t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) = t := by
  have hb := b.property
  change (∑ i, (b : Fin (KPCuspLogShape.dimension F) → ℝ) i) = 0 at hb
  simp only [KPCuspLogShape.meanHeight, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb, add_zero]
  exact mul_div_cancel_left₀ t (by exact_mod_cast ne_of_gt hd)

theorem projection_action (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (γ : Γ)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    projection F Γ (action F (γ : KPCuspArithmetic.PGL2 F) z) = projection F Γ z := by
  apply Quotient.sound
  exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨γ, rfl⟩)

theorem isCompact_complement_of_cover {n : ℕ}
    (hd : 0 < KPCuspLogShape.dimension F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (σ : Fin n → KPCuspArithmetic.PGL2 F)
    (P : Fin n → Set (Fin (KPCuspLogShape.dimension F) → ℂ))
    (B : Fin n → Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)))
    (hP : ∀ a, IsCompact (P a)) (hB : ∀ a, IsCompact (B a)) (t₀ T : ℝ)
    (hcover : ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
      ∃ (γ : Γ) (a : Fin n) (w : KPArch.Space (KPCuspLogShape.dimension F)),
        w ∈ box F (P a) (B a) (Set.Ici t₀) ∧
        z = action F (γ : KPCuspArithmetic.PGL2 F) (action F (σ a) w)) :
    IsCompact ((Set.univ : Set (OrbitQuotient F Γ)) \
      (⋃ a : Fin n, projection F Γ '' highCusp F (σ a) T)) := by
  apply (isCompact_projected_truncated_boxes F Γ σ P B hP hB t₀ T).of_isClosed_subset
  · have he : (Set.univ : Set (OrbitQuotient F Γ)) \
        (⋃ a : Fin n, projection F Γ '' highCusp F (σ a) T) =
        (⋃ a : Fin n, projection F Γ '' highCusp F (σ a) T)ᶜ := by
      ext p
      exact and_iff_right (Set.mem_univ p)
    rw [he]
    exact (isOpen_projected_highCusps F Γ σ T).isClosed_compl
  · intro p hp
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨γ, a, w, hw, hz⟩ := hcover z
    rcases hw with ⟨x, hx, b, hb, t, ht, rfl⟩
    have htT : t ≤ T := by
      by_contra hn
      have hhigh : action F (σ a)
          (fun i => (x i, t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) ∈
          highCusp F (σ a) T := by
        refine ⟨_, ?_, rfl⟩
        change T < KPCuspLogShape.meanHeight _ _
        rw [meanHeight_box_coordinate F hd]
        exact lt_of_not_ge hn
      apply hp.2
      apply Set.mem_iUnion.mpr
      refine ⟨a, _, hhigh, ?_⟩
      change projection F Γ _ = projection F Γ z
      rw [hz, projection_action]
    refine ⟨action F (σ a)
      (fun i => (x i, t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)), ?_, ?_⟩
    · apply Set.mem_iUnion.mpr
      exact ⟨a, _, ⟨x, hx, b, hb, t, ⟨ht, htT⟩, rfl⟩, rfl⟩
    · change projection F Γ _ = projection F Γ z
      rw [hz, projection_action]

end DedekindZetaZeroFree.KPCuspSiegel

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Hyperbolic.DivergenceIsometry
section






noncomputable section
open scoped ContDiff BigOperators
open Filter Topology

namespace DedekindZetaZeroFree.HyperbolicChart

private theorem metric_derivative_injective (d : ℕ) (ψ : Space d → Space d) (x : Space d)
    (hm : ∀ u v : Space d, metric d (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = metric d x u v) :
    Function.Injective (fderiv ℝ ψ x) := by
  intro u v huv
  have hw := hm (u-v) (u-v)
  have hz : fderiv ℝ ψ x (u-v) = 0 := by rw [map_sub, huv, sub_self]
  rw [hz, ← CotangentLogCoframe.inner_C, ← CotangentLogCoframe.inner_C] at hw
  have he : CotangentLogCoframe.C d x (u-v) = 0 := by simpa only [map_zero, inner_zero_left, inner_self_eq_zero] using hw.symm
  have he' : u-v = 0 := (CotangentLogCoframe.C d x).injective (he.trans (map_zero _).symm)
  exact sub_eq_zero.mp he'
private theorem derivative_equiv (d : ℕ) (ψ : Space d → Space d) (x : Space d)
    (hm : ∀ u v : Space d, metric d (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = metric d x u v) :
    ∃ J : Space d ≃L[ℝ] Space d, J.toContinuousLinearMap = fderiv ℝ ψ x := by
  have hi := metric_derivative_injective d ψ x hm
  have hs : Function.Surjective (fderiv ℝ ψ x) := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ x) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩
private theorem coordinate_trace (d : ℕ) (A : Space d → Space d) (x : Space d)
    (hA : DifferentiableAt ℝ A x) :
    (∑ i : Fin d, ∑ k : Fin 3,
      fderiv ℝ (fun y => A y (i,k)) x (coordinateVector d i k)) =
      LinearMap.trace ℝ (Space d) (fderiv ℝ A x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr,
    EuclideanSpace.basisFun_repr, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (i,k)).hasFDerivAt (x := A x)).comp x hA.hasFDerivAt
  rw [show (fun y => A y (i,k)) = (EuclideanSpace.proj (𝕜 := ℝ) (i,k)) ∘ A from rfl,
    hp.fderiv]
  apply congrArg (fun u : Space d => fderiv ℝ A x u (i,k))
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext j
  simp [coordinateVector, EuclideanSpace.single, PiLp.single_apply, eq_comm]
private theorem trace_pushforward (d : ℕ) (ψ A B : Space d → Space d) (x : Space d)
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B (ψ x))
    (J : Space d ≃L[ℝ] Space d) (hJ : J.toContinuousLinearMap = fderiv ℝ ψ x)
    (hpush : (B ∘ ψ) =ᶠ[𝓝 x] fun y => fderiv ℝ ψ y (A y)) :
    LinearMap.trace ℝ (Space d) (fderiv ℝ B (ψ x)).toLinearMap =
      LinearMap.trace ℝ (Space d) (fderiv ℝ A x).toLinearMap +
      LinearMap.trace ℝ (Space d)
        (J.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ ψ) x (A x))).toLinearMap := by
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) x := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf := hψ2.hasFDerivAt.clm_apply hA.hasFDerivAt
  have he : (fderiv ℝ B (ψ x)).comp (fderiv ℝ ψ x) =
      (fderiv ℝ ψ x).comp (fderiv ℝ A x) +
        (fderiv ℝ (fderiv ℝ ψ) x).flip (A x) := by
    rw [← fderiv_comp x hB hψd, hpush.fderiv_eq, hf.fderiv]
  have hs (u : Space d) : fderiv ℝ (fderiv ℝ ψ) x u (A x) =
      fderiv ℝ (fderiv ℝ ψ) x (A x) u :=
    (hψ.isSymmSndFDerivAt (by norm_num)).eq u (A x)
  have he' : (fderiv ℝ B (ψ x)).comp J.toContinuousLinearMap =
      J.toContinuousLinearMap.comp (fderiv ℝ A x) + fderiv ℝ (fderiv ℝ ψ) x (A x) := by
    rw [hJ, he]
    congr 1
    apply ContinuousLinearMap.ext
    intro u
    exact hs u
  have hc : fderiv ℝ B (ψ x) =
      (J.toContinuousLinearMap.comp (fderiv ℝ A x)).comp J.symm.toContinuousLinearMap +
      (fderiv ℝ (fderiv ℝ ψ) x (A x)).comp J.symm.toContinuousLinearMap := by
    have hec := congrArg (fun M : Space d →L[ℝ] Space d => M.comp J.symm.toContinuousLinearMap) he'
    simpa [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
      ContinuousLinearEquiv.comp_coe] using hec
  rw [hc, ContinuousLinearMap.toLinearMap_add, map_add]
  have hconj : LinearMap.trace ℝ (Space d)
      ((J.toContinuousLinearMap.comp (fderiv ℝ A x)).comp J.symm.toContinuousLinearMap).toLinearMap =
        LinearMap.trace ℝ (Space d) (fderiv ℝ A x).toLinearMap := by
    simp only [ContinuousLinearMap.toLinearMap_comp]
    rw [LinearMap.trace_comp_comm']
    simp
  rw [hconj]
  congr 1
  exact LinearMap.trace_comp_comm' _ _

private theorem metric_fderiv (d : ℕ) (p u v a : Space d) :
    fderiv ℝ (fun y => metric d y u v) p a =
      ∑ i : Fin d, -2 * a (i,2) * Real.exp (-2 * p (i,2)) *
        (u (i,0) * v (i,0) + u (i,1) * v (i,1)) := by
  have hf (i : Fin d) : HasFDerivAt (fun y : Space d =>
      u (i,2) * v (i,2) + Real.exp (-2 * y (i,2)) *
        (u (i,0) * v (i,0) + u (i,1) * v (i,1)))
      ((Real.exp (-2 * p (i,2)) * (-2) * (u (i,0) * v (i,0) + u (i,1) * v (i,1))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (i,2))) p := by
    convert (((EuclideanSpace.proj (𝕜 := ℝ) (i,2)).hasFDerivAt (x := p)).const_mul (-2)).exp.mul_const
      (u (i,0) * v (i,0) + u (i,1) * v (i,1)) |>.const_add (u (i,2) * v (i,2)) using 1 <;>
      simp [smul_smul, mul_assoc, mul_comm, mul_left_comm]

  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hf i)
  have hs' : HasFDerivAt (fun y : Space d => metric d y u v)
      (∑ i : Fin d, (Real.exp (-2 * p (i,2)) * (-2) * (u (i,0) * v (i,0) + u (i,1) * v (i,1))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (i,2))) p := by
    convert hs using 1
    funext y
    simp only [Finset.sum_apply, metric]
  rw [hs'.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (Real.exp (-2 * p (i,2)) * (-2) * (u (i,0) * v (i,0) + u (i,1) * v (i,1))) * a (i,2) = _
  ring

private theorem metric_variable_derivative (d : ℕ) (z u v : Space d → Space d) (x a : Space d)
    (hz : DifferentiableAt ℝ z x) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => metric d (z y) (u y) (v y)) x a =
      fderiv ℝ (fun y => metric d y (u x) (v x)) (z x) (fderiv ℝ z x a) +
      metric d (z x) (fderiv ℝ u x a) (v x) + metric d (z x) (u x) (fderiv ℝ v x a) := by
  have hc (f : Space d → Space d) (hf : DifferentiableAt ℝ f x) (k : Fin d × Fin 3) :
      DifferentiableAt ℝ (fun y => f y k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x hf
  have hd (f : Space d → Space d) (hf : DifferentiableAt ℝ f x) (k : Fin d × Fin 3) :
      fderiv ℝ (fun y => f y k) x a = fderiv ℝ f x a k := by
    rw [show (fun y => f y k) = (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ f from rfl,
      fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt hf,
      ContinuousLinearMap.fderiv]
    rfl
  have he (i : Fin d) : DifferentiableAt ℝ (fun y => Real.exp (-2 * z y (i,2))) x :=
    ((hc z hz (i,2)).const_mul (-2)).exp
  have hed (i : Fin d) : fderiv ℝ (fun y => Real.exp (-2 * z y (i,2))) x a =
      Real.exp (-2 * z x (i,2)) * (-2 * fderiv ℝ z x a (i,2)) := by
    rw [fderiv_exp ((hc z hz (i,2)).const_mul (-2)), fderiv_const_mul (hc z hz (i,2)) (-2)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hd z hz]
  have hf (i : Fin d) : DifferentiableAt ℝ (fun y : Space d =>
      u y (i,2) * v y (i,2) + Real.exp (-2 * z y (i,2)) *
        (u y (i,0) * v y (i,0) + u y (i,1) * v y (i,1))) x :=
    ((hc u hu (i,2)).mul (hc v hv (i,2))).add
      ((he i).mul (((hc u hu (i,0)).mul (hc v hv (i,0))).add ((hc u hu (i,1)).mul (hc v hv (i,1)))))
  rw [metric_fderiv]
  unfold metric
  rw [show (fun y => ∑ i : Fin d, (u y (i,2) * v y (i,2) + Real.exp (-2 * z y (i,2)) *
      (u y (i,0) * v y (i,0) + u y (i,1) * v y (i,1)))) =
      ∑ i : Fin d, fun y => u y (i,2) * v y (i,2) + Real.exp (-2 * z y (i,2)) *
      (u y (i,0) * v y (i,0) + u y (i,1) * v y (i,1)) from by funext y; simp only [Finset.sum_apply]]
  rw [fderiv_sum (fun i _ => hf i)]
  simp only [ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hvd (f : Space d → Space d) (hf : DifferentiableAt ℝ f x) (k : Fin d × Fin 3) :
      HasFDerivAt (fun y => f y k) ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hf.hasFDerivAt
  have hder := ((hvd u hu (i,2)).mul (hvd v hv (i,2))).add
    (((((hvd z hz (i,2)).const_mul (-2)).exp)).mul
      (((hvd u hu (i,0)).mul (hvd v hv (i,0))).add ((hvd u hu (i,1)).mul (hvd v hv (i,1)))))
  dsimp only [Pi.add_def, Pi.mul_def] at hder
  rw [hder.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply]
  simp only [EuclideanSpace.proj, PiLp.proj_apply, WithLp.ofLp_toLp]
  ring

private theorem differentiated_metric (d : ℕ) (ψ : Space d → Space d) (x a u v : Space d)
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hm : ∀ᶠ y in nhds x, ∀ u v : Space d,
      metric d (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) = metric d y u v) :
    (∑ i : Fin d, -2 * (fderiv ℝ ψ x a) (i,2) * Real.exp (-2 * ψ x (i,2)) *
        ((fderiv ℝ ψ x u) (i,0) * (fderiv ℝ ψ x v) (i,0) +
          (fderiv ℝ ψ x u) (i,1) * (fderiv ℝ ψ x v) (i,1))) +
      metric d (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a u) (fderiv ℝ ψ x v) +
      metric d (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ (fderiv ℝ ψ) x a v) =
    ∑ i : Fin d, -2 * a (i,2) * Real.exp (-2 * x (i,2)) *
      (u (i,0) * v (i,0) + u (i,1) * v (i,1)) := by
  have hψd := hψ.differentiableAt (by norm_num)
  have hψ2 := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y u) x := hψ2.clm_apply (differentiableAt_const _)
  have hv : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y v) x := hψ2.clm_apply (differentiableAt_const _)
  have hdu : fderiv ℝ (fun y => fderiv ℝ ψ y u) x a = fderiv ℝ (fderiv ℝ ψ) x a u := by
    rw [(hψ2.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv]
    simp
  have hdv : fderiv ℝ (fun y => fderiv ℝ ψ y v) x a = fderiv ℝ (fderiv ℝ ψ) x a v := by
    rw [(hψ2.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
    simp
  have hg : (fun y => metric d (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v)) =ᶠ[nhds x]
      fun y => metric d y u v := hm.mono (fun y hy => hy u v)
  have he := congrArg (fun D : Space d →L[ℝ] ℝ => D a) (hg.fderiv_eq (𝕜 := ℝ))
  rw [metric_variable_derivative d ψ (fun y => fderiv ℝ ψ y u) (fun y => fderiv ℝ ψ y v)
    x a hψd hu hv, metric_fderiv, metric_fderiv, hdu, hdv] at he
  exact he

private theorem basis_coord_square (d : ℕ) (q : Space d ≃ₗᵢ[ℝ] Space d) (j : Fin d × Fin 3) :
    (∑ k : Fin d × Fin 3, (q (EuclideanSpace.basisFun _ ℝ k) j)^2) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).map q
  have h := b.sum_sq_inner_right (EuclideanSpace.single j 1)
  have hi (k : Fin d × Fin 3) : inner ℝ (b k) (EuclideanSpace.single j 1) = q (EuclideanSpace.basisFun _ ℝ k) j := by
    simp [b, EuclideanSpace.inner_single_right]
  simpa only [hi, PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow] using h
private theorem sum_metric_variation (d : ℕ) (p a : Space d) (q : Space d ≃ₗᵢ[ℝ] Space d) :
    (∑ k : Fin d × Fin 3, ∑ i : Fin d, -2 * a (i,2) * Real.exp (-2 * p (i,2)) *
      ((CotangentLogCoframe.H d p (q (EuclideanSpace.basisFun _ ℝ k))) (i,0)^2 +
        (CotangentLogCoframe.H d p (q (EuclideanSpace.basisFun _ ℝ k))) (i,1)^2)) =
      -4 * ∑ i : Fin d, a (i,2) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [(CotangentLogCoframe.H_apply d p _ i).1, (CotangentLogCoframe.H_apply d p _ i).2.1, mul_pow,
    Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [basis_coord_square d q (i,1), basis_coord_square d q (i,2)]
  have he : Real.exp (-2 * p (i,2)) * Real.exp (p (i,2)) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  calc _ = -4 * a (i,2) * (Real.exp (-2 * p (i,2)) * Real.exp (p (i,2)) ^ 2) := by ring
       _ = _ := by rw [he, mul_one]
private theorem sum_metric_trace (d : ℕ) (p : Space d) (L : Space d →L[ℝ] Space d)
    (q : Space d ≃ₗᵢ[ℝ] Space d) :
    (∑ k : Fin d × Fin 3, metric d p
      (L (CotangentLogCoframe.H d p (q (EuclideanSpace.basisFun _ ℝ k))))
      (CotangentLogCoframe.H d p (q (EuclideanSpace.basisFun _ ℝ k)))) =
        LinearMap.trace ℝ (Space d) L.toLinearMap := by
  let e := q.toContinuousLinearEquiv.trans (CotangentLogCoframe.H d p)
  let N := e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)
  have ht : LinearMap.trace ℝ (Space d) N.toLinearMap = LinearMap.trace ℝ (Space d) L.toLinearMap := by
    dsimp only [N]
    simp only [ContinuousLinearMap.toLinearMap_comp]
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    simp
  rw [← ht, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr,
    EuclideanSpace.basisFun_repr]
  apply Finset.sum_congr rfl
  intro k _
  rw [← CotangentLogCoframe.inner_C]
  simp only [CotangentLogCoframe.H, ContinuousLinearEquiv.apply_symm_apply]
  have he : (N (EuclideanSpace.basisFun _ ℝ k)) k =
      inner ℝ (q (EuclideanSpace.basisFun _ ℝ k))
        (CotangentLogCoframe.C d p (L (CotangentLogCoframe.H d p (q (EuclideanSpace.basisFun _ ℝ k))))) := by
    rw [← EuclideanSpace.basisFun_repr, OrthonormalBasis.repr_apply_apply]
    dsimp [N, e]
    rw [← q.inner_map_map]
    simp [CotangentLogCoframe.H]
  change inner ℝ _ _ = N (EuclideanSpace.basisFun _ ℝ k) k
  rw [he, real_inner_comm]
  rfl

set_option maxHeartbeats 1000000 in
private theorem metric_hessian_trace (d : ℕ) (ψ : Space d → Space d) (x a : Space d)
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hm : ∀ᶠ y in nhds x, ∀ u v : Space d,
      metric d (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) = metric d y u v)
    (J : Space d ≃L[ℝ] Space d) (hJ : J.toContinuousLinearMap = fderiv ℝ ψ x) :
    LinearMap.trace ℝ (Space d) (J.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ ψ) x a)).toLinearMap =
      2 * (∑ i : Fin d, fderiv ℝ ψ x a (i,2)) - 2 * ∑ i : Fin d, a (i,2) := by
  let Q : Space d →L[ℝ] Space d := (CotangentLogCoframe.C d (ψ x)).toContinuousLinearMap.comp
    (J.toContinuousLinearMap.comp (CotangentLogCoframe.H d x).toContinuousLinearMap)
  have hqi (u v : Space d) : inner ℝ (Q u) (Q v) = inner ℝ u v := by
    change inner ℝ (CotangentLogCoframe.C d (ψ x) (J (CotangentLogCoframe.H d x u)))
      (CotangentLogCoframe.C d (ψ x) (J (CotangentLogCoframe.H d x v))) = _
    rw [CotangentLogCoframe.inner_C]
    change metric d (ψ x) (J.toContinuousLinearMap (CotangentLogCoframe.H d x u))
      (J.toContinuousLinearMap (CotangentLogCoframe.H d x v)) = _
    rw [hJ, (hm.self_of_nhds) _ _, ← CotangentLogCoframe.inner_C]
    simp [CotangentLogCoframe.H]
  let q : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.ofSurjective
    { toLinearMap := Q.toLinearMap
      norm_map' := (LinearMap.norm_map_iff_inner_map_map Q).2 hqi }
    (by
      apply LinearMap.surjective_of_injective
      intro u v huv
      change Q u = Q v at huv
      have h := hqi (u-v) (u-v)
      rw [map_sub, huv, sub_self, inner_zero_left] at h
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h.symm))
  have hq (u : Space d) : q u = Q u := rfl
  let basis := EuclideanSpace.basisFun (Fin d × Fin 3) ℝ
  let E := fun k => CotangentLogCoframe.H d x (basis k)
  let L := J.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ ψ) x a)
  have he (k : Fin d × Fin 3) : fderiv ℝ ψ x (E k) = CotangentLogCoframe.H d (ψ x) (q (basis k)) := by
    rw [hq]
    simp [Q, E, CotangentLogCoframe.H, hJ]
  have hL (k : Fin d × Fin 3) : fderiv ℝ (fderiv ℝ ψ) x a (E k) = fderiv ℝ ψ x (L (E k)) := by
    dsimp only [L, ContinuousLinearMap.comp_apply]
    rw [← hJ]
    simp
  have hterm (k : Fin d × Fin 3) :
      (∑ i : Fin d, -2 * (fderiv ℝ ψ x a) (i,2) * Real.exp (-2 * ψ x (i,2)) *
        ((CotangentLogCoframe.H d (ψ x) (q (basis k))) (i,0)^2 +
          (CotangentLogCoframe.H d (ψ x) (q (basis k))) (i,1)^2)) +
        2 * metric d x (L (E k)) (E k) =
      ∑ i : Fin d, -2 * a (i,2) * Real.exp (-2 * x (i,2)) * ((E k) (i,0)^2 + (E k) (i,1)^2) := by
    have ht := differentiated_metric d ψ x a (E k) (E k) hψ hm
    rw [hL, he] at ht
    have he' := he k
    rw [← he'] at ht
    rw [(hm.self_of_nhds) _ _, (hm.self_of_nhds) _ _] at ht
    have hcomm : metric d x (E k) (L (E k)) = metric d x (L (E k)) (E k) := by
      rw [← CotangentLogCoframe.inner_C, ← CotangentLogCoframe.inner_C, real_inner_comm]
    rw [hcomm] at ht
    rw [he] at ht
    have hsum : ∀ r m : ℝ, r + m + m = r + 2 * m := by intros; ring
    simpa only [pow_two, hsum] using ht
  have hs := congrArg (fun f : (Fin d × Fin 3) → ℝ => ∑ k, f k) (funext hterm)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [sum_metric_variation] at hs
  have htrace : (∑ k : Fin d × Fin 3, metric d x (L (E k)) (E k)) =
      LinearMap.trace ℝ (Space d) L.toLinearMap :=
    sum_metric_trace d x L (LinearIsometryEquiv.refl ℝ (Space d))
  rw [htrace] at hs
  have hsource : (∑ k : Fin d × Fin 3, ∑ i : Fin d,
      -2 * a (i,2) * Real.exp (-2 * x (i,2)) * ((E k) (i,0)^2 + (E k) (i,1)^2)) =
      -4 * ∑ i : Fin d, a (i,2) := by
    exact sum_metric_variation d x a (LinearIsometryEquiv.refl ℝ (Space d))
  rw [hsource] at hs
  dsimp only [L] at hs
  linarith

theorem real_divergence_isometry (d : ℕ) (ψ A B : Space d → Space d) (x : Space d)
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B (ψ x))
    (hmetric : ∀ᶠ y in nhds x, ∀ u v : Space d,
      metric d (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) = metric d y u v)
    (hpush : (B ∘ ψ) =ᶠ[nhds x] (fun y => fderiv ℝ ψ y (A y))) :
    (∑ i : Fin d, (-(fderiv ℝ (fun y : Space d => B y (i, 2)) (ψ x) (coordinateVector d i 2)) +
      2 * B (ψ x) (i, 2) - fderiv ℝ (fun y : Space d => B y (i, 0)) (ψ x) (coordinateVector d i 0) -
      fderiv ℝ (fun y : Space d => B y (i, 1)) (ψ x) (coordinateVector d i 1))) =
    ∑ i : Fin d, (-(fderiv ℝ (fun y : Space d => A y (i, 2)) x (coordinateVector d i 2)) +
      2 * A x (i, 2) - fderiv ℝ (fun y : Space d => A y (i, 0)) x (coordinateVector d i 0) -
      fderiv ℝ (fun y : Space d => A y (i, 1)) x (coordinateVector d i 1)) := by
  have hAd := hA.differentiableAt (by norm_num)
  have hBd := hB.differentiableAt (by norm_num)
  obtain ⟨J,hJ⟩ := derivative_equiv d ψ x hmetric.self_of_nhds
  have ht := trace_pushforward d ψ A B x hψ hAd hBd J hJ hpush
  rw [metric_hessian_trace d ψ x (A x) hψ hmetric J hJ] at ht
  have hp : B (ψ x) = fderiv ℝ ψ x (A x) := hpush.self_of_nhds
  rw [← hp] at ht
  have hdiv (f : Space d → Space d) (p : Space d) (hf : DifferentiableAt ℝ f p) :
      (∑ i : Fin d, (-(fderiv ℝ (fun y : Space d => f y (i,2)) p (coordinateVector d i 2)) +
        2 * f p (i,2) - fderiv ℝ (fun y : Space d => f y (i,0)) p (coordinateVector d i 0) -
        fderiv ℝ (fun y : Space d => f y (i,1)) p (coordinateVector d i 1))) =
      -LinearMap.trace ℝ (Space d) (fderiv ℝ f p).toLinearMap + 2 * ∑ i : Fin d, f p (i,2) := by
    rw [← coordinate_trace d f p hf, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_three]
    ring
  rw [hdiv B (ψ x) hBd, hdiv A x hAd]
  linarith

end DedekindZetaZeroFree.HyperbolicChart

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.SymmetricSpaces.QuaternionicMobius.LaplacianNaturality
section






noncomputable section
open scoped ContDiff BigOperators
open Filter Topology
namespace DedekindZetaZeroFree.KPShift68LaplacianInvariant
open HyperbolicChart
 def realGrad (d : ℕ) (f : Space d → ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun ik => (if ik.2 = 2 then 1 else Real.exp (2 * x (ik.1,2))) *
    fderiv ℝ f x (coordinateVector d ik.1 ik.2))
private theorem vector_expansion (d : ℕ) (u : Space d) :
    (∑ i : Fin d, ∑ k : Fin 3, u (i,k) • coordinateVector d i k) = u := by
  ext j
  simp [coordinateVector, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single j.1]
  · rw [Finset.sum_eq_single j.2]
    · simp
    · intro k _ hk
      simp [hk, Ne.symm hk, Prod.ext_iff]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k _
    simp [hi, Ne.symm hi, Prod.ext_iff]
  · simp
private theorem realGrad_duality (d : ℕ) (f : Space d → ℝ) (x u : Space d) :
    metric d x (realGrad d f x) u = fderiv ℝ f x u := by
  have he (i : Fin d) : Real.exp (-2 * x (i,2)) * Real.exp (2 * x (i,2)) = 1 := by
    rw [← Real.exp_add, show -2 * x (i,2) + 2 * x (i,2) = 0 by ring, Real.exp_zero]
  conv_rhs => rw [← vector_expansion d u]
  rw [map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  unfold metric realGrad
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp only [WithLp.ofLp_toLp, if_pos (show (2 : Fin 3) = 2 from rfl), ite_true,
    if_neg (by decide : ¬((0 : Fin 3) = 2)), if_neg (by decide : ¬((1 : Fin 3) = 2)), one_mul]
  calc _ = fderiv ℝ f x (coordinateVector d i 2) * u (i,2) +
      (Real.exp (-2 * x (i,2)) * Real.exp (2 * x (i,2))) *
        (fderiv ℝ f x (coordinateVector d i 0) * u (i,0) + fderiv ℝ f x (coordinateVector d i 1) * u (i,1)) := by ring
       _ = _ := by rw [he]; ring
private theorem realGrad_smoothAt (d : ℕ) (f : Space d → ℝ) (x : Space d)
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (realGrad d f) x := by
  apply (contDiffAt_piLp 2).mpr
  intro k
  dsimp only [realGrad, WithLp.ofLp_toLp]
  apply ContDiffAt.mul
  · split_ifs <;> fun_prop
  · exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
private theorem metric_separates (d : ℕ) (x v w : Space d)
    (h : ∀ u, metric d x v u = metric d x w u) : v = w := by
  have he : ∀ u, inner ℝ (CotangentLogCoframe.C d x v) (CotangentLogCoframe.C d x u) =
      inner ℝ (CotangentLogCoframe.C d x w) (CotangentLogCoframe.C d x u) := by
    intro u
    simpa only [CotangentLogCoframe.inner_C] using h u
  apply (CotangentLogCoframe.C d x).injective
  apply ext_inner_right ℝ
  intro u
  simpa [CotangentLogCoframe.H] using he (CotangentLogCoframe.H d x u)
private theorem realGrad_pushforward (d : ℕ) (ψ : Space d → Space d)
    (hψ : ContDiff ℝ ∞ ψ) (hm : ∀ x u v, metric d (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = metric d x u v)
    (f : Space d → ℝ) (x : Space d) (hf : DifferentiableAt ℝ f (ψ x)) :
    realGrad d f (ψ x) = fderiv ℝ ψ x (realGrad d (f ∘ ψ) x) := by
  have hi : Function.Injective (fderiv ℝ ψ x) := by
    intro u v huv
    apply metric_separates d x u v
    intro w
    rw [← hm x u w, ← hm x v w, huv]
  have hs : Function.Surjective (fderiv ℝ ψ x) := LinearMap.injective_iff_surjective.mp hi
  apply metric_separates d (ψ x)
  intro w
  obtain ⟨u,rfl⟩ := hs w
  rw [hm, realGrad_duality, realGrad_duality]
  rw [fderiv_comp x hf (hψ.differentiable (by simp) _)]
  rfl
private theorem projected_laplacian (d : ℕ) (f : Space d → ℂ) (L : ℂ →L[ℝ] ℝ) (x : Space d) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    L (laplacian d f x) =
      ∑ i : Fin d, (-(fderiv ℝ (fun y => realGrad d (L ∘ f) y (i,2)) x (coordinateVector d i 2)) +
        2 * realGrad d (L ∘ f) x (i,2) -
        fderiv ℝ (fun y => realGrad d (L ∘ f) y (i,0)) x (coordinateVector d i 0) -
        fderiv ℝ (fun y => realGrad d (L ∘ f) y (i,1)) x (coordinateVector d i 1)) := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hnear : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
    ((hf.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)).mono
      (fun y hy => hy.differentiableAt (by simp))
  have hfirst (i : Fin d) (k : Fin 3) (y : Space d) (hy : DifferentiableAt ℝ f y) :
      fderiv ℝ (L ∘ f) y (coordinateVector d i k) = L (fderiv ℝ f y (coordinateVector d i k)) := by
    rw [fderiv_comp y L.differentiableAt hy, L.fderiv]
    rfl
  have hs (i : Fin d) (k : Fin 3) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (coordinateVector d i k)) x := by
    exact ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hsecond (i : Fin d) (k : Fin 3) :
      fderiv ℝ (fun y => fderiv ℝ (L ∘ f) y (coordinateVector d i k)) x (coordinateVector d i k) =
        L (fderiv ℝ (fun y => fderiv ℝ f y (coordinateVector d i k)) x (coordinateVector d i k)) := by
    have he : (fun y => fderiv ℝ (L ∘ f) y (coordinateVector d i k)) =ᶠ[nhds x]
        (fun y => L (fderiv ℝ f y (coordinateVector d i k))) :=
      hnear.mono (fun y hy => hfirst i k y hy)
    rw [he.fderiv_eq]
    rw [show (fun y => L (fderiv ℝ f y (coordinateVector d i k))) =
      L ∘ (fun y => fderiv ℝ f y (coordinateVector d i k)) from rfl,
      fderiv_comp x L.differentiableAt (hs i k), L.fderiv]
    rfl
  have hL : ContDiffAt ℝ (⊤ : ℕ∞) (L ∘ f) x := L.contDiff.contDiffAt.comp x hf
  have hLf (i : Fin d) (k : Fin 3) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (L ∘ f) y (coordinateVector d i k)) x :=
    ((hL.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hprod (i : Fin d) (k : Fin 3) (hk : k ≠ 2) :
      fderiv ℝ (fun y => Real.exp (2*y (i,2)) * fderiv ℝ (L ∘ f) y (coordinateVector d i k)) x (coordinateVector d i k) =
        Real.exp (2*x (i,2)) * L (fderiv ℝ (fun y => fderiv ℝ f y (coordinateVector d i k)) x (coordinateVector d i k)) := by
    have hE : DifferentiableAt ℝ (fun y : Space d => Real.exp (2*y (i,2))) x := by fun_prop
    have he : fderiv ℝ (fun y : Space d => Real.exp (2*y (i,2))) x (coordinateVector d i k) = 0 := by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (i,2)).hasFDerivAt (x := x)).const_mul 2
      have hc' : HasFDerivAt (fun y : Space d => 2*y (i,2)) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (i,2)) x := hc
      rw [hc'.exp.fderiv]
      simp [coordinateVector, hk, Ne.symm hk]
    rw [fderiv_fun_mul hE (hLf i k)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      he, mul_zero, add_zero, hsecond]
  unfold laplacian coordinateDerivative
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : (fun y => realGrad d (L ∘ f) y (i,0)) =
      fun y => Real.exp (2*y (i,2)) * fderiv ℝ (L ∘ f) y (coordinateVector d i 0) := by funext y; simp [realGrad]
  have h1 : (fun y => realGrad d (L ∘ f) y (i,1)) =
      fun y => Real.exp (2*y (i,2)) * fderiv ℝ (L ∘ f) y (coordinateVector d i 1) := by funext y; simp [realGrad]
  have h2 : (fun y => realGrad d (L ∘ f) y (i,2)) =
      fun y => fderiv ℝ (L ∘ f) y (coordinateVector d i 2) := by funext y; simp [realGrad]
  rw [h0, h1, h2, hprod i 0 (by decide), hprod i 1 (by decide), hsecond]
  have hm (a : ℝ) (z : ℂ) : L ((a : ℂ) * z) = a * L z := by
    rw [show (a : ℂ) * z = a • z by simp [Complex.real_smul], map_smul]; rfl
  simp only [map_sub, map_neg, hm, realGrad, WithLp.ofLp_toLp, ite_true, one_mul, hfirst _ _ x hfd]
  simp only [map_add, map_neg, hm]
  have h2mul (z : ℂ) : L (2 * z) = 2 * L z := hm 2 z
  rw [h2mul]
  ring

theorem isometry_pullback_at (d : ℕ) (ψ : Space d → Space d)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hm : ∀ y u v, metric d (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) = metric d y u v)
    (f : Space d → ℂ) (x : Space d) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (ψ x)) :
    laplacian d (f ∘ ψ) x = laplacian d f (ψ x) := by
  have hcomp := hf.comp x hψ.contDiffAt
  have hnear : ∀ᶠ y in nhds (ψ x), DifferentiableAt ℝ f y :=
    ((hf.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)).mono
      (fun y hy => hy.differentiableAt (by simp))
  have hproj (L : ℂ →L[ℝ] ℝ) :
      L (laplacian d (f ∘ ψ) x) = L (laplacian d f (ψ x)) := by
    rw [projected_laplacian d (f ∘ ψ) L x hcomp, projected_laplacian d f L (ψ x) hf]
    apply Eq.symm
    apply real_divergence_isometry d ψ (realGrad d (L ∘ (f ∘ ψ))) (realGrad d (L ∘ f)) x
      (hψ.contDiffAt.of_le (by simp))
      (realGrad_smoothAt d _ x ((L.contDiff.contDiffAt.comp x hcomp).of_le (by simp)))
      (realGrad_smoothAt d _ (ψ x) ((L.contDiff.contDiffAt.comp (ψ x) hf).of_le (by simp)))
      (Filter.Eventually.of_forall (fun y => hm y))
    filter_upwards [hψ.continuous.continuousAt.eventually hnear] with y hy
    exact realGrad_pushforward d ψ hψ hm (L ∘ f) y (L.differentiableAt.comp (ψ y) hy)
  exact Complex.ext (hproj Complex.reCLM) (hproj Complex.imCLM)

 def act (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) : Space d → Space d :=
    fun x => (CotangentLogCoframe.A d).symm (KPArch.productAction d g (CotangentLogCoframe.A d x))
private theorem act_smooth (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) : ContDiff ℝ ∞ (act d g) := by
  exact (CotangentLogCoframe.A d).symm.contDiff.comp
    (((KPArch.productAction_contDiff d g).of_le (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top)).comp
      (CotangentLogCoframe.A d).contDiff)
private theorem act_metric (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x u v : Space d) : metric d (act d g x) (fderiv ℝ (act d g) x u) (fderiv ℝ (act d g) x v) = metric d x u v := by
  have hquad (w : Space d) : metric d (act d g x) (fderiv ℝ (act d g) x w) (fderiv ℝ (act d g) x w) = metric d x w w := by
    have hder := (CotangentLogCoframe.A d).symm.hasFDerivAt.comp x
      (((KPArch.productAction_contDiff d g).differentiable (by simp) (CotangentLogCoframe.A d x)).hasFDerivAt.comp x
        (CotangentLogCoframe.A d).hasFDerivAt)
    change HasFDerivAt (act d g) _ x at hder
    rw [← CotangentLogCoframe.metric_A, hder.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      act, ContinuousLinearEquiv.apply_symm_apply]
    exact (KPArch.metric_invariant d g (CotangentLogCoframe.A d x)
      (CotangentLogCoframe.A d w)).trans (CotangentLogCoframe.metric_A d x w)
  have hpol (y a b : Space d) : metric d y (a+b) (a+b) = metric d y a a + 2*metric d y a b + metric d y b b := by
    unfold metric
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he := hquad (u+v)
  rw [map_add, hpol, hpol, hquad, hquad] at he
  linarith

theorem productAction_pullback_at (d : ℕ)
    (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (f : Space d → ℂ) (x : Space d)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f
      ((CotangentLogCoframe.A d).symm (KPArch.productAction d g (CotangentLogCoframe.A d x)))) :
    laplacian d (fun y => f
      ((CotangentLogCoframe.A d).symm (KPArch.productAction d g (CotangentLogCoframe.A d y)))) x =
    laplacian d f
      ((CotangentLogCoframe.A d).symm (KPArch.productAction d g (CotangentLogCoframe.A d x))) :=
  isometry_pullback_at d (act d g) (act_smooth d g) (act_metric d g) f x hf

end DedekindZetaZeroFree.KPShift68LaplacianInvariant

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspCrossSections.ShapeNormalization
section






noncomputable section
open scoped Classical
open MeasureTheory

namespace DedekindZetaZeroFree.KPCuspChart.SectionConstruction

 def shapeEquiv (d : ℕ) : (Fin d → ℝ) ≃ₗ[ℝ] KPCuspLogShape.hyperplane (d+1) where
  toFun b := ⟨KPArch.shape d b, by
    change ∑ i, KPArch.shape d b i = 0
    simp [KPArch.shape, Fin.sum_univ_castSucc]⟩
  invFun b := fun i => b.val i.castSucc
  left_inv b := by funext i; simp [KPArch.shape]
  right_inv b := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hb := b.property
      change ∑ i, b.val i = 0 at hb
      rw [Fin.sum_univ_castSucc] at hb
      simp only [KPArch.shape, Fin.snoc_last]
      linarith
    · simp [KPArch.shape]
  map_add' b c := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [KPArch.shape, Finset.sum_add_distrib, add_comm]
  map_smul' c b := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [KPArch.shape, Finset.mul_sum]

private theorem normalized_succ (d : ℕ) :
    ∃ μ : Measure (KPCuspLogShape.hyperplane (d+1)), μ.IsAddHaarMeasure ∧
      Measure.map (fun p : ((Fin (d+1) → ℂ) × KPCuspLogShape.hyperplane (d+1)) × ℝ =>
        fun i => (p.1.1 i, p.2 + p.1.2.val i))
        ((volume.prod μ).prod (radialMeasure (d+1))) = KPArch.hyperbolicVolume (d+1) := by
  let c := ENNReal.ofReal (d+1 : ℝ)
  let e := (shapeEquiv d).toContinuousLinearEquiv
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  letI : (c • (volume : Measure (Fin d → ℝ))).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume hc hct
  let μ := Measure.map e (c • (volume : Measure (Fin d → ℝ)))
  haveI : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  refine ⟨μ, inferInstance, ?_⟩
  have he : MeasurePreserving e (c • (volume : Measure (Fin d → ℝ))) μ :=
    ⟨e.continuous.measurable, rfl⟩
  let ρ := radialMeasure (d+1)
  haveI : SFinite ρ := by dsimp [ρ, radialMeasure]; infer_instance
  have hs := (MeasurePreserving.id (volume : Measure (Fin (d+1) → ℂ))).prod
    (Measure.measurePreserving_swap (μ := ρ) (ν := c • (volume : Measure (Fin d → ℝ))))
  have ha := (measurePreserving_prodAssoc (volume : Measure (Fin (d+1) → ℂ))
    (c • (volume : Measure (Fin d → ℝ))) ρ).symm
  have hp := ((MeasurePreserving.id (volume : Measure (Fin (d+1) → ℂ))).prod he).prod
    (MeasurePreserving.id ρ)
  have hj := hp.comp (ha.comp hs)
  rw [← hj.map_eq]
  have hf : Measurable (fun p : ((Fin (d+1) → ℂ) × KPCuspLogShape.hyperplane (d+1)) × ℝ =>
      fun i => (p.1.1 i, p.2 + p.1.2.val i)) := by
    apply measurable_pi_lambda
    intro i
    exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.add ((measurable_pi_apply i).comp
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))))
  rw [Measure.map_map hf hj.measurable]
  have hsource : (volume : Measure (Fin (d+1) → ℂ)).prod
      (ρ.prod (c • (volume : Measure (Fin d → ℝ)))) =
      (volume : Measure (KPArch.SplitSpace d)).withDensity (fun p =>
        ENNReal.ofReal ((d+1 : ℝ) * Real.exp (-2 * (d+1 : ℝ) * p.2.1))) := by
    dsimp [ρ, radialMeasure]
    rw [Measure.prod_smul_right, Measure.prod_smul_right]
    rw [prod_withDensity_left (by fun_prop), prod_withDensity_right (by fun_prop)]
    rw [← withDensity_smul _ (by fun_prop)]
    congr 1
    ext p
    dsimp [c]
    rw [ENNReal.ofReal_mul (by positivity)]
    simp
  rw [hsource]
  rw [← KPArch.hyperbolicVolume_split d]
  congr 1

theorem normalized_shape_haar
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) :
    ∃ μ : Measure (Shape F), μ.IsAddHaarMeasure ∧
      Measure.map (toArch F)
        ((volume.prod μ).prod (radialMeasure (KPCuspLogShape.dimension F))) =
        KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
  have hn := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hp := Module.finrank_pos (R := ℚ) (M := F)
  have hd : 0 < KPCuspLogShape.dimension F := by
    dsimp [KPCuspLogShape.dimension]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  unfold toArch
  change ∃ μ : Measure (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)),
    μ.IsAddHaarMeasure ∧
      Measure.map (fun p : ((Fin (KPCuspLogShape.dimension F) → ℂ) ×
        KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)) × ℝ =>
        fun i => (p.1.1 i, p.2 + p.1.2.val i))
        ((volume.prod μ).prod (radialMeasure (KPCuspLogShape.dimension F))) =
        KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  rw [hd]
  exact normalized_succ d

end DedekindZetaZeroFree.KPCuspChart.SectionConstruction

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspCrossSections.FiniteInvariantMeasure
section







section

noncomputable section
open scoped Classical Matrix
open MeasureTheory

namespace DedekindZetaZeroFree.KPCuspChart.SectionConstruction

 def horizontalLinear {d : ℕ} (a : Fin d → ℂ) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
  LinearMap.pi (fun i => ((LinearMap.mulLeft ℂ (a i)).restrictScalars ℝ).comp (LinearMap.proj i))
 lemma horizontal_det {d : ℕ} (a : Fin d → ℂ) :
    (horizontalLinear a).det = ∏ i, ‖a i‖ ^ 2 := by
  rw [horizontalLinear, LinearMap.det_pi]
  simp only [LinearMap.det_restrictScalars, LinearMap.det_mulLeft,
    Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
private lemma norm_product
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) (u : E) :
    ∏ i, ‖embedding F ((u : Fˣ) : F) i‖ ^ 2 = 1 := by
  have hs := KPCuspLogShape.sum_logRatio_eq_zero F hF E hE u
  have hn (i : Fin (KPCuspLogShape.dimension F)) :
      0 < ‖embedding F ((u : Fˣ) : F) i‖ := by
    apply norm_pos_iff.mpr
    exact (map_ne_zero (KPCusp.complexPlace F i).embedding).mpr (Units.ne_zero _)
  have he (i : Fin (KPCuspLogShape.dimension F)) :
      Real.exp (KPCuspLogShape.logRatio F E (Additive.ofMul u) i) =
        ‖embedding F ((u : Fˣ) : F) i‖ := by
    simpa [KPCuspLogShape.logRatio, embedding, NumberField.InfinitePlace.norm_embedding_eq]
      using Real.exp_log (hn i)
  rw [Finset.prod_pow]
  have hp : ∏ i, ‖embedding F ((u : Fˣ) : F) i‖ = 1 := by
    calc
      _ = ∏ i, Real.exp (KPCuspLogShape.logRatio F E (Additive.ofMul u) i) :=
        Finset.prod_congr rfl (fun i _ => (he i).symm)
      _ = 1 := by rw [← Real.exp_sum, hs, Real.exp_zero]
  rw [hp, one_pow]
private lemma horizontal_invariant
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) (u : E) (v : F) :
    Measure.map (fun x : Horizontal F => fun i => embedding F ((u : Fˣ) : F) i * x i + embedding F v i)
      volume = volume := by
  let a := embedding F ((u : Fˣ) : F)
  have hd : (horizontalLinear a).det = 1 := by
    rw [horizontal_det]
    exact norm_product F hF E hE u
  have hm : Measure.map (horizontalLinear a) volume = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hd]; exact one_ne_zero), hd]
    simp
  have ht : (fun x : Horizontal F => fun i => embedding F ((u : Fˣ) : F) i * x i + embedding F v i) =
      (fun x : Horizontal F => x + embedding F v) ∘ horizontalLinear a := rfl
  rw [ht, ← Measure.map_map (by fun_prop) (horizontalLinear a).continuous_of_finiteDimensional.measurable,
    hm, map_add_right_eq_self]

theorem full_affine_measure_invariant
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D)
    (μ : Measure (Shape F)) [μ.IsAddHaarMeasure] (g : S) :
    Measure.map (G.crossAction g) (volume.prod μ) = volume.prod μ := by
  obtain ⟨A, hA, hu⟩ := D.upper g g.property
  let v := A 0 1 / A 1 1
  have he : (G.crossAction g : Cross F → Cross F) = Prod.map
      (fun x : Horizontal F => fun i => embedding F ((D.ratio g : Fˣ) : F) i * x i + embedding F v i)
      (fun b : Shape F => b + KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul (D.ratio g))) := by
    funext p
    exact G.crossAction_formula g A hA hu p
  rw [he, ← Measure.map_prod_map volume μ (by fun_prop) (by fun_prop),
    horizontal_invariant F hF D.E D.integralUnits (D.ratio g) v, map_add_right_eq_self]

end DedekindZetaZeroFree.KPCuspChart.SectionConstruction

end

end

section

noncomputable section
open scoped Classical Matrix Pointwise
open MeasureTheory

namespace DedekindZetaZeroFree.KPCuspChart.SectionConstruction

private theorem compact_lifts {H X : Type*} [Group H] [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [MulAction H X] [ContinuousConstSMul H X]
    [CompactSpace (Quotient (MulAction.orbitRel H X))] :
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : H, g • x ∈ K := by
  classical
  have hq : IsOpenMap (Quotient.mk (MulAction.orbitRel H X)) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  choose V hVopen hxV hVcomp using fun x : X => exists_isOpen_mem_isCompact_closure x
  have hcover : (Set.univ : Set (Quotient (MulAction.orbitRel H X))) ⊆
      ⋃ x, Quotient.mk (MulAction.orbitRel H X) '' V x := by
    intro y _
    obtain ⟨x, rfl⟩ := MulAction.isOpenQuotientMap_quotientMk.surjective y
    exact Set.mem_iUnion.2 ⟨x, x, hxV x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun x => hq _ (hVopen x)) hcover
  refine ⟨⋃ x ∈ t, closure (V x), t.isCompact_biUnion fun x _ => hVcomp x, ?_⟩
  intro x
  have hx : Quotient.mk (MulAction.orbitRel H X) x ∈
      ⋃ y ∈ t, Quotient.mk (MulAction.orbitRel H X) '' V y := ht (Set.mem_univ _)
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hx
  obtain ⟨hyt, v, hvV, hvq⟩ := Set.mem_iUnion.1 hy
  have hrel : MulAction.orbitRel H X v x := Quotient.exact hvq
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
  obtain ⟨g, hg⟩ := hrel
  exact ⟨g, hg ▸ Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyt, subset_closure hvV⟩⟩⟩

private theorem domain_le_cover {H X : Type*} [Group H] [MeasurableSpace X]
    [MulAction H X] [Countable H] [MeasurableConstSMul H X]
    (ν : Measure X) [SMulInvariantMeasure H X ν]
    (Ω K : Set X) (hΩ : IsFundamentalDomain H Ω ν)
    (hcover : ∀ x : X, ∃ g : H, g • x ∈ K) : ν Ω ≤ ν K := by
  have heq : (⋃ g : H, g • K ∩ Ω) = Ω := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun _ => Set.inter_subset_right
    · intro x hx
      obtain ⟨g, hg⟩ := hcover x
      exact Set.mem_iUnion.mpr ⟨g⁻¹, ⟨g • x, hg, inv_smul_smul g x⟩, hx⟩
  rw [← heq, hΩ.measure_eq_tsum K]
  exact measure_iUnion_le _

private theorem mass_upper_action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 = 0) (u : ℂ) (hu : u ≠ 0) (ha : g 0 0 = u * g 1 1)
    (z : KPArch.H3) :
    KPArch.action g z = (u * z.1 + g 0 1 / g 1 1, z.2 + Real.log ‖u‖) := by
  have hd : g 1 1 ≠ 0 := by
    intro h
    apply g.det_ne_zero
    simp [Matrix.det_fin_two, hc, h]
  have hdR : ‖g 1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have huR : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  apply Prod.ext
  · simp only [KPArch.action, KPArch.actionDenominator, hc, zero_mul, zero_add,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), star_zero, mul_zero, add_zero]
    have hn : (‖g 1 1‖ ^ 2 : ℝ) = (g 1 1 * star (g 1 1) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (g 1 1)).symm
    rw [hn, ha]
    have hds : star (g 1 1) ≠ 0 := star_ne_zero.mpr hd
    field_simp
  · exact KPCuspLogShape.upper_action_snd g hc u hu ha z

private theorem mass_actual_affine_action (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F))
    (hc : A 1 0 = 0) (p : Coordinates F) :
    KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) (toArch F p) =
      toArch F (affine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p) := by
  rw [← hA, KPCuspSiegel.action_mk]
  funext i
  let σ := (KPCusp.complexPlace F i).embedding
  have hi : (Matrix.GeneralLinearGroup.map σ A) 1 0 = 0 := by
    change σ (A 1 0) = 0
    simp [hc]
  have hu : σ ((D.ratio g : Fˣ) : F) ≠ 0 :=
    (map_ne_zero σ).mpr (Units.ne_zero _)
  have ha : (Matrix.GeneralLinearGroup.map σ A) 0 0 =
      σ ((D.ratio g : Fˣ) : F) * (Matrix.GeneralLinearGroup.map σ A) 1 1 := by
    change σ (A 0 0) = _
    rw [D.ratioFormula g A hA hc, map_mul]
    rfl
  change KPArch.action (Matrix.GeneralLinearGroup.map σ A) (toArch F p i) = _
  rw [mass_upper_action _ hi _ hu ha]
  apply Prod.ext
  · change σ ((D.ratio g : Fˣ) : F) * p.1.1 i + σ (A 0 1) / σ (A 1 1) =
      σ ((D.ratio g : Fˣ) : F) * p.1.1 i + σ (A 0 1 / A 1 1)
    rw [map_div₀]
  · change p.2 + (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i + Real.log ‖σ _‖ =
      p.2 + ((p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
        Real.log ((KPCusp.complexPlace F i) ((D.ratio g : Fˣ) : F)))
    rw [NumberField.InfinitePlace.norm_embedding_eq]
    ring

private theorem mass_cross_orbit_relation
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) :
    letI := homeomorphAction G.crossAction
    crossRelation F S = MulAction.orbitRel S (Cross F) := by
  letI := homeomorphAction G.crossAction
  have hact (g : S) (p : Cross F) :
      (g : KPCuspArithmetic.PGL2 F) • toArch F (p, 0) =
        toArch F (G.crossAction g p, 0) := by
    obtain ⟨A, hA, hc⟩ := D.upper g g.property
    change KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) _ = _
    rw [mass_actual_affine_action F hF S D g A hA hc,
      G.crossAction_formula g A hA hc]
    rfl
  have hinj : Function.Injective (fun p : Cross F => toArch F (p, 0)) := by
    intro p q h
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (congrFun h i)
    · apply Subtype.ext
      funext i
      have he := congrArg Prod.snd (congrFun h i)
      simpa only [toArch, zero_add] using he
  apply Setoid.ext
  intro p q
  change (∃ g : S, g • toArch F (q, 0) = toArch F (p, 0)) ↔
    (∃ g : S, G.crossAction g q = p)
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hinj ((hact g q).symm.trans hg)⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (hact g q).trans (congrArg (fun p => toArch F (p, 0)) hg)⟩

theorem actual_fundamental_domain_mass
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule)
    (hlattice : letI := hdisc; IsZLattice ℝ (translationLattice F D.L).toIntSubmodule)
    (G : GeometryData F hF S D)
    (μ : Measure (Shape F)) [μ.IsAddHaarMeasure]
    (hinv : ∀ g : S, Measure.map (G.crossAction g) (volume.prod μ) = volume.prod μ)
    (Ω : Set (Cross F)) (hΩmeas : MeasurableSet Ω)
    (hΩ : letI := homeomorphAction G.crossAction;
      IsFundamentalDomain S Ω (volume.prod μ)) :
    (volume.prod μ) Ω < ⊤ ∧ (volume.prod μ) Ω ≠ 0 := by
  letI := homeomorphAction G.crossAction
  letI : ContinuousConstSMul S (Cross F) := ⟨fun g => (G.crossAction g).continuous⟩
  letI : MeasurableConstSMul S (Cross F) := ⟨fun g => (G.crossAction g).continuous.measurable⟩
  letI : SMulInvariantMeasure S (Cross F) (volume.prod μ) := by
    constructor
    intro g s hs
    change (volume.prod μ) ((G.crossAction g) ⁻¹' s) = (volume.prod μ) s
    rw [← Measure.map_apply (G.crossAction g).continuous.measurable hs, hinv]
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Encodable F := Encodable.ofCountable F
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  letI : Countable S := inferInstance
  letI : CompactSpace (Quotient (MulAction.orbitRel S (Cross F))) := by
    rw [← mass_cross_orbit_relation F hF S D G]
    exact G.compact_cross
  obtain ⟨K, hK, hcover⟩ := compact_lifts (H := S) (X := Cross F)
  refine ⟨(domain_le_cover (volume.prod μ) Ω K hΩ hcover).trans_lt hK.measure_lt_top, ?_⟩
  apply hΩ.measure_ne_zero
  apply Measure.measure_univ_ne_zero.mp
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr
    (NeZero.ne (volume : Measure (Horizontal F))))
    (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))

end DedekindZetaZeroFree.KPCuspChart.SectionConstruction

end

end

section
noncomputable section
open scoped Classical Matrix
open MeasureTheory
namespace DedekindZetaZeroFree.KPCuspChart

theorem sectionMeasure_univ
    (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (μ : Measure (Shape F)) (Ω : Set (Cross F)) :
    Measure.map (Quotient.mk (crossRelation F S))
      ((volume.prod μ).restrict Ω) Set.univ = (volume.prod μ) Ω := by
  rw [Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ]
  simp

theorem finite_sectionMeasure_iff
    (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (μ : Measure (Shape F)) (Ω : Set (Cross F)) :
    IsFiniteMeasure (Measure.map (Quotient.mk (crossRelation F S))
      ((volume.prod μ).restrict Ω)) ↔ (volume.prod μ) Ω < ⊤ := by
  rw [isFiniteMeasure_iff, sectionMeasure_univ]

theorem normalized_finite_section
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule)
    (hlattice : letI := hdisc; IsZLattice ℝ (translationLattice F D.L).toIntSubmodule)
    (G : GeometryData F hF S D) :
    Nonempty (SectionData F hF S D G) := by
  obtain ⟨μ, hμ, harch⟩ := SectionConstruction.normalized_shape_haar F hF
  letI := hμ
  have hinv : ∀ g : S, Measure.map (G.crossAction g) (volume.prod μ) = volume.prod μ :=
    SectionConstruction.full_affine_measure_invariant F hF S D G μ
  obtain ⟨Ω, hΩmeas, hΩ⟩ :=
    SectionConstruction.actual_measurable_fundamental_domain F hF S D hdisc hlattice G μ
  obtain ⟨hfinite, hpositive⟩ :=
    SectionConstruction.actual_fundamental_domain_mass F hF S D hdisc hlattice G μ
      hinv Ω hΩmeas hΩ
  refine ⟨{
    shapeMeasure := μ
    haar_shapeMeasure := hμ
    archVolume_formula := harch
    measure_invariant := hinv
    fundamentalDomain := Ω
    measurable_fundamentalDomain := hΩmeas
    isFundamentalDomain := hΩ
    sectionMeasure := Measure.map (Quotient.mk (crossRelation F S))
      ((volume.prod μ).restrict Ω)
    sectionMeasure_formula := rfl
    finite_sectionMeasure := (finite_sectionMeasure_iff F S μ Ω).mpr hfinite
    positive_sectionMeasure := ?_
  }⟩
  rw [sectionMeasure_univ]
  exact hpositive

end DedekindZetaZeroFree.KPCuspChart

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspCrossSections.RadialQuotientDisintegration
section






noncomputable section
open scoped Classical Matrix
open MeasureTheory
namespace DedekindZetaZeroFree.KPCuspChart
private theorem split_upper_action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 = 0) (u : ℂ) (hu : u ≠ 0) (ha : g 0 0 = u * g 1 1)
    (z : KPArch.H3) :
    KPArch.action g z = (u * z.1 + g 0 1 / g 1 1, z.2 + Real.log ‖u‖) := by
  have hd : g 1 1 ≠ 0 := by
    intro h
    apply g.det_ne_zero
    simp [Matrix.det_fin_two, hc, h]
  have hdR : ‖g 1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have huR : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  apply Prod.ext
  · simp only [KPArch.action, KPArch.actionDenominator, hc, zero_mul, zero_add,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), star_zero, mul_zero, add_zero]
    have hn : (‖g 1 1‖ ^ 2 : ℝ) = (g 1 1 * star (g 1 1) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (g 1 1)).symm
    rw [hn, ha]
    have hds : star (g 1 1) ≠ 0 := star_ne_zero.mpr hd
    field_simp
  · exact KPCuspLogShape.upper_action_snd g hc u hu ha z

private theorem split_actual_affine_action (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F))
    (hc : A 1 0 = 0) (p : Coordinates F) :
    KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) (toArch F p) =
      toArch F (affine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p) := by
  rw [← hA, KPCuspSiegel.action_mk]
  funext i
  let σ := (KPCusp.complexPlace F i).embedding
  have hi : (Matrix.GeneralLinearGroup.map σ A) 1 0 = 0 := by
    change σ (A 1 0) = 0
    simp [hc]
  have hu : σ ((D.ratio g : Fˣ) : F) ≠ 0 :=
    (map_ne_zero σ).mpr (Units.ne_zero _)
  have ha : (Matrix.GeneralLinearGroup.map σ A) 0 0 =
      σ ((D.ratio g : Fˣ) : F) * (Matrix.GeneralLinearGroup.map σ A) 1 1 := by
    change σ (A 0 0) = _
    rw [D.ratioFormula g A hA hc, map_mul]
    rfl
  change KPArch.action (Matrix.GeneralLinearGroup.map σ A) (toArch F p i) = _
  rw [split_upper_action _ hi _ hu ha]
  apply Prod.ext
  · change σ ((D.ratio g : Fˣ) : F) * p.1.1 i + σ (A 0 1) / σ (A 1 1) =
      σ ((D.ratio g : Fˣ) : F) * p.1.1 i + σ (A 0 1 / A 1 1)
    rw [map_div₀]
  · change p.2 + (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i + Real.log ‖σ _‖ =
      p.2 + ((p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
        Real.log ((KPCusp.complexPlace F i) ((D.ratio g : Fˣ) : F)))
    rw [NumberField.InfinitePlace.norm_embedding_eq]
    ring

private theorem split_meanHeight (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (p : Coordinates F) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (toArch F p) = p.2 := by
  have hb : ∑ i, (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i = 0 := p.1.2.property
  have hn : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (KPCuspLogShape.dimension_pos F hF))
  simp only [KPCuspLogShape.meanHeight, toArch, Finset.sum_add_distrib, hb,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ p.2 hn

private theorem split_toArch_injective (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) : Function.Injective (toArch F) := by
  intro p q h
  have ht : p.2 = q.2 := by
    rw [← split_meanHeight F hF p, ← split_meanHeight F hF q, h]
  apply Prod.ext _ ht
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (congrFun h i)
  · apply Subtype.ext
    funext i
    have he := congrArg Prod.snd (congrFun h i)
    change p.2 + _ = q.2 + _ at he
    rw [ht] at he
    exact add_left_cancel he

private theorem split_cross_action (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (g : S) (p : Coordinates F) :
    (g : KPCuspArithmetic.PGL2 F) • toArch F p = toArch F (G.crossAction g p.1, p.2) := by
  obtain ⟨A, hA, hc⟩ := D.upper g g.property
  change KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) _ = _
  rw [split_actual_affine_action F hF S D g A hA hc p,
    G.crossAction_formula g A hA hc]
  rfl

theorem radial_orbit_relation_iff (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (p q : Coordinates F) :
    totalRelation F S p q ↔ crossRelation F S p.1 q.1 ∧ p.2 = q.2 := by
  change (∃ g : S, g • toArch F q = toArch F p) ↔
    (∃ g : S, g • toArch F (q.1, 0) = toArch F (p.1, 0)) ∧ p.2 = q.2
  constructor
  · rintro ⟨g, hg⟩
    have he := split_toArch_injective F hF ((split_cross_action F hF S D G g q).symm.trans hg)
    refine ⟨⟨g, ?_⟩, (congrArg Prod.snd he).symm⟩
    have hx : G.crossAction g q.1 = p.1 := congrArg Prod.fst he
    exact (split_cross_action F hF S D G g (q.1, 0)).trans
      (congrArg (toArch F) (Prod.ext hx rfl))
  · rintro ⟨⟨g, hg⟩, ht⟩
    have he := split_toArch_injective F hF ((split_cross_action F hF S D G g (q.1, 0)).symm.trans hg)
    refine ⟨g, ?_⟩
    have hx : G.crossAction g q.1 = p.1 := congrArg Prod.fst he
    exact (split_cross_action F hF S D G g q).trans
      (congrArg (toArch F) (Prod.ext hx ht.symm))
end DedekindZetaZeroFree.KPCuspChart
noncomputable section
open scoped Classical
open MeasureTheory
namespace DedekindZetaZeroFree.KPCuspChart
 def quotientRadialEquiv {X Y : Type*} (s : Setoid X) (r : Setoid (X × Y))
    (hr : ∀ p q, r p q ↔ s p.1 q.1 ∧ p.2 = q.2) :
    Quotient s × Y ≃ Quotient r where
  toFun p := Quotient.lift (fun x => Quotient.mk r (x, p.2))
    (fun a b h => Quotient.sound ((hr _ _).mpr ⟨h, rfl⟩)) p.1
  invFun := Quotient.lift (fun p => (Quotient.mk s p.1, p.2))
    (fun a b h => Prod.ext (Quotient.sound ((hr _ _).mp h).1) ((hr _ _).mp h).2)
  left_inv p := by obtain ⟨q, y⟩ := p; induction q using Quotient.inductionOn; rfl
  right_inv p := by induction p using Quotient.inductionOn; rfl

 def quotientRadialHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] (s : Setoid X) (r : Setoid (X × Y))
    (hr : ∀ p q, r p q ↔ s p.1 q.1 ∧ p.2 = q.2) :
    Quotient s × Y ≃ₜ Quotient r where
  toEquiv := quotientRadialEquiv s r hr
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_lift_prod_left
    (show Continuous (fun p : X × Y => Quotient.mk r p) from continuous_quotient_mk')
  continuous_invFun := continuous_quot_lift _
    (continuous_quotient_mk'.comp continuous_fst |>.prodMk continuous_snd)

def radialOrbitHomeomorph (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) : CrossQuotient F S × ℝ ≃ₜ TotalQuotient F S :=
  quotientRadialHomeomorph _ _ (radial_orbit_relation_iff F hF S D G)

@[simp] theorem radialOrbitHomeomorph_mk (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (p : Cross F) (t : ℝ) :
    radialOrbitHomeomorph F hF S D G (Quotient.mk _ p, t) = Quotient.mk _ (p,t) := rfl

def radialHighProductHomeomorph (F : Type*) [Field F] [NumberField F] (T : ℝ) :
    Cross F × Set.Ioi T ≃ₜ {p : Coordinates F // T < p.2} where
  toFun p := ⟨(p.1, p.2.val), p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

def highRadialOrbitHomeomorph (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (T : ℝ) :
    CrossQuotient F S × Set.Ioi T ≃ₜ HighQuotient F S T :=
  letI : LocallyCompactSpace (Set.Ioi T) := isOpen_Ioi.locallyCompactSpace
  let e := radialHighProductHomeomorph F T
  let s := Setoid.comap e (highRelation F S T)
  (quotientRadialHomeomorph (crossRelation F S) s (by
    intro p q
    change totalRelation F S (p.1, p.2.val) (q.1, q.2.val) ↔ _
    rw [radial_orbit_relation_iff F hF S D G]
    exact and_congr_right (fun _ => Subtype.ext_iff.symm))).trans
    (Homeomorph.Quotient.congr e (fun _ _ => Iff.rfl))

@[simp] theorem highRadialOrbitHomeomorph_mk (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (T : ℝ) (p : Cross F) (t : Set.Ioi T) :
    highRadialOrbitHomeomorph F hF S D G T (Quotient.mk _ p, t) =
      Quotient.mk _ ⟨(p,t.val), t.property⟩ := rfl
end DedekindZetaZeroFree.KPCuspChart

namespace DedekindZetaZeroFree.KPCuspChart

end DedekindZetaZeroFree.KPCuspChart

namespace DedekindZetaZeroFree.KPCuspChart
private theorem radial_sigmaFinite_comap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : MeasurableEmbedding f) (ν : Measure Y) [SigmaFinite ν] :
    SigmaFinite (ν.comap f) := by
  apply Measure.sigmaFinite_of_countable (Set.countable_range (fun n : ℕ => f ⁻¹' spanningSets ν n))
  · rintro _ ⟨n, rfl⟩
    rw [hf.comap_apply]
    exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _)) (measure_spanningSets_lt_top ν n)
  · simp only [Set.sUnion_range, ← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]

theorem radial_high_coordinate_measure
    (F : Type*) [Field F] [NumberField F] (T : ℝ)
    (μ : Measure (Cross F)) (ν : Measure ℝ) [SFinite μ] [SigmaFinite ν] :
    Measure.map (radialHighProductHomeomorph F T)
      (μ.prod (ν.comap (Subtype.val : Set.Ioi T → ℝ))) =
    (μ.prod ν).comap (Subtype.val : {p : Coordinates F // T < p.2} → Coordinates F) := by
  let a : MeasurableEmbedding (Subtype.val : Set.Ioi T → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  let b : MeasurableEmbedding (Subtype.val : {p : Coordinates F // T < p.2} → Coordinates F) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lt measurable_const measurable_snd)
  letI := radial_sigmaFinite_comap _ a ν
  let e := radialHighProductHomeomorph F T
  apply b.map_injective
  rw [Measure.map_map b.measurable e.continuous.measurable, b.map_comap]
  change Measure.map (Prod.map id (Subtype.val : Set.Ioi T → ℝ)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id a.measurable, Measure.map_id, a.map_comap]
  have he : Set.range (Subtype.val : {p : Coordinates F // T < p.2} → Coordinates F) =
      Set.univ ×ˢ Set.Ioi T := by
    ext p
    simp
  rw [Subtype.range_val, he, ← Measure.prod_restrict, Measure.restrict_univ]

 theorem radial_high_quotient_volume_of_measurable
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) (T : ℝ)
    (hm : Measurable (highRadialOrbitHomeomorph F hF S D G T)) :
    Measure.map (highRadialOrbitHomeomorph F hF S D G T)
      (V.sectionMeasure.prod (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
        (radialMeasure (KPCuspLogShape.dimension F)))) =
    Measure.map (Quotient.mk (highRelation F S T))
      (Measure.comap (Subtype.val : {p : Coordinates F // T < p.2} → Coordinates F)
        (((volume.prod V.shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
          {p : Coordinates F | p.1 ∈ V.fundamentalDomain})) := by
  letI := V.haar_shapeMeasure
  let ν := radialMeasure (KPCuspLogShape.dimension F)
  letI : SigmaFinite ν := by unfold ν radialMeasure; infer_instance
  letI := radial_sigmaFinite_comap (Subtype.val : Set.Ioi T → ℝ)
    (MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet) ν
  rw [V.sectionMeasure_formula]
  rw [show ν.comap (Subtype.val : Set.Ioi T → ℝ) =
    Measure.map (id : Set.Ioi T → Set.Ioi T) (ν.comap (Subtype.val : Set.Ioi T → ℝ)) from (Measure.map_id).symm]
  rw [Measure.map_prod_map _ _ measurable_quotient_mk'' measurable_id, Measure.map_map hm (by fun_prop)]
  have hf : (highRadialOrbitHomeomorph F hF S D G T) ∘
      Prod.map (Quotient.mk (crossRelation F S)) (id : Set.Ioi T → Set.Ioi T) =
      (Quotient.mk (highRelation F S T)) ∘ (radialHighProductHomeomorph F T) := by
    funext p
    exact highRadialOrbitHomeomorph_mk F hF S D G T p.1 p.2
  rw [hf, ← Measure.map_map measurable_quotient_mk'' (radialHighProductHomeomorph F T).continuous.measurable,
    radial_high_coordinate_measure]
  rw [Measure.restrict_prod_eq_prod_univ]
  congr 3
  ext p
  simp
end DedekindZetaZeroFree.KPCuspChart

namespace DedekindZetaZeroFree.KPCuspChart
 theorem radial_quotient_volume_of_measurable
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G)
    (hm : Measurable (radialOrbitHomeomorph F hF S D G)) :
    Measure.map (radialOrbitHomeomorph F hF S D G)
      (V.sectionMeasure.prod (radialMeasure (KPCuspLogShape.dimension F))) =
    Measure.map (Quotient.mk (totalRelation F S))
      (((volume.prod V.shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
        {p : Coordinates F | p.1 ∈ V.fundamentalDomain}) := by
  letI := V.haar_shapeMeasure
  letI : SigmaFinite (radialMeasure (KPCuspLogShape.dimension F)) := by
    unfold radialMeasure
    infer_instance
  rw [V.sectionMeasure_formula]
  rw [show radialMeasure (KPCuspLogShape.dimension F) =
    Measure.map (id : ℝ → ℝ) (radialMeasure (KPCuspLogShape.dimension F)) from (Measure.map_id).symm]
  rw [Measure.map_prod_map _ _ measurable_quotient_mk'' measurable_id, Measure.map_map hm (by fun_prop)]
  simp only [Measure.map_id]
  have hf : (radialOrbitHomeomorph F hF S D G) ∘
      Prod.map (Quotient.mk (crossRelation F S)) (id : ℝ → ℝ) =
      Quotient.mk (totalRelation F S) := by
    funext p
    exact radialOrbitHomeomorph_mk F hF S D G p.1 p.2
  rw [hf, Measure.restrict_prod_eq_prod_univ]
  congr 2
  ext p
  simp
end DedekindZetaZeroFree.KPCuspChart

namespace DedekindZetaZeroFree.KPCuspChart
 theorem radial_disintegration_of_borel_quotients
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G)
    [BorelSpace (CrossQuotient F S × ℝ)]
    [BorelSpace (TotalQuotient F S)]
    [∀ T : ℝ, BorelSpace (CrossQuotient F S × Set.Ioi T)]
    [∀ T : ℝ, BorelSpace (HighQuotient F S T)] :
    Nonempty (RadialData F hF S D G V) := by
  exact ⟨{
    radialPresentation := radialOrbitHomeomorph F hF S D G
    radialPresentation_formula := radialOrbitHomeomorph_mk F hF S D G
    quotientVolume_formula := radial_quotient_volume_of_measurable F hF S D G V
      (radialOrbitHomeomorph F hF S D G).continuous.measurable
    highPresentation := highRadialOrbitHomeomorph F hF S D G
    highPresentation_formula := highRadialOrbitHomeomorph_mk F hF S D G
    highVolume_formula := fun T => radial_high_quotient_volume_of_measurable F hF S D G V T
      (highRadialOrbitHomeomorph F hF S D G T).continuous.measurable
  }⟩
end DedekindZetaZeroFree.KPCuspChart

namespace DedekindZetaZeroFree.KPCuspChart
open scoped Pointwise
open Function
private theorem orbit_section_embedding {X H : Type*} [Group H] [Countable H]
    [MeasurableSpace X] [MulAction H X] [MeasurableConstSMul H X]
    (s : Set X) (hs : MeasurableSet s)
    (hd : Pairwise (Disjoint on fun g : H => g • s)) :
    MeasurableEmbedding (fun x : s => Quotient.mk (MulAction.orbitRel H X) x.val) := by
  refine ⟨?_, measurable_quotient_mk''.comp measurable_subtype_coe, ?_⟩
  · intro x y h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have hg1 : g = 1 := by
      by_contra hn
      have hx : x.val ∈ g • s := ⟨y.val, y.property, hg⟩
      have hy : x.val ∈ (1 : H) • s := by simpa using x.property
      exact Set.disjoint_left.mp (hd hn) hx hy
    apply Subtype.ext
    simpa [hg1] using hg.symm
  · intro t ht
    apply measurableSet_quotient.mpr
    have he : Quotient.mk (MulAction.orbitRel H X) ⁻¹'
        ((fun x : s => Quotient.mk (MulAction.orbitRel H X) x.val) '' t) =
        ⋃ g : H, g • ((Subtype.val : s → X) '' t) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨g, hg⟩ := Quotient.exact he.symm
        exact ⟨g, y.val, ⟨y, hy, rfl⟩, hg⟩
      · rintro ⟨g, y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, Quotient.sound ⟨g⁻¹, by simp⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun g =>
      ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr ht).const_smul g
private theorem orbit_ae_section {X H : Type*} [Group H] [Countable H]
    [MeasurableSpace X] [Nonempty X] [MulAction H X] [MeasurableConstSMul H X]
    (μ : Measure X) (s : Set X) (hs : MeasurableSet s)
    (hfd : IsFundamentalDomain H s μ) :
    ∃ k : Quotient (MulAction.orbitRel H X) → X, Measurable k ∧
      ∀ᵐ z ∂Measure.map (Quotient.mk (MulAction.orbitRel H X)) (μ.restrict s),
        Quotient.mk (MulAction.orbitRel H X) (k z) = z := by
  let s0 := fundamentalInterior H s
  have hs0 : MeasurableSet s0 := hs.diff (MeasurableSet.iUnion fun g =>
    MeasurableSet.iUnion fun _ : g ≠ 1 => hs.const_smul g)
  let q : X → Quotient (MulAction.orbitRel H X) := Quotient.mk _
  let q0 : s0 → Quotient (MulAction.orbitRel H X) := fun x => q x.val
  have hq0 : MeasurableEmbedding q0 := orbit_section_embedding s0 hs0
    (pairwise_disjoint_fundamentalInterior H s)
  obtain ⟨k, hk, hke⟩ := hq0.exists_measurable_extend measurable_subtype_coe (fun _ => inferInstance)
  refine ⟨k, hk, ?_⟩
  have he : ∀ᵐ x ∂μ.restrict s, x ∈ s0 := by
    have hn : ∀ᵐ x ∂μ, x ∉ fundamentalFrontier H s := by
      rw [ae_iff]
      convert hfd.measure_fundamentalFrontier using 2
      ext x
      simp
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hn] with x hx hnx
    exact ⟨hx, fun ht => hnx ⟨hx, ht⟩⟩
  have hr : ∀ᵐ z ∂Measure.map q (μ.restrict s), z ∈ Set.range q0 := by
    apply (ae_map_iff measurable_quotient_mk''.aemeasurable hq0.measurableSet_range).mpr
    exact he.mono fun x hx => ⟨⟨x, hx⟩, rfl⟩
  filter_upwards [hr] with z hz
  obtain ⟨x, rfl⟩ := hz
  have he := congrFun hke x
  change k (q0 x) = x.val at he
  rw [he]
private theorem split_crossRelation_eq (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) :
    letI := homeomorphAction G.crossAction
    crossRelation F S = MulAction.orbitRel S (Cross F) := by
  letI := homeomorphAction G.crossAction
  apply Setoid.ext
  intro p q
  change (∃ g : S, g • toArch F (q,0) = toArch F (p,0)) ↔
    (∃ g : S, G.crossAction g q = p)
  constructor
  · rintro ⟨g, hg⟩
    have he := split_toArch_injective F hF ((split_cross_action F hF S D G g (q,0)).symm.trans hg)
    exact ⟨g, congrArg Prod.fst he⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (split_cross_action F hF S D G g (q,0)).trans
      (congrArg (toArch F) (Prod.ext hg rfl))⟩

private theorem split_cross_ae_section (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) :
    ∃ k : CrossQuotient F S → Cross F, Measurable k ∧
      ∀ᵐ z ∂V.sectionMeasure, Quotient.mk (crossRelation F S) (k z) = z := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    unfold Matrix
    infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable (f := fun g => (g : Matrix (Fin 2) (Fin 2) F)) Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) := by
    unfold KPCuspArithmetic.PGL2 Matrix.ProjGenLinGroup
    exact Function.Surjective.countable (Quotient.mk_surjective :
      Function.Surjective (Quotient.mk (QuotientGroup.leftRel _)))
  letI := homeomorphAction G.crossAction
  letI : MeasurableConstSMul S (Cross F) := ⟨fun g => (G.crossAction g).continuous.measurable⟩
  rw [V.sectionMeasure_formula]
  have he := split_crossRelation_eq F hF S D G
  unfold CrossQuotient
  rw [he]
  exact orbit_ae_section (volume.prod V.shapeMeasure) V.fundamentalDomain
    V.measurable_fundamentalDomain V.isFundamentalDomain

private theorem split_radial_aemeasurable (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) :
    AEMeasurable (radialOrbitHomeomorph F hF S D G)
      (V.sectionMeasure.prod (radialMeasure (KPCuspLogShape.dimension F))) := by
  obtain ⟨k, hk, he⟩ := split_cross_ae_section F hF S D G V
  let ν := radialMeasure (KPCuspLogShape.dimension F)
  letI : SigmaFinite ν := by unfold ν radialMeasure; infer_instance
  have hm : Measurable (fun p : CrossQuotient F S × ℝ =>
      Quotient.mk (totalRelation F S) (k p.1, p.2)) :=
    measurable_quotient_mk''.comp ((hk.comp measurable_fst).prodMk measurable_snd)
  apply hm.aemeasurable.congr
  have hep := (Measure.quasiMeasurePreserving_fst (μ := V.sectionMeasure) (ν := ν)).ae he
  filter_upwards [hep] with p hp
  change Quotient.mk (totalRelation F S) (k p.1, p.2) = _
  rw [← radialOrbitHomeomorph_mk F hF S D G, hp]

private theorem split_high_aemeasurable (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) (T : ℝ) :
    AEMeasurable (highRadialOrbitHomeomorph F hF S D G T)
      (V.sectionMeasure.prod (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
        (radialMeasure (KPCuspLogShape.dimension F)))) := by
  obtain ⟨k, hk, he⟩ := split_cross_ae_section F hF S D G V
  let ν := radialMeasure (KPCuspLogShape.dimension F)
  letI : SigmaFinite ν := by unfold ν radialMeasure; infer_instance
  letI := radial_sigmaFinite_comap (Subtype.val : Set.Ioi T → ℝ)
    (MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet) ν
  have hm : Measurable (fun p : CrossQuotient F S × Set.Ioi T =>
      Quotient.mk (highRelation F S T)
        ((radialHighProductHomeomorph F T) (k p.1, p.2))) :=
    measurable_quotient_mk''.comp ((radialHighProductHomeomorph F T).continuous.measurable.comp
      ((hk.comp measurable_fst).prodMk measurable_snd))
  apply hm.aemeasurable.congr
  have hep := (Measure.quasiMeasurePreserving_fst (μ := V.sectionMeasure)
    (ν := ν.comap (Subtype.val : Set.Ioi T → ℝ))).ae he
  filter_upwards [hep] with p hp
  change Quotient.mk (highRelation F S T) ⟨(k p.1, p.2.val), p.2.property⟩ = _
  rw [← highRadialOrbitHomeomorph_mk F hF S D G, hp]

private theorem split_radial_volume (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) :
    Measure.map (radialOrbitHomeomorph F hF S D G)
      (V.sectionMeasure.prod (radialMeasure (KPCuspLogShape.dimension F))) =
    Measure.map (Quotient.mk (totalRelation F S))
      (((volume.prod V.shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
        {p : Coordinates F | p.1 ∈ V.fundamentalDomain}) := by
  letI := V.haar_shapeMeasure
  let ν := radialMeasure (KPCuspLogShape.dimension F)
  letI : SigmaFinite ν := by unfold ν radialMeasure; infer_instance
  let μ := (volume.prod V.shapeMeasure).restrict V.fundamentalDomain
  have hp : V.sectionMeasure.prod ν =
      Measure.map (Prod.map (Quotient.mk (crossRelation F S)) (id : ℝ → ℝ)) (μ.prod ν) := by
    rw [V.sectionMeasure_formula]
    simpa [μ] using Measure.map_prod_map μ ν measurable_quotient_mk'' measurable_id
  have hm := split_radial_aemeasurable F hF S D G V
  change AEMeasurable _ (V.sectionMeasure.prod ν) at hm
  change Measure.map _ (V.sectionMeasure.prod ν) = _
  rw [hp] at hm ⊢
  rw [hm.map_map_of_aemeasurable (measurable_quotient_mk''.prodMap measurable_id).aemeasurable]
  have hf : (radialOrbitHomeomorph F hF S D G) ∘
      Prod.map (Quotient.mk (crossRelation F S)) (id : ℝ → ℝ) =
      Quotient.mk (totalRelation F S) := by
    funext p
    exact radialOrbitHomeomorph_mk F hF S D G p.1 p.2
  rw [hf]
  change Measure.map _ (((volume.prod V.shapeMeasure).restrict V.fundamentalDomain).prod ν) = _
  rw [Measure.restrict_prod_eq_prod_univ]
  congr 2
  ext p
  simp

private theorem split_high_volume (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) (T : ℝ) :
    Measure.map (highRadialOrbitHomeomorph F hF S D G T)
      (V.sectionMeasure.prod (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
        (radialMeasure (KPCuspLogShape.dimension F)))) =
    Measure.map (Quotient.mk (highRelation F S T))
      (Measure.comap (Subtype.val : {p : Coordinates F // T < p.2} → Coordinates F)
        (((volume.prod V.shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
          {p : Coordinates F | p.1 ∈ V.fundamentalDomain})) := by
  letI := V.haar_shapeMeasure
  let ν := radialMeasure (KPCuspLogShape.dimension F)
  letI : SigmaFinite ν := by unfold ν radialMeasure; infer_instance
  let νT := ν.comap (Subtype.val : Set.Ioi T → ℝ)
  letI : SigmaFinite νT := radial_sigmaFinite_comap _
    (MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet) ν
  let μ := (volume.prod V.shapeMeasure).restrict V.fundamentalDomain
  have hp : V.sectionMeasure.prod νT =
      Measure.map (Prod.map (Quotient.mk (crossRelation F S)) (id : Set.Ioi T → Set.Ioi T))
        (μ.prod νT) := by
    rw [V.sectionMeasure_formula]
    simpa [μ] using Measure.map_prod_map μ νT measurable_quotient_mk'' measurable_id
  have hm := split_high_aemeasurable F hF S D G V T
  change AEMeasurable _ (V.sectionMeasure.prod νT) at hm
  change Measure.map _ (V.sectionMeasure.prod νT) = _
  rw [hp] at hm ⊢
  rw [hm.map_map_of_aemeasurable (measurable_quotient_mk''.prodMap measurable_id).aemeasurable]
  have hf : (highRadialOrbitHomeomorph F hF S D G T) ∘
      Prod.map (Quotient.mk (crossRelation F S)) (id : Set.Ioi T → Set.Ioi T) =
      (Quotient.mk (highRelation F S T)) ∘ (radialHighProductHomeomorph F T) := by
    funext p
    exact highRadialOrbitHomeomorph_mk F hF S D G T p.1 p.2
  rw [hf, ← Measure.map_map measurable_quotient_mk'' (radialHighProductHomeomorph F T).continuous.measurable,
    radial_high_coordinate_measure]
  change Measure.map _ (Measure.comap _ (μ.prod ν)) = _
  change Measure.map _ (Measure.comap _ (((volume.prod V.shapeMeasure).restrict V.fundamentalDomain).prod ν)) = _
  rw [Measure.restrict_prod_eq_prod_univ]
  congr 3
  ext p
  simp

 theorem radial_disintegration_of_separated_quotient
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G)
    [T0Space (CrossQuotient F S)] [SecondCountableTopology (CrossQuotient F S)] :
    Nonempty (RadialData F hF S D G V) := by
  letI : T0Space (TotalQuotient F S) := (radialOrbitHomeomorph F hF S D G).t0Space
  letI : SecondCountableTopology (TotalQuotient F S) := (radialOrbitHomeomorph F hF S D G).symm.secondCountableTopology
  letI (T : ℝ) : T0Space (HighQuotient F S T) := (highRadialOrbitHomeomorph F hF S D G T).t0Space
  letI (T : ℝ) : SecondCountableTopology (HighQuotient F S T) := (highRadialOrbitHomeomorph F hF S D G T).symm.secondCountableTopology
  letI (T : ℝ) : PolishSpace {p : Coordinates F // T < p.2} :=
    (isOpen_lt continuous_const continuous_snd).polishSpace
  letI (T : ℝ) : BorelSpace (CrossQuotient F S × Set.Ioi T) := inferInstance
  letI (T : ℝ) : BorelSpace (HighQuotient F S T) := inferInstance
  exact radial_disintegration_of_borel_quotients F hF S D G V
end DedekindZetaZeroFree.KPCuspChart

namespace DedekindZetaZeroFree.KPCuspChart

theorem radial_quotient_disintegration
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) :
    Nonempty (RadialData F hF S D G V) := by
  exact ⟨{
    radialPresentation := radialOrbitHomeomorph F hF S D G
    radialPresentation_formula := radialOrbitHomeomorph_mk F hF S D G
    quotientVolume_formula := split_radial_volume F hF S D G V
    highPresentation := highRadialOrbitHomeomorph F hF S D G
    highPresentation_formula := highRadialOrbitHomeomorph_mk F hF S D G
    highVolume_formula := split_high_volume F hF S D G V
  }⟩

end DedekindZetaZeroFree.KPCuspChart

end
end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGLHyperbolic.CompactStabilizer
section






namespace DedekindZetaZeroFree.KPCompactStabilizerHaarSources

noncomputable section
open scoped Classical ENNReal Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure

abbrev G (d : ℕ) := KPArithmeticAction.ProjectiveGroup d

abbrev X (d : ℕ) := KPArch.Space d

def o (d : ℕ) : X d := fun _ => (0, 0)

def K (d : ℕ) : Subgroup (G d) := MulAction.stabilizer (G d) (o d)

instance groupMeasurableSpace (d : ℕ) : MeasurableSpace (G d) := borel _

instance groupBorelSpace (d : ℕ) : BorelSpace (G d) := ⟨rfl⟩

instance stabilizerMeasurableSpace (d : ℕ) : MeasurableSpace (K d) := borel _

instance stabilizerBorelSpace (d : ℕ) : BorelSpace (K d) := ⟨rfl⟩

instance glLocallyCompact :
    LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  Units.isOpenEmbedding_val.locallyCompactSpace

instance glSecondCountable :
    SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

instance projectiveLocallyCompact :
    LocallyCompactSpace (Matrix.ProjGenLinGroup (Fin 2) ℂ) :=
  inferInstanceAs (LocallyCompactSpace
    (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

instance projectiveSecondCountable :
    SecondCountableTopology (Matrix.ProjGenLinGroup (Fin 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology
    (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

instance groupLocallyCompact (d : ℕ) : LocallyCompactSpace (G d) :=
  inferInstanceAs (LocallyCompactSpace (Fin d → Matrix.ProjGenLinGroup (Fin 2) ℂ))

instance groupSecondCountable (d : ℕ) : SecondCountableTopology (G d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Matrix.ProjGenLinGroup (Fin 2) ℂ))

theorem stabilizer_isCompact (d : ℕ) : IsCompact (K d : Set (G d)) :=
  KPArithmeticAction.product_origin_stabilizer_compact d

instance stabilizerCompactSpace (d : ℕ) : CompactSpace (K d) :=
  isCompact_iff_compactSpace.mp (stabilizer_isCompact d)

instance stabilizerLocallyCompact (d : ℕ) : LocallyCompactSpace (K d) :=
  inferInstance

instance stabilizerSecondCountable (d : ℕ) : SecondCountableTopology (K d) :=
  inferInstanceAs (SecondCountableTopology ↥(K d : Set (G d)))

def stabilizerHaar (d : ℕ) : Measure (K d) :=
  haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (K d))

instance stabilizerHaar_isHaarMeasure (d : ℕ) : (stabilizerHaar d).IsHaarMeasure := by
  unfold stabilizerHaar
  infer_instance

instance stabilizerHaar_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (stabilizerHaar d) where
  measure_univ := by
    exact haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (K d)))

end

end DedekindZetaZeroFree.KPCompactStabilizerHaarSources

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGL.CompactStabilizerLift
section






namespace DedekindZetaZeroFree.KPCompactStabilizerHaarSources

noncomputable section
open scoped Classical ENNReal
open MeasureTheory

 def cocycle (d : ℕ) (a : G d) (x : X d) : K d :=
  ⟨(KPArithmeticAction.productProjectiveSection d (a • x))⁻¹ * a *
    KPArithmeticAction.productProjectiveSection d x, by
    change ((KPArithmeticAction.productProjectiveSection d (a • x))⁻¹ * a *
      KPArithmeticAction.productProjectiveSection d x) • o d = o d
    rw [mul_smul, mul_smul]
    change (KPArithmeticAction.productProjectiveSection d (a • x))⁻¹ •
      (a • (KPArithmeticAction.productProjectiveSection d x • (fun _ => (0, 0)))) = _
    rw [KPArithmeticAction.productProjectiveSection_action]
    apply inv_smul_eq_iff.mpr
    exact (KPArithmeticAction.productProjectiveSection_action d (a • x)).symm⟩

set_option maxHeartbeats 800000 in
 theorem cocycle_continuous (d : ℕ) (a : G d) : Continuous (cocycle d a) := by
  have hc : Continuous (fun x : X d =>
      (KPArithmeticAction.productProjectiveSection d (a • x))⁻¹ * a *
        KPArithmeticAction.productProjectiveSection d x) := by
    have hs := KPArithmeticAction.productProjectiveSection_continuous d
    have ha : Continuous (fun x : X d => a • x) := continuous_const_smul a
    have hb : Continuous (fun x : X d =>
      (KPArithmeticAction.productProjectiveSection d (a • x))⁻¹) := (hs.comp ha).inv
    have hm : Continuous (fun x : X d =>
      (KPArithmeticAction.productProjectiveSection d (a • x))⁻¹ * a) := hb.mul_const a
    exact hm.mul hs
  exact hc.subtype_mk (fun x => (cocycle d a x).property)

set_option maxHeartbeats 800000 in

theorem compact_fiber_lift_isHaar (d : ℕ)
    (e : G d ≃ₜ (X d × K d))
    (he : ∀ x k, e.symm (x, k) =
      KPArithmeticAction.productProjectiveSection d x * (k : G d))
    (ν : Measure (X d))
    (hfinite : IsFiniteMeasureOnCompacts ν)
    (hpositive : ν.IsOpenPosMeasure)
    (hinvariant : SMulInvariantMeasure (G d) (X d) ν)
    (dk : Measure (K d)) (hdk : dk.IsHaarMeasure)
    (hprob : IsProbabilityMeasure dk) :
    (Measure.map e.symm (ν.prod dk)).IsHaarMeasure := by
  have :=  hfinite
  have :=  hpositive
  have :=  hinvariant
  have :=  hdk
  have :=  hprob
  have : IsFiniteMeasureOnCompacts (Measure.map e.symm (ν.prod dk)) :=
    Measure.IsFiniteMeasureOnCompacts.map (ν.prod dk) e.symm
  have : (Measure.map e.symm (ν.prod dk)).IsOpenPosMeasure :=
    e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  refine { map_mul_left_eq_self := fun a => ?_ }
  have hgm : Measurable (Function.uncurry (fun x k => cocycle d a x * k)) := by
    exact (((cocycle_continuous d a).comp continuous_fst).mul continuous_snd).measurable
  have hp := (measurePreserving_smul a ν).skew_product hgm
    (Filter.Eventually.of_forall (fun x => map_mul_left_eq_self dk (cocycle d a x)))
  have hh : (fun p : X d × K d => e.symm (a • p.1, cocycle d a p.1 * p.2)) =
      (fun p : X d × K d => a * e.symm p) := by
    funext p
    rw [he, he]
    change KPArithmeticAction.productProjectiveSection d (a • p.1) *
      (((KPArithmeticAction.productProjectiveSection d (a • p.1))⁻¹ * a *
        KPArithmeticAction.productProjectiveSection d p.1) * (p.2 : G d)) = _
    simp only [mul_assoc, mul_inv_cancel_left]
  rw [Measure.map_map (measurable_const_mul a) e.symm.measurable]
  have hh' := congrArg (Measure.map e.symm) hp.map_eq
  rw [Measure.map_map e.symm.measurable hp.measurable] at hh'
  simpa only [Function.comp_def, hh] using hh'

end

end DedekindZetaZeroFree.KPCompactStabilizerHaarSources

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGL.HyperbolicVolume
section






namespace DedekindZetaZeroFree.KPCompactStabilizerHaarSources

open MeasureTheory

theorem hyperbolic_volume_properties (d : ℕ) :
    IsFiniteMeasureOnCompacts (KPArch.hyperbolicVolume d) ∧
      (KPArch.hyperbolicVolume d).IsOpenPosMeasure ∧
      SMulInvariantMeasure (G d) (X d) (KPArch.hyperbolicVolume d) := by
  classical
  have hc : Continuous (KPArch.volumeDensity d) := by
    unfold KPArch.volumeDensity KPArch.height
    apply continuous_finsetProd
    intro i _
    exact ((Real.continuous_exp.comp ((continuous_apply i).snd)).inv₀
      (fun z => Real.exp_ne_zero _)).pow 2
  have hp (z : X d) : 0 < KPArch.volumeDensity d z := by
    unfold KPArch.volumeDensity
    apply Finset.prod_pos
    intro i _
    exact sq_pos_of_pos (inv_pos.mpr (Real.exp_pos _))
  haveI : IsLocallyFiniteMeasure (KPArch.hyperbolicVolume d) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hc
  refine ⟨inferInstance, ?_, ?_⟩
  · exact (withDensity_absolutelyContinuous' hc.measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hp z)).ne')).isOpenPosMeasure
  · refine ⟨fun g s hs => ?_⟩
    choose h hh using fun i => Matrix.ProjGenLinGroup.mk_surjective (g i)
    have hg : g = fun i => Matrix.ProjGenLinGroup.mk (h i) := by
      funext i
      exact (hh i).symm
    have he : (fun z : X d => g • z) = KPArch.productAction d h := by
      funext z
      rw [hg]
      exact KPArithmeticAction.productProjectiveAction_mk d h z
    rw [he]
    have hm := congrArg (fun μ : Measure (X d) => μ s)
      (KPArch.hyperbolicVolume_invariant d h)
    rw [Measure.map_apply (KPArch.productAction_contDiff d h).continuous.measurable hs] at hm
    exact hm

end DedekindZetaZeroFree.KPCompactStabilizerHaarSources

end

-- Begin source: DedekindZetaZeroFree.Geometry.PGL.IwasawaTrivialization
section






namespace DedekindZetaZeroFree.KPCompactStabilizerHaarSources

theorem product_iwasawa_homeomorph (d : ℕ) :
    ∃ e : G d ≃ₜ (X d × K d),
      (∀ g, (e g).1 = g • o d) ∧
      ∀ x k, e.symm (x, k) = KPArithmeticAction.productProjectiveSection d x * (k : G d) := by
  let s : X d → G d := KPArithmeticAction.productProjectiveSection d
  have hs : Continuous s := KPArithmeticAction.productProjectiveSection_continuous d
  have hso (x : X d) : s x • o d = x :=
    KPArithmeticAction.productProjectiveSection_action d x
  let t : G d → K d := fun g => ⟨(s (g • o d))⁻¹ * g, by
    change ((s (g • o d))⁻¹ * g) • o d = o d
    rw [mul_smul]
    exact inv_smul_eq_iff.mpr (hso (g • o d)).symm⟩
  have ht : Continuous t := by
    apply Continuous.subtype_mk
    exact (hs.comp (continuous_id.smul continuous_const)).inv.mul continuous_id
  let e : G d ≃ₜ (X d × K d) :=
    { toFun := fun g => (g • o d, t g)
      invFun := fun p => s p.1 * (p.2 : G d)
      left_inv := by
        intro g
        change s (g • o d) * ((s (g • o d))⁻¹ * g) = g
        simp
      right_inv := by
        rintro ⟨x, k⟩
        have hk : (k : G d) • o d = o d := k.property
        have hx : (s x * (k : G d)) • o d = x := by
          rw [mul_smul, hk, hso]
        apply Prod.ext
        · exact hx
        · apply Subtype.ext
          change (s ((s x * (k : G d)) • o d))⁻¹ *
            (s x * (k : G d)) = (k : G d)
          rw [hx]
          simp
      continuous_toFun := (continuous_id.smul continuous_const).prodMk ht
      continuous_invFun := (hs.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd) }
  exact ⟨e, fun _ => rfl, fun _ _ => rfl⟩

end DedekindZetaZeroFree.KPCompactStabilizerHaarSources

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGL.HyperbolicPushforward
section








namespace DedekindZetaZeroFree.KPCompactStabilizerHaarSources

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

theorem arch_haar_pushforward_hyperbolic (d : ℕ) (μ : Measure (G d))
    [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧
      Measure.map (fun g : G d => g • o d) μ =
        (c : ℝ≥0∞) • KPArch.hyperbolicVolume d := by
  obtain ⟨e, heOrbit, heFiber⟩ := product_iwasawa_homeomorph d
  obtain ⟨hfinite, hpositive, hinvariant⟩ := hyperbolic_volume_properties d
  let ν : Measure (G d) :=
    Measure.map e.symm ((KPArch.hyperbolicVolume d).prod (stabilizerHaar d))
  have : ν.IsHaarMeasure := compact_fiber_lift_isHaar d e heFiber
    (KPArch.hyperbolicVolume d) hfinite hpositive hinvariant
    (stabilizerHaar d) inferInstance inferInstance
  refine ⟨Measure.haarScalarFactor μ ν,
    Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν, ?_⟩
  have hμ := Measure.isMulLeftInvariant_eq_smul μ ν
  have horbit : Measure.map (fun g : G d => g • o d) ν =
      KPArch.hyperbolicVolume d := by
    have hcomp : (fun p : X d × K d => e.symm p • o d) = Prod.fst := by
      funext p
      rw [← heOrbit (e.symm p), e.apply_symm_apply]
    change Measure.map (fun g : G d => g • o d)
      (Measure.map e.symm ((KPArch.hyperbolicVolume d).prod (stabilizerHaar d))) = _
    have hm : Measurable (fun g : G d => g • o d) :=
      (show Continuous (fun g : G d => g • o d) from
        continuous_id.smul continuous_const).measurable
    rw [Measure.map_map hm e.symm.measurable]
    simp only [Function.comp_def, hcomp, Measure.map_fst_prod,
      measure_univ, one_smul]
  calc
    Measure.map (fun g : G d => g • o d) μ =
        Measure.map (fun g : G d => g • o d) (Measure.haarScalarFactor μ ν • ν) :=
      congrArg (Measure.map (fun g : G d => g • o d)) hμ
    _ = (Measure.haarScalarFactor μ ν : ℝ≥0∞) • KPArch.hyperbolicVolume d := by
      have hm : AEMeasurable (fun g : G d => g • o d) ν :=
        (show Continuous (fun g : G d => g • o d) from
          continuous_id.smul continuous_const).measurable.aemeasurable
      rw [Measure.map_smul _ hm, horbit]
      rfl

end

end DedekindZetaZeroFree.KPCompactStabilizerHaarSources

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.FinitePlaces.IdealCosetDecomposition
section









section

noncomputable section
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain Topology Filter

namespace DedekindZetaZeroFree.PoissonFinite.BallExpansion

section Helpers

variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
set_option quotPrecheck false
local notation "X" => ((v : S) → v.val.adicCompletion F)
private lemma small {s : Set X} (hs : s ∈ 𝓝 (0 : X)) :
    ∃ k : S → ℤ, {x : X | ∀ v, Valued.v (x v) ≤ WithZero.exp (-k v)} ⊆ s := by
  rw [nhds_pi] at hs
  obtain ⟨I, t, ht, hts⟩ := Filter.mem_pi'.mp hs
  have hh (v : S) : ∃ k : ℤ, {x : v.val.adicCompletion F | Valued.v x ≤ WithZero.exp (-k)} ⊆ t v := by
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp (ht v)
    have hn : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 := by
      simpa using γ.ne_zero
    obtain ⟨n, hn'⟩ := WithZero.exists_exp_neg_natCast_lt hn
    refine ⟨n, fun x hx => hγ ?_⟩
    rw [Set.mem_setOf_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact hx.trans_lt hn'
  choose k hk using hh
  exact ⟨k, fun x hx => hts (fun v _ => hk v (hx v))⟩
private lemma openBall (k : S → ℤ) (b : X) :
    IsOpen {x : X | ∀ v, Valued.v (x v - b v) ≤ WithZero.exp (-k v)} := by
  have ho (v : S) : IsOpen {x : v.val.adicCompletion F | Valued.v x ≤ WithZero.exp (-k v)} := by
    obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v.val (WithZero.exp (-k v))
    have hn : (Valued.v.restrict a) ≠ 0 := by
      intro h
      have ha0 : a = 0 := (Valued.v.restrict.map_eq_zero_iff).mp h
      exact WithZero.exp_ne_zero (ha.symm.trans (by simp [ha0]))
    convert Valued.isOpen_closedBall (v.val.adicCompletion F) hn using 1
    ext x
    simp only [Set.mem_setOf_eq, Valuation.restrict_le_iff, ha]
  convert isOpen_iInter_of_finite (fun v : S => (ho v).preimage (by fun_prop : Continuous (fun x : X => x v - b v))) using 1
  ext x
  simp
private lemma uniform (φ : X → ℂ) (hl : IsLocallyConstant φ) (hc : HasCompactSupport φ) :
    ∃ k : S → ℤ, ∀ x y : X, (∀ v, Valued.v (x v - y v) ≤ WithZero.exp (-k v)) → φ x = φ y := by
  letI : UniformSpace ℂ := ⊥
  letI : TopologicalSpace ℂ := (inferInstance : UniformSpace ℂ).toTopologicalSpace
  have hu : UniformContinuous φ := hc.uniformContinuous_of_continuous hl.continuous
  have hd : {p : ℂ × ℂ | p.1 = p.2} ∈ uniformity ℂ := by
    change _ ∈ 𝓟 (Set.diagonal ℂ)
    exact Set.Subset.rfl
  have he := uniformContinuous_def.mp hu _ hd
  rw [uniformity_eq_comap_nhds_zero X] at he
  obtain ⟨s, hs, hse⟩ := Filter.mem_comap.mp he
  obtain ⟨k, hk⟩ := small F S hs
  refine ⟨k, fun x y h => ?_⟩
  have hh : (x, y) ∈ (fun p : X × X => p.2 - p.1) ⁻¹' s :=
    hk (fun v => by simpa only [Pi.sub_apply, Valuation.map_sub_swap] using h v)
  exact hse hh
private lemma transBall (k : S → ℤ) (x y z : X)
    (hxy : ∀ v, Valued.v (x v - y v) ≤ WithZero.exp (-k v))
    (hyz : ∀ v, Valued.v (y v - z v) ≤ WithZero.exp (-k v)) :
    ∀ v, Valued.v (x v - z v) ≤ WithZero.exp (-k v) := by
  intro v
  rw [show x v - z v = (x v - y v) + (y v - z v) by ring]
  exact (Valued.v.map_add _ _).trans (max_le (hxy v) (hyz v))

end Helpers

theorem exists_uniform_ball_expansion
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (φ : ((v : S) → v.val.adicCompletion F) → ℂ) (hlocal : IsLocallyConstant φ)
    (hsupport : HasCompactSupport φ) :
    ∃ (k : S → ℤ) (n : ℕ) (b : Fin n → ((v : S) → v.val.adicCompletion F)) (c : Fin n → ℂ),
      ∀ x : ((v : S) → v.val.adicCompletion F),
        φ x = ∑ j, c j *
          (if ∀ v : S,
            (Valued.v (x v - b j v) : WithZero (Multiplicative ℤ)) ≤
              WithZero.exp (-k v) then (1 : ℂ) else 0) := by
  obtain ⟨k, hk⟩ := uniform F S φ hlocal hsupport
  let r : Setoid ((v : S) → v.val.adicCompletion F) :=
    { r := fun x y => ∀ v : S, Valued.v (x v - y v) ≤ WithZero.exp (-k v)
      iseqv := ⟨fun x v => by simp,
        fun h v => by rw [Valuation.map_sub_swap]; exact h v,
        fun h₁ h₂ => transBall F S k _ _ _ h₁ h₂⟩ }
  let q : ((v : S) → v.val.adicCompletion F) → Quotient r := Quotient.mk r
  letI : TopologicalSpace (Quotient r) := ⊥
  letI : DiscreteTopology (Quotient r) := discreteTopology_bot _
  have hql : IsLocallyConstant q := by
    apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro x
    convert openBall F S k x using 1
    ext y
    exact Quotient.eq
  have hf : (q '' tsupport φ).Finite :=
    isCompact_iff_finite.mp (hsupport.image hql.continuous)
  let t := hf.toFinset
  have hmem (x : ((v : S) → v.val.adicCompletion F)) (hx : φ x ≠ 0) : q x ∈ t := by
    exact hf.mem_toFinset.mpr ⟨x, subset_tsupport φ hx, rfl⟩
  have heq (x : ((v : S) → v.val.adicCompletion F)) (j : Quotient r) :
      (∀ v : S, Valued.v (x v - j.out v) ≤ WithZero.exp (-k v)) ↔ q x = j := by
    change r.r x j.out ↔ _
    rw [← Quotient.eq]
    change q x = Quotient.mk r j.out ↔ q x = j
    rw [Quotient.out_eq]
  have hsum (x : ((v : S) → v.val.adicCompletion F)) : φ x = ∑ j : t, φ j.val.out *
      (if ∀ v : S, Valued.v (x v - j.val.out v) ≤ WithZero.exp (-k v) then (1 : ℂ) else 0) := by
    simp_rw [heq]
    by_cases hx : q x ∈ t
    · let j : t := ⟨q x, hx⟩
      rw [Finset.sum_eq_single j]
      · simp only [j, ↓reduceIte, mul_one]
        exact hk x (q x).out ((heq x (q x)).mpr rfl)
      · intro i _ hij
        have hne : q x ≠ i.val := by
          intro hi
          apply hij
          exact Subtype.ext hi.symm
        simp [hne]
      · simp
    · have hz : φ x = 0 := by
        by_contra h
        exact hx (hmem x h)
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hne : q x ≠ j.val := fun h => hx (h.symm ▸ j.property)
      simp [hne]
  let e := (Fintype.equivFin t).symm
  refine ⟨k, Fintype.card t, fun j => (e j).val.out, fun j => φ (e j).val.out, fun x => ?_⟩
  rw [hsum x]
  exact (Equiv.sum_comp e _).symm

end DedekindZetaZeroFree.PoissonFinite.BallExpansion

end

end

section

noncomputable section
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PoissonFinite.BallExpansion

private theorem le_of_counts (F : Type) [Field F] [NumberField F]
    (I J : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, FractionalIdeal.count F v J ≤ FractionalIdeal.count F v I) : I ≤ J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hJ]
  have hs (A : FractionalIdeal (RingOfIntegers F)⁰ F) :
      Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (RingOfIntegers F) =>
        (FractionalIdeal.coeIdeal v.asIdeal : FractionalIdeal (RingOfIntegers F)⁰ F) ^
          FractionalIdeal.count F v A) := by
    apply Set.Finite.subset (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors A))
    intro v hv hz
    exact hv (by simp [hz])
  apply finprod_le_finprod (hs I) (hs J)
  intro v
  apply zpow_le_zpow_right_of_le_one₀ _ _ (h v)
  · exact bot_lt_iff_ne_bot.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  · exact FractionalIdeal.coeIdeal_le_one

private theorem mem_iff_valuations (F : Type) [Field F] [NumberField F]
    (I : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) (x : F) :
    x ∈ I ↔ ∀ v, v.valuation F x ≤ WithZero.exp (-FractionalIdeal.count F v I) := by
  by_cases hx : x = 0
  · subst x
    simp only [FractionalIdeal.zero_mem, true_iff]
    intro v
    simp
  let P := FractionalIdeal.spanSingleton (RingOfIntegers F)⁰ x
  have hP : P ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  have hv (v : HeightOneSpectrum (RingOfIntegers F)) :
      v.valuation F x = WithZero.exp (-FractionalIdeal.count F v P) :=
    SUnitGroup.valuation_eq_exp_neg_count (Units.mk0 x hx) v
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  constructor
  · intro h v
    rw [hv, WithZero.exp_le_exp, neg_le_neg_iff]
    exact FractionalIdeal.count_mono F v hP h
  · intro h
    apply le_of_counts F P I hP hI
    intro v
    simpa only [hv, WithZero.exp_le_exp, neg_le_neg_iff] using h v

private theorem count_ball (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    (w : HeightOneSpectrum (RingOfIntegers F)) :
    FractionalIdeal.count F w (∏ v : S,
      (FractionalIdeal.coeIdeal v.val.asIdeal) ^ k v) =
      if h : w ∈ S then k ⟨w, h⟩ else 0 := by
  rw [FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal,
      mul_ite, mul_one, mul_zero]
    by_cases h : w ∈ S
    · rw [dif_pos h]
      have he (v : S) : (v.val = w) ↔ v = ⟨w, h⟩ := by simp [Subtype.ext_iff]
      simp_rw [he]
      simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg]
      intro he
      exact h (he ▸ v.property)
  · intro v _
    exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot)

private theorem mem_ball (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    (m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F) :
    (m : F) ∈ (∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal) ^ k v :
      FractionalIdeal (RingOfIntegers F)⁰ F) ↔
    ∀ v : S, v.val.valuation F (m : F) ≤ WithZero.exp (-k v) := by
  rw [mem_iff_valuations F _ (Finset.prod_ne_zero_iff.mpr (fun v _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot)))]
  simp only [count_ball]
  constructor
  · intro h v
    simpa only [dif_pos v.property] using h v.val
  · intro h v
    by_cases hv : v ∈ S
    · simpa only [dif_pos hv] using h ⟨v, hv⟩
    · simpa only [dif_neg hv, neg_zero, WithZero.exp_zero] using m.property v hv

private theorem exists_ball_center (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (k : S → ℤ) (b : (v : S) → v.val.adicCompletion F) :
    ∃ a : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F,
       ∀ v : S, (Valued.v (FinitePlace.embedding v.val (a : F) - b v) : WithZero (Multiplicative ℤ)) ≤
        WithZero.exp (-k v) := by
  obtain ⟨d, hd, _, hout, hin, hclear⟩ := DedekindZetaZeroFree.sSupported_denominator F S
  obtain ⟨t, ht⟩ := hclear b k
  have hdF : (d : F) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (RingOfIntegers F) F)).mpr hd
  let y (v : S) : v.val.adicCompletionIntegers F :=
    ⟨algebraMap F (v.val.adicCompletion F) (d : F) ^ t * b v, (ht v).1⟩
  let n (v : S) : ℕ := (k v + (t : ℤ) * (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ)).toNat
  obtain ⟨a, ha⟩ := DedekindZetaZeroFree.sIntegral_crt F S y n
  have hquot : ∀ w : HeightOneSpectrum (RingOfIntegers F), w ∉ S →
      w.valuation F ((a : F) / (d : F) ^ t) ≤ 1 := by
    intro w hw
    rw [Valuation.map_div, Valuation.map_pow, w.valuation_of_algebraMap (K := F),
      w.valuation_of_algebraMap (K := F)]
    have hval : w.intValuation d = 1 := by
      by_cases ha : d = 0
      · contradiction
      · rw [w.intValuation_eq_exp_neg_multiplicity ha, hout w hw, Nat.cast_zero,
          neg_zero, WithZero.exp_zero]
    simp [hval, w.intValuation_le_one]
  let center : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F :=
    ⟨(a : F) / (d : F) ^ t, hquot⟩
  refine ⟨center, ?_⟩
  intro v
  have hv : (0 : ℤ) ≤ k v + (t : ℤ) *
      (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ) := (ht v).2
  have hn : ((n v : ℕ) : ℤ) = k v + (t : ℤ) *
      (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ) := Int.toNat_of_nonneg hv
  have hdlocal : (Valued.v (algebraMap F (v.val.adicCompletion F) (d : F)) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-(multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ)) := by
    change Valued.v (FinitePlace.embedding v.val (d : F)) = _
    rw [FinitePlace.embedding_apply, HeightOneSpectrum.adicCompletion.valued_coe,
      v.val.valuation_of_algebraMap (K := F), v.val.intValuation_eq_exp_neg_multiplicity hd]
  have hcr : (Valued.v ((y v : v.val.adicCompletion F) -
      algebraMap F (v.val.adicCompletion F) (a : F)) : WithZero (Multiplicative ℤ)) ≤
      WithZero.exp (-(n v : ℤ)) := ha v
  have hm : algebraMap F (v.val.adicCompletion F) (d : F) ^ t *
      (FinitePlace.embedding v.val (center : F) - b v) =
      algebraMap F (v.val.adicCompletion F) (a : F) - (y v : v.val.adicCompletion F) := by
    dsimp [center, y]
    change algebraMap F (v.val.adicCompletion F) (d : F) ^ t *
      (algebraMap F (v.val.adicCompletion F) ((a : F) / (d : F) ^ t) - b v) = _
    rw [map_div₀ (algebraMap F (v.val.adicCompletion F)), map_pow]
    field_simp [(map_ne_zero (algebraMap F (v.val.adicCompletion F))).mpr hdF]
  have hval := congrArg (fun z : v.val.adicCompletion F =>
      (Valued.v z : WithZero (Multiplicative ℤ))) hm
  rw [map_mul, map_pow, hdlocal] at hval
  rw [← Valuation.map_sub_swap] at hcr
  rw [hn] at hcr
  have hexp : WithZero.exp (-(k v + (t : ℤ) *
      (multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ))) =
      WithZero.exp (-(multiplicity v.val.asIdeal (Ideal.span {d}) : ℤ)) ^ t *
        WithZero.exp (-k v) := by
    rw [← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  rw [hexp, ← hval] at hcr
  exact (mul_le_mul_iff_right₀ (pow_pos (bot_lt_iff_ne_bot.mpr WithZero.exp_ne_zero) t)).mp hcr

theorem valuation_ball_fiber_eq_ideal_coset
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (k : S → ℤ) (b : ((v : S) → v.val.adicCompletion F)) :
    ∃ t : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F,
      ∀ m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F,
        (∀ v : S,
          (Valued.v (NumberField.FinitePlace.embedding v.val (m : F) - b v) : WithZero (Multiplicative ℤ)) ≤
            WithZero.exp (-k v)) ↔
        (m : F) - (t : F) ∈
          (∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal) ^ k v :
            FractionalIdeal (RingOfIntegers F)⁰ F) := by
  obtain ⟨t, ht⟩ := exists_ball_center F S k b
  refine ⟨t, fun m => ?_⟩
  let mt : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F := m - t
  change (∀ v : S, Valued.v (FinitePlace.embedding v.val (m : F) - b v) ≤
    WithZero.exp (-k v)) ↔ (mt : F) ∈ _
  rw [mem_ball F S k mt]
  have hval (v : S) : Valued.v (FinitePlace.embedding v.val (mt : F)) =
      v.val.valuation F (mt : F) := HeightOneSpectrum.adicCompletion.valued_coe _ _ _
  simp_rw [← hval]
  have hcoe : (mt : F) = (m : F) - (t : F) := rfl
  constructor
  · intro hm v
    have heq : FinitePlace.embedding v.val (mt : F) =
        (FinitePlace.embedding v.val (m : F) - b v) -
        (FinitePlace.embedding v.val (t : F) - b v) := by
      rw [hcoe, map_sub]; ring
    rw [heq]
    exact Valuation.map_sub_le _ (hm v) (ht v)
  · intro hm v
    have heq : FinitePlace.embedding v.val (m : F) - b v =
        FinitePlace.embedding v.val (mt : F) + (FinitePlace.embedding v.val (t : F) - b v) := by
      rw [hcoe, map_sub]; ring
    rw [heq]
    exact Valuation.map_add_le _ (hm v) (ht v)

end DedekindZetaZeroFree.PoissonFinite.BallExpansion

end

end

section

noncomputable section
open scoped Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PoissonFinite.BallExpansion

open scoped Topology
open Set

private theorem compact_support_periods {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (φ : G → ℂ) (hlocal : IsLocallyConstant φ) (hsupport : HasCompactSupport φ) :
    ∃ U : AddSubgroup G, IsOpen (U : Set G) ∧ ∀ u ∈ U, ∀ x, φ (u + x) = φ x := by
  let U : AddSubgroup G :=
    { carrier := {u | ∀ x, φ (u + x) = φ x}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv x
        rw [add_assoc, hu, hv]
      neg_mem' := by
        intro u hu x
        simpa using (hu (-u + x)).symm }
  have hn : IsOpen {p : G × G | φ (p.1 + p.2) = φ p.2} := by
    exact ((hlocal.comp_continuous (continuous_fst.add continuous_snd)).prodMk
      (hlocal.comp_continuous continuous_snd)) {q : ℂ × ℂ | q.1 = q.2}
  obtain ⟨V, W, hVo, hWo, h0V, hKW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : G))) hsupport.isCompact hn
      (by
        intro p hp
        have hp0 : p.1 = 0 := hp.1
        change φ (p.1 + p.2) = φ p.2
        rw [hp0, zero_add])
  have h0 : (0 : G) ∈ V := h0V (by simp)
  have hN : V ∩ (fun u : G => -u) ⁻¹' V ∈ 𝓝 (0 : G) :=
    (hVo.inter (hVo.preimage continuous_neg)).mem_nhds (by simpa using And.intro h0 h0)
  have hNU : V ∩ (fun u : G => -u) ⁻¹' V ⊆ (U : Set G) := by
    intro u hu x
    by_cases hx : φ x = 0
    · by_cases hux : φ (u + x) = 0
      · rw [hx, hux]
      · have hK : u + x ∈ tsupport φ := subset_closure hux
        have heq := hVW (show (-u, u + x) ∈ V ×ˢ W from ⟨hu.2, hKW hK⟩)
        simpa using heq.symm
    · exact hVW (show (u, x) ∈ V ×ˢ W from ⟨hu.1, hKW (subset_closure hx)⟩)
  exact ⟨U, U.isOpen_of_mem_nhds (Filter.mem_of_superset hN hNU), fun _ hu => hu⟩

theorem exists_open_period_subgroup
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (φ : ((v : S) → v.val.adicCompletion F) → ℂ) (hlocal : IsLocallyConstant φ)
    (hsupport : HasCompactSupport φ) :
    ∃ U : AddSubgroup (((v : S) → v.val.adicCompletion F)), IsOpen (U : Set (((v : S) → v.val.adicCompletion F))) ∧
      ∀ u ∈ U, ∀ x : ((v : S) → v.val.adicCompletion F), φ (u + x) = φ x := by
  exact compact_support_periods φ hlocal hsupport

end DedekindZetaZeroFree.PoissonFinite.BallExpansion

end

end

section

noncomputable section
open scoped Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PoissonFinite.BallExpansion

theorem isCompact_phase_annihilator
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, ∃ x, e v x ≠ 1)
    (U : AddSubgroup (((v : S) → v.val.adicCompletion F))) (hopen : IsOpen (U : Set (((v : S) → v.val.adicCompletion F)))) :
    IsCompact {y : ((v : S) → v.val.adicCompletion F) | ∀ u ∈ U,
      (∏ v : S, (e v (-u v * y v) : ℂ)) = 1} := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 U.zero_mem
  choose t ht using hne
  have hclosed : IsClosed {y : ((v : S) → v.val.adicCompletion F) | ∀ u ∈ U,
      (∏ v : S, (e v (-u v * y v) : ℂ)) = 1} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
    apply isClosed_eq _ continuous_const
    exact continuous_finsetProd _ fun v _ =>
      (continuous_subtype_val.comp (he v)).comp
        (continuous_const.mul (continuous_apply v))
  have hcompact : IsCompact {y : ((v : S) → v.val.adicCompletion F) |
      ∀ v, y v ∈ Metric.closedBall 0 (‖t v‖ / ε)} :=
    isCompact_pi_infinite fun v => isCompact_closedBall _ _
  apply hcompact.of_isClosed_subset hclosed
  intro y hy v
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlarge
  have hyv : y v ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hlarge
    exact (not_lt_of_ge (div_nonneg (norm_nonneg _) hε.le)) hlarge
  have hsmall : ‖-t v / y v‖ < ε := by
    rw [norm_div, norm_neg]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hyv)).mpr
      (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hlarge)
  have hu : Pi.single v (-t v / y v) ∈ U := by
    apply hball
    simpa only [Metric.mem_ball, dist_zero_right, Pi.norm_single] using hsmall
  have hphase := hy _ hu
  have hprod : (∏ w : S, (e w (-((Pi.single v (-t v / y v) : ((w : S) → w.val.adicCompletion F)) w) * y w) : ℂ)) =
      (e v (t v) : ℂ) := by
    rw [Finset.prod_eq_single v]
    · simp [hyv]
    · intro w _ hw
      simp [Pi.single_eq_of_ne hw]
    · simp
  rw [hprod] at hphase
  exact ht v (Circle.coe_injective (by simpa using hphase))

end DedekindZetaZeroFree.PoissonFinite.BallExpansion

end

end

section

noncomputable section
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PoissonFinite.BallExpansion

theorem finite_completion_sigmaCompact
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    SigmaCompactSpace (v.adicCompletion F) := by
  infer_instance

end DedekindZetaZeroFree.PoissonFinite.BallExpansion

end

end

section

noncomputable section
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace PoissonFinite

variable (F : Type) [Field F] [NumberField F]

abbrev Space (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  (v : S) → v.val.adicCompletion F

def diagonal (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (m : F) : Space F S :=
  fun v => NumberField.FinitePlace.embedding v.val m

def idealCosetIndicator (I : FractionalIdeal (RingOfIntegers F)⁰ F) (t m : F) : ℂ :=
  if m - t ∈ I then 1 else 0

theorem exists_ideal_coset_decomposition
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (φ : Space F S → ℂ)
    (hlocal : IsLocallyConstant φ) (hsupport : HasCompactSupport φ) :
    ∃ (I : FractionalIdeal (RingOfIntegers F)⁰ F) (n : ℕ)
      (t : Fin n → F) (c : Fin n → ℂ), I ≠ 0 ∧
      ∀ m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F,
        φ (diagonal F S m) = ∑ j, c j * idealCosetIndicator F I (t j) m := by
  obtain ⟨k, n, b, c, hφ⟩ := BallExpansion.exists_uniform_ball_expansion F S φ hlocal hsupport
  have hfiber := fun j : Fin n => BallExpansion.valuation_ball_fiber_eq_ideal_coset F S k (b j)
  choose t ht using hfiber
  let I : FractionalIdeal (RingOfIntegers F)⁰ F :=
    ∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal) ^ k v
  refine ⟨I, n, (fun j => (t j : F)), c, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    apply zpow_ne_zero
    exact FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot
  · intro m
    rw [hφ]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    simp only [idealCosetIndicator, diagonal, ht j m, I]

theorem product_exists_ideal_coset_decomposition
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) :
    ∃ (I : FractionalIdeal (RingOfIntegers F)⁰ F) (n : ℕ)
      (t : Fin n → F) (c : Fin n → ℂ), I ≠ 0 ∧
      ∀ m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F,
        (∏ v : S, φ v (NumberField.FinitePlace.embedding v.val m)) =
          ∑ j, c j * idealCosetIndicator F I (t j) m := by
  let ψ : Space F S → ℂ := fun x => ∏ v : S, φ v (x v)
  have hψlocal : IsLocallyConstant ψ := by
    apply (IsLocallyConstant.iff_eventually_eq ψ).2
    intro x
    have h : ∀ v : S, ∀ᶠ y in nhds x, φ v (y v) = φ v (x v) := by
      intro v
      exact ((hlocal v).comp_continuous (continuous_apply v)).eventually_eq x
    filter_upwards [Filter.eventually_all.mpr h] with y hy
    exact Finset.prod_congr rfl (fun v _ => hy v)
  have hψsupport : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_pi_infinite (fun v : S => (hsupport v).isCompact))
    intro x hx v
    apply subset_tsupport
    exact (Finset.prod_ne_zero_iff.mp hx) v (Finset.mem_univ v)
  exact exists_ideal_coset_decomposition F S ψ hψlocal hψsupport

section Fourier

local instance completionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def fourierIntegral (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → MeasureTheory.Measure (v.val.adicCompletion F))
    (φ : Space F S → ℂ) (y : Space F S) : ℂ :=
  ∫ x, φ x * ∏ v : S, (e v (-x v * y v) : ℂ) ∂MeasureTheory.Measure.pi μ

theorem fourierIntegral_eq_zero_of_period (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → MeasureTheory.Measure (v.val.adicCompletion F))
    [(MeasureTheory.Measure.pi μ).IsAddLeftInvariant]
    (φ : Space F S → ℂ) (u y : Space F S)
    (hu : ∀ x, φ (u + x) = φ x)
    (hne : (∏ v : S, (e v (-u v * y v) : ℂ)) ≠ 1) :
    fourierIntegral F S e μ φ y = 0 := by
  let a : ℂ := ∏ v : S, (e v (-u v * y v) : ℂ)
  have ht (x : Space F S) :
      φ (u + x) * ∏ v : S, (e v (-(u + x) v * y v) : ℂ) =
        a * (φ x * ∏ v : S, (e v (-x v * y v) : ℂ)) := by
    rw [hu x]
    have hp : (∏ v : S, (e v (-(u + x) v * y v) : ℂ)) =
        a * ∏ v : S, (e v (-x v * y v) : ℂ) := by
      simp only [Pi.add_apply, neg_add, add_mul, AddChar.map_add_eq_mul,
        Circle.coe_mul, Finset.prod_mul_distrib, a]
    rw [hp]
    ring
  have hi := MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.Measure.pi μ)
    (fun x : Space F S => φ x * ∏ v : S, (e v (-x v * y v) : ℂ)) u
  simp_rw [ht] at hi
  rw [MeasureTheory.integral_const_mul] at hi
  change a * fourierIntegral F S e μ φ y = fourierIntegral F S e μ φ y at hi
  by_contra h
  exact hne ((mul_eq_right₀ h).mp hi)

theorem fourierIntegral_add_of_support_phase (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → MeasureTheory.Measure (v.val.adicCompletion F))
    (φ : Space F S → ℂ) (u y : Space F S)
    (hu : ∀ x ∈ Function.support φ, (∏ v : S, (e v (-x v * u v) : ℂ)) = 1) :
    fourierIntegral F S e μ φ (y + u) = fourierIntegral F S e μ φ y := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with x
  by_cases hx : φ x = 0
  · simp [hx]
  · have hp : (∏ v : S, (e v (-x v * (y + u) v) : ℂ)) =
        (∏ v : S, (e v (-x v * y v) : ℂ)) *
          ∏ v : S, (e v (-x v * u v) : ℂ) := by
      simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul,
        Circle.coe_mul, Finset.prod_mul_distrib]
    rw [hp, hu x hx, mul_one]

theorem fourierIntegral_isLocallyConstant_of_open_phase (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → MeasureTheory.Measure (v.val.adicCompletion F))
    (φ : Space F S → ℂ) (U : AddSubgroup (Space F S))
    (hopen : IsOpen (U : Set (Space F S)))
    (hphase : ∀ u ∈ U, ∀ x ∈ Function.support φ,
      (∏ v : S, (e v (-x v * u v) : ℂ)) = 1) :
    IsLocallyConstant (fourierIntegral F S e μ φ) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro y
  have hnb : {z : Space F S | z - y ∈ U} ∈ nhds y :=
    (hopen.preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)
  filter_upwards [hnb] with z hz
  have h := fourierIntegral_add_of_support_phase F S e μ φ (z - y) y (hphase _ hz)
  simpa only [add_sub_cancel] using h

theorem fourierIntegral_hasCompactSupport_of_period (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → MeasureTheory.Measure (v.val.adicCompletion F))
    [(MeasureTheory.Measure.pi μ).IsAddLeftInvariant]
    (φ : Space F S → ℂ) (U : AddSubgroup (Space F S))
    (hperiod : ∀ u ∈ U, ∀ x, φ (u + x) = φ x)
    (hcompact : IsCompact {y : Space F S | ∀ u ∈ U,
      (∏ v : S, (e v (-u v * y v) : ℂ)) = 1}) :
    HasCompactSupport (fourierIntegral F S e μ φ) := by
  apply HasCompactSupport.of_support_subset_isCompact hcompact
  intro y hy u hu
  by_contra hne
  exact hy (fourierIntegral_eq_zero_of_period F S e μ φ u y (hperiod u hu) hne)

end Fourier

end PoissonFinite
end DedekindZetaZeroFree

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegerLatticeNormalization
section







noncomputable section
open scoped Classical nonZeroDivisors SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree
namespace PoissonS.Covolume

variable (F : Type) [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

abbrev Space (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  PoissonArch.Space F × PoissonFinite.Space F S

def diagonalHom (S : Finset (HeightOneSpectrum (RingOfIntegers F))) : F →+ Space F S where
  toFun m := ((NumberField.mixedEmbedding.euclidean.toMixed F).symm
    (NumberField.mixedEmbedding F m), PoissonFinite.diagonal F S m)
  map_zero' := by
    apply Prod.ext
    · simp
    · funext v
      exact map_zero (NumberField.FinitePlace.embedding v.val)
  map_add' m n := by
    ext
    · simp
    · simp [PoissonFinite.diagonal]

def lattice (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (a : F) :
    AddSubgroup (Space F S) :=
  AddSubgroup.map ((diagonalHom F S).comp
    { toFun := fun m : F => a * m
      map_zero' := mul_zero a
      map_add' := fun m n => mul_add a m n })
    ((S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F).toSubring.toAddSubgroup

def differentExponent (v : HeightOneSpectrum (RingOfIntegers F)) : ℤ :=
  FractionalIdeal.count F v (FractionalIdeal.coeIdeal (differentIdeal ℤ (RingOfIntegers F)))

end PoissonS.Covolume
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.PGL.Cusps.TranslationLattice
section






noncomputable section
open scoped Classical Matrix
open MeasureTheory
namespace DedekindZetaZeroFree.KPCuspChart

 def mixedChart (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) :
    NumberField.mixedEmbedding.mixedSpace F ≃ₗ[ℝ] Horizontal F := by
  letI : IsEmpty {w : NumberField.InfinitePlace F // w.IsReal} :=
    Fintype.card_eq_zero_iff.mp hF
  let e := Fintype.equivFin {w : NumberField.InfinitePlace F // w.IsComplex}
  exact
    { toFun := fun x i => x.2 (e.symm i)
      invFun := fun x => (0, fun w => x (e w))
      left_inv := by
        intro x
        apply Prod.ext
        · ext w; exact isEmptyElim w
        · ext w; simp
      right_inv := by intro x; ext i; simp
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }

private theorem mixedChart_embedding (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (x : F) :
    mixedChart F hF (NumberField.mixedEmbedding F x) = embedding F x := by
  ext i
  simp [mixedChart, embedding, KPCusp.complexPlace]

theorem arithmetic_extension_lattice
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (hσ : σ • KPCuspArithmetic.infinity F = q) :
    ∃ D : ExtensionData F (KPCuspArithmetic.conjugatedStabilizer F Γ q σ),
      ∃ hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule,
        letI := hdisc
        IsZLattice ℝ (translationLattice F D.L).toIntSubmodule := by
  obtain ⟨hupper, J, L, E, ι, ρ, hJ, hL, hindex, hlattice, hE, hEindex,
    hinj, hsurj, hexact, hunipotent, hratio⟩ :=
    kp_cusp_arithmetic_parabolic_stabilizers F M hM Γ hΓ hcomm q σ hσ
  let D : ExtensionData F (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) :=
    { L := L
      E := E
      inclusion := ι
      ratio := ρ
      integralUnits := hE
      unitIndex := hEindex
      injective := hinj
      surjective := hsurj
      exact := hexact
      upper := hupper
      unipotentFormula := hunipotent
      ratioFormula := hratio }
  obtain ⟨hdisc, hz⟩ := hlattice
  letI := hdisc
  letI := hz
  let e := (mixedChart F hF).toContinuousLinearEquiv
  have heq : (translationLattice F L).toIntSubmodule =
      ZLattice.comap ℝ
        (L.map (NumberField.mixedEmbedding F).toAddMonoidHom).toIntSubmodule
        e.symm.toLinearMap := by
    ext x
    change x ∈ L.map (embedding F) ↔
      e.symm x ∈ L.map (NumberField.mixedEmbedding F).toAddMonoidHom
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      apply e.injective
      simpa [e] using mixedChart_embedding F hF y
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      have hh := congrArg e he
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (mixedChart_embedding F hF y).symm.trans hh
  refine ⟨D, ?_⟩
  change ∃ hdisc : DiscreteTopology (translationLattice F L).toIntSubmodule,
    letI := hdisc
    IsZLattice ℝ (translationLattice F L).toIntSubmodule
  rw [heq]
  exact ⟨inferInstance, inferInstance⟩

end DedekindZetaZeroFree.KPCuspChart

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.EquivariantAffineUnitCharts
section









noncomputable section
open scoped Classical Matrix
open MeasureTheory

namespace DedekindZetaZeroFree
namespace KPCuspCharts

abbrev Horizontal (F : Type*) [Field F] [NumberField F] :=
  Fin (KPCuspLogShape.dimension F) → ℂ

abbrev Shape (F : Type*) [Field F] [NumberField F] :=
  KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)

abbrev Cross (F : Type*) [Field F] [NumberField F] := Horizontal F × Shape F

abbrev Coordinates (F : Type*) [Field F] [NumberField F] := Cross F × ℝ

def embedding (F : Type*) [Field F] [NumberField F] : F →+ Horizontal F where
  toFun x := fun i => (KPCusp.complexPlace F i).embedding x
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

def translationLattice (F : Type*) [Field F] [NumberField F] (L : AddSubgroup F) :
    AddSubgroup (Horizontal F) := L.map (embedding F)

abbrev Torus (F : Type*) [Field F] [NumberField F] (L : AddSubgroup F) :=
  Horizontal F ⧸ translationLattice F L

abbrev Base (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) :=
  Shape F ⧸ (KPCuspLogShape.logLattice F hF E hE).toAddSubgroup

def toArch (F : Type*) [Field F] [NumberField F] (p : Coordinates F) :
    KPArch.Space (KPCuspLogShape.dimension F) :=
  fun i => (p.1.1 i, p.2 + (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)

theorem toArch_meanHeight (F : Type*) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F) (p : Coordinates F) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (toArch F p) = p.2 := by
  have hb : ∑ i, (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i = 0 := by
    exact p.1.2.property
  have hn : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  simp only [KPCuspLogShape.meanHeight, toArch, Finset.sum_add_distrib, hb,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ p.2 hn

def metric (F : Type*) [Field F] [NumberField F] (p v : Coordinates F) : ℝ :=
  KPArch.metric (KPCuspLogShape.dimension F) (toArch F p) (toArch F v)

def affine (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (v : F) (p : Coordinates F) : Coordinates F :=
  ((fun i => embedding F ((u : Fˣ) : F) i * p.1.1 i + embedding F v i,
    p.1.2 + KPCuspLogShape.logarithm F hF E hE (Additive.ofMul u)), p.2)

def crossRelation (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) : Setoid (Cross F) :=
  Setoid.comap (fun p => toArch F (p, 0))
    (MulAction.orbitRel S (KPArch.Space (KPCuspLogShape.dimension F)))

abbrev CrossQuotient (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) := Quotient (crossRelation F S)

def highRelation (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (T : ℝ) :
    Setoid {p : Coordinates F // T < p.2} :=
  Setoid.comap (fun p => toArch F p.val)
    (MulAction.orbitRel S (KPArch.Space (KPCuspLogShape.dimension F)))

abbrev HighQuotient (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (T : ℝ) := Quotient (highRelation F S T)

@[instance_reducible] def homeomorphAction {G X : Type*} [Group G] [TopologicalSpace X]
    (β : G →* (X ≃ₜ X)) : MulAction G X where
  smul g x := β g x
  one_smul x := by change (β 1) x = x; rw [map_one]; rfl
  mul_smul g h x := by change (β (g * h)) x = (β g) ((β h) x); rw [map_mul]; rfl

abbrev AffineOrbit {G X : Type*} [Group G] [TopologicalSpace X]
    (β : G →* (X ≃ₜ X)) :=
  letI := homeomorphAction β
  Quotient (MulAction.orbitRel G X)

def kernelUnits (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) : Subgroup E where
  carrier := {u | KPCuspLogShape.logarithm F hF E hE (Additive.ofMul u) = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change KPCuspLogShape.logarithm F hF E hE
      (Additive.ofMul a + Additive.ofMul b) = 0
    rw [map_add, ha, hb, add_zero]
  inv_mem' := by
    intro a ha
    change KPCuspLogShape.logarithm F hF E hE (-Additive.ofMul a) = 0
    rw [map_neg, ha, neg_zero]

abbrev CoarseFiber (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (L : AddSubgroup F) (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (β : E →* (Torus F L ≃ₜ Torus F L)) :=
  AffineOrbit (β.comp (kernelUnits F hF E hE).subtype)

def coarseProjection (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (L : AddSubgroup F) (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (β : E →* (Torus F L ≃ₜ Torus F L)) :
    Torus F L → CoarseFiber F hF L E hE β := Quotient.mk _

structure ParabolicData (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) where
  L : AddSubgroup F
  E : Subgroup Fˣ
  inclusion : Multiplicative L →* S
  ratio : S →* E
  integralUnits : E ≤ KPCuspArithmetic.rationalUnits F
  unitIndex : (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex
  injective : Function.Injective inclusion
  surjective : Function.Surjective ratio
  exact : inclusion.range = ratio.ker
  upper : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g
  unipotentFormula : ∀ (x : L) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (inclusion (Multiplicative.ofAdd x) :
      KPCuspArithmetic.PGL2 F) →
    A 1 0 = 0 ∧ A 0 0 = A 1 1 ∧ A 0 1 = (x : F) * A 0 0
  ratioFormula : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
    A 1 0 = 0 → A 0 0 = ((ratio g : Fˣ) : F) * A 1 1

def totalRelation (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) : Setoid (Coordinates F) :=
  Setoid.comap (toArch F)
    (MulAction.orbitRel S (KPArch.Space (KPCuspLogShape.dimension F)))

abbrev TotalQuotient (F : Type*) [Field F] [NumberField F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) := Quotient (totalRelation F S)

def crossAffine (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (v : F) (p : Cross F) : Cross F :=
  (affine F hF E hE u v (p, 0)).1

def radialMeasure (d : ℕ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (Real.exp (-2 * (d : ℝ) * t)))

structure BundleAtlas (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (β : D.E →* (Torus F D.L ≃ₜ Torus F D.L)) where
  projection : CrossQuotient F S → Base F hF D.E D.integralUnits
  continuous_projection : Continuous projection
  projection_formula : ∀ p : Cross F,
    projection (Quotient.mk _ p) = QuotientAddGroup.mk p.2
  lift : Torus F D.L × Shape F → CrossQuotient F S
  continuous_lift : Continuous lift
  lift_formula : ∀ (x : Horizontal F) (b : Shape F),
    lift (QuotientAddGroup.mk x, b) = Quotient.mk _ (x, b)
  orbit_equivalence : ∀ (z z' : Torus F D.L) (b b' : Shape F),
    lift (z, b) = lift (z', b') ↔ ∃ u : D.E,
      β u z = z' ∧ b' = b +
        KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u)
  chartCount : ℕ
  positive_chartCount : 0 < chartCount
  shapeLift : Fin chartCount → Set (Shape F)
  open_shapeLift : ∀ i, IsOpen (shapeLift i)
  nonempty_shapeLift : ∀ i, (shapeLift i).Nonempty
  small_shapeLift : ∀ (i : Fin chartCount) (b b' : Shape F) (u : D.E),
    b ∈ shapeLift i → b' ∈ shapeLift i →
    b' = b + KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u) →
    KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul u) = 0
  baseOpen : Fin chartCount → Set (Base F hF D.E D.integralUnits)
  open_baseOpen : ∀ i, IsOpen (baseOpen i)
  baseOpen_formula : ∀ i, baseOpen i = QuotientAddGroup.mk '' shapeLift i
  cover : (⋃ i, baseOpen i) = Set.univ
  baseChart : ∀ i, shapeLift i ≃ₜ baseOpen i
  baseChart_formula : ∀ (i : Fin chartCount) (b : shapeLift i),
    (baseChart i b).val = QuotientAddGroup.mk b.val
  coarseChart : ∀ i,
    CoarseFiber F hF D.L D.E D.integralUnits β × shapeLift i ≃ₜ
      {c : CrossQuotient F S // projection c ∈ baseOpen i}
  coarseChart_formula : ∀ (i : Fin chartCount) (z : Torus F D.L) (b : shapeLift i),
    (coarseChart i (coarseProjection F hF D.L D.E D.integralUnits β z, b)).val =
      lift (z, b.val)

  transitions : ∀ (i j : Fin chartCount) (b : shapeLift i) (b' : shapeLift j),
    (QuotientAddGroup.mk b.val : Base F hF D.E D.integralUnits) =
      QuotientAddGroup.mk b'.val →
    ∃ g : S,
      b'.val = b.val + KPCuspLogShape.logarithm F hF D.E D.integralUnits
        (Additive.ofMul (D.ratio g)) ∧
      ∀ z : Torus F D.L, lift (z, b.val) = lift (β (D.ratio g) z, b'.val)

structure ChartOutput (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S) where
  positive_dimension : 0 < KPCuspLogShape.dimension F
  lattice : ∃ hdisc : DiscreteTopology (translationLattice F D.L).toIntSubmodule,
    letI := hdisc; IsZLattice ℝ (translationLattice F D.L).toIntSubmodule
  compact_torus : CompactSpace (Torus F D.L)
  compact_base : CompactSpace (Base F hF D.E D.integralUnits)
  finite_isotropy : Finite (kernelUnits F hF D.E D.integralUnits)

  torusAction : D.E →* (Torus F D.L ≃ₜ Torus F D.L)
  torusAction_formula : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
      (x : Horizontal F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    torusAction (D.ratio g) (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (fun i => embedding F ((D.ratio g : Fˣ) : F) i * x i +
        embedding F (A 0 1 / A 1 1) i)
  atlas : BundleAtlas F hF S D torusAction
  compact_cross : CompactSpace (CrossQuotient F S)

  crossAction : S →* (Cross F ≃ₜ Cross F)
  crossAction_formula : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    ∀ p : Cross F,
      crossAction g p = crossAffine F hF D.E D.integralUnits (D.ratio g)
        (A 0 1 / A 1 1) p

  actual_action : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    ∀ p : Coordinates F,
      KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) (toArch F p) =
        toArch F (affine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p)
  unipotent_action : ∀ (x : D.L) (p : Coordinates F),
    KPCuspSiegel.action F
      (D.inclusion (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F) (toArch F p) =
      toArch F ((p.1.1 + embedding F (x : F), p.1.2), p.2)
  metric_invariant : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    ∀ p v : Coordinates F,
      let f := affine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1)
      metric F (f p) (fderiv ℝ f p v) = metric F p v
  smooth_transitions : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    ContDiff ℝ ⊤ (affine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1))
  density_formula : ∀ p : Coordinates F,
    KPArch.volumeDensity (KPCuspLogShape.dimension F) (toArch F p) =
      Real.exp (-2 * (KPCuspLogShape.dimension F : ℝ) * p.2)
  shapeMeasure : Measure (Shape F)
  haar_shapeMeasure : shapeMeasure.IsAddHaarMeasure
  archVolume_formula :
    Measure.map (toArch F)
      ((volume.prod shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))) =
      KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  measure_invariant : ∀ g : S,
    Measure.map (crossAction g) (volume.prod shapeMeasure) = volume.prod shapeMeasure
  fundamentalDomain : Set (Cross F)
  measurable_fundamentalDomain : MeasurableSet fundamentalDomain
  isFundamentalDomain :
    letI := homeomorphAction crossAction
    IsFundamentalDomain S fundamentalDomain (volume.prod shapeMeasure)
  sectionMeasure : Measure (CrossQuotient F S)
  sectionMeasure_formula : sectionMeasure = Measure.map (Quotient.mk (crossRelation F S))
    ((volume.prod shapeMeasure).restrict fundamentalDomain)
  finite_sectionMeasure : IsFiniteMeasure sectionMeasure
  positive_sectionMeasure : sectionMeasure Set.univ ≠ 0

  radialPresentation : CrossQuotient F S × ℝ ≃ₜ TotalQuotient F S
  radialPresentation_formula : ∀ (p : Cross F) (t : ℝ),
    radialPresentation (Quotient.mk _ p, t) = Quotient.mk _ (p, t)

  quotientVolume_formula :
    Measure.map radialPresentation
      (sectionMeasure.prod (radialMeasure (KPCuspLogShape.dimension F))) =
    Measure.map (Quotient.mk (totalRelation F S))
      (((volume.prod shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
        {p : Coordinates F | p.1 ∈ fundamentalDomain})
  highPresentation : ∀ T : ℝ,
    CrossQuotient F S × Set.Ioi T ≃ₜ HighQuotient F S T
  highPresentation_formula : ∀ (T : ℝ) (p : Cross F) (t : Set.Ioi T),
    highPresentation T (Quotient.mk _ p, t) = Quotient.mk _ ⟨(p, t.val), t.property⟩

  highVolume_formula : ∀ T : ℝ,
    Measure.map (highPresentation T)
      (sectionMeasure.prod (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
        (radialMeasure (KPCuspLogShape.dimension F)))) =
    Measure.map (Quotient.mk (highRelation F S T))
      (Measure.comap (Subtype.val : {p : Coordinates F // T < p.2} → Coordinates F)
        (((volume.prod shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
          {p : Coordinates F | p.1 ∈ fundamentalDomain}))

theorem volumeDensity_toArch (F : Type*) [Field F] [NumberField F]
    (p : Coordinates F) :
    KPArch.volumeDensity (KPCuspLogShape.dimension F) (toArch F p) =
      Real.exp (-2 * (KPCuspLogShape.dimension F : ℝ) * p.2) := by
  have hs : ∑ i, (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i = 0 :=
    p.1.2.property
  have he (u : ℝ) : (Real.exp u)⁻¹ ^ 2 = Real.exp (-2 * u) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  simp only [KPArch.volumeDensity, KPArch.height, toArch, he]
  rw [← Real.exp_sum]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem affine_radial (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (v : F) (p : Coordinates F) :
    (affine F hF E hE u v p).2 = p.2 := rfl

theorem toArch_contDiff (F : Type*) [Field F] [NumberField F] :
    ContDiff ℝ ⊤ (toArch F) := by
  have hb : ContDiff ℝ ⊤ (fun p : Coordinates F =>
      (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ)) :=
    (Shape F).subtypeL.contDiff.comp (contDiff_snd.comp contDiff_fst)
  unfold toArch
  apply contDiff_pi.mpr
  intro i
  exact (by fun_prop : ContDiff ℝ ⊤ (fun p : Coordinates F => p.1.1 i)).prodMk
    (contDiff_snd.add ((contDiff_apply ℝ (fun _ => ℝ) i).comp hb))

theorem affine_contDiff (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (v : F) : ContDiff ℝ ⊤ (affine F hF E hE u v) := by
  unfold affine
  fun_prop

 theorem upper_action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc : g 1 0 = 0) (u : ℂ) (hu : u ≠ 0) (ha : g 0 0 = u * g 1 1)
    (z : KPArch.H3) :
    KPArch.action g z = (u * z.1 + g 0 1 / g 1 1, z.2 + Real.log ‖u‖) := by
  have hd : g 1 1 ≠ 0 := by
    intro h
    apply g.det_ne_zero
    simp [Matrix.det_fin_two, hc, h]
  have hdR : ‖g 1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have huR : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  apply Prod.ext
  · simp only [KPArch.action, KPArch.actionDenominator, hc, zero_mul, zero_add,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), star_zero, mul_zero, add_zero]
    have hn : (‖g 1 1‖ ^ 2 : ℝ) = (g 1 1 * star (g 1 1) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (g 1 1)).symm
    rw [hn, ha]
    have hds : star (g 1 1) ≠ 0 := star_ne_zero.mpr hd
    field_simp
  · simp only [KPArch.action, KPArch.actionDenominator, hc, zero_mul, zero_add,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
      Matrix.det_fin_two, sub_zero, ha, norm_mul]
    have he : ‖u‖ * ‖g 1 1‖ * ‖g 1 1‖ * KPArch.height z / ‖g 1 1‖ ^ 2 =
        ‖u‖ * KPArch.height z := by field_simp
    rw [he, KPArch.height, Real.log_mul huR (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring

theorem actual_affine_action (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F))
    (hc : A 1 0 = 0) (p : Coordinates F) :
    KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F) (toArch F p) =
      toArch F (affine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p) := by
  rw [← hA, KPCuspSiegel.action_mk]
  funext i
  let σ := (KPCusp.complexPlace F i).embedding
  have hi : (Matrix.GeneralLinearGroup.map σ A) 1 0 = 0 := by
    change σ (A 1 0) = 0
    simp [hc]
  have hu : σ ((D.ratio g : Fˣ) : F) ≠ 0 :=
    (map_ne_zero σ).mpr (Units.ne_zero _)
  have ha : (Matrix.GeneralLinearGroup.map σ A) 0 0 =
      σ ((D.ratio g : Fˣ) : F) * (Matrix.GeneralLinearGroup.map σ A) 1 1 := by
    change σ (A 0 0) = _
    rw [D.ratioFormula g A hA hc, map_mul]
    rfl
  change KPArch.action (Matrix.GeneralLinearGroup.map σ A) (toArch F p i) = _
  rw [upper_action _ hi _ hu ha]
  apply Prod.ext
  · change σ ((D.ratio g : Fˣ) : F) * p.1.1 i + σ (A 0 1) / σ (A 1 1) =
      σ ((D.ratio g : Fˣ) : F) * p.1.1 i + σ (A 0 1 / A 1 1)
    rw [map_div₀]
  · change p.2 + (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i + Real.log ‖σ _‖ =
      p.2 + ((p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
        Real.log ((KPCusp.complexPlace F i) ((D.ratio g : Fˣ) : F)))
    rw [NumberField.InfinitePlace.norm_embedding_eq]
    ring

theorem actual_unipotent_action (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (x : D.L) (p : Coordinates F) :
    KPCuspSiegel.action F
      (D.inclusion (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F) (toArch F p) =
      toArch F ((p.1.1 + embedding F (x : F), p.1.2), p.2) := by
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective
    (D.inclusion (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F)
  obtain ⟨hc, ha, hb⟩ := D.unipotentFormula x A hA
  have hd : A 1 1 ≠ 0 := by
    intro h
    apply A.det_ne_zero
    simp [Matrix.det_fin_two, hc, h]
  have hr : D.ratio (D.inclusion (Multiplicative.ofAdd x)) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← D.exact]
    exact ⟨_, rfl⟩
  rw [actual_affine_action F hF S D _ A hA hc p, hr]
  have hv : A 0 1 / A 1 1 = (x : F) := by rw [hb, ha, mul_div_cancel_right₀ _ hd]
  rw [hv]
  congr 1
  ext i <;> simp [affine, embedding]

 def affineLinear (F : Type*) [Field F] [NumberField F] (u : F) :
    Coordinates F →L[ℝ] Coordinates F :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ((fun i => embedding F u i * p.1.1 i, p.1.2), p.2)
    map_add' := by intros; ext i <;> simp [mul_add]
    map_smul' := by
      intro a p
      ext i <;> simp [Algebra.smul_def] <;> ring
  }

private theorem affine_fderiv (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (v : F) (p : Coordinates F) :
    fderiv ℝ (affine F hF E hE u v) p = affineLinear F ((u : Fˣ) : F) := by
  have hf : affine F hF E hE u v = fun q =>
      affineLinear F ((u : Fˣ) : F) q + affine F hF E hE u v 0 := by
    funext q
    ext i <;> simp [affine, affineLinear]
  rw [hf]
  exact ((affineLinear F ((u : Fˣ) : F)).hasFDerivAt.add_const _).fderiv

theorem affine_metric_invariant (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (v : F) (p w : Coordinates F) :
    metric F (affine F hF E hE u v p) (fderiv ℝ (affine F hF E hE u v) p w) =
      metric F p w := by
  rw [affine_fderiv]
  unfold metric KPArch.metric
  apply Finset.sum_congr rfl
  intro i _
  have hu : (KPCusp.complexPlace F i) ((u : Fˣ) : F) > 0 := by
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr (Units.ne_zero _))
  change (Real.exp (p.2 + ((p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
        Real.log ((KPCusp.complexPlace F i) ((u : Fˣ) : F)))))⁻¹ ^ 2 *
      ‖embedding F ((u : Fˣ) : F) i * w.1.1 i‖ ^ 2 + (w.2 + (w.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)^2 =
    (Real.exp (p.2 + (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i))⁻¹ ^ 2 * ‖w.1.1 i‖ ^ 2 +
      (w.2 + (w.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)^2
  rw [norm_mul]
  have hn : ‖embedding F ((u : Fˣ) : F) i‖ = (KPCusp.complexPlace F i) ((u : Fˣ) : F) :=
    NumberField.InfinitePlace.norm_embedding_eq _ _
  rw [hn, ← add_assoc, Real.exp_add _ (Real.log _), Real.exp_log hu]
  field_simp
  <;> ring

 theorem shape_sum_zero (F : Type*) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F) z ∈ Shape F := by
  have hn : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  change ∑ i, ((z i).2 - KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z) = 0
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, KPCuspLogShape.meanHeight]
  field_simp
  ring

def toArchHomeomorph (F : Type*) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F) :
    Coordinates F ≃ₜ KPArch.Space (KPCuspLogShape.dimension F) where
  toFun := toArch F
  invFun z := ((fun i => (z i).1,
    ⟨KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F) z,
      shape_sum_zero F hd z⟩), KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z)
  left_inv p := by
    have ht := toArch_meanHeight F hd p
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        funext i
        change (toArch F p i).2 - _ = _
        rw [ht]
        simp [toArch]
    · exact ht
  right_inv z := by
    funext i
    apply Prod.ext
    · rfl
    · change _ + ((z i).2 - _) = (z i).2
      ring
  continuous_toFun := (toArch_contDiff F).continuous
  continuous_invFun := by
    have ht : Continuous (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)) := by
      unfold KPCuspLogShape.meanHeight
      fun_prop
    have hb : Continuous (KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F)) := by
      unfold KPCuspLogShape.shapeCoordinates
      fun_prop
    exact (by fun_prop : Continuous (fun z : KPArch.Space (KPCuspLogShape.dimension F) =>
      fun i => (z i).1)).prodMk (hb.subtype_mk (shape_sum_zero F hd)) |>.prodMk ht

def projectiveHomeomorph (F : Type*) [Field F] [NumberField F]
    (g : KPCuspArithmetic.PGL2 F) :
    KPArch.Space (KPCuspLogShape.dimension F) ≃ₜ KPArch.Space (KPCuspLogShape.dimension F) where
  toFun := KPCuspSiegel.action F g
  invFun := KPCuspSiegel.action F g⁻¹
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  continuous_toFun := by
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    have he : KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) = KPCuspSiegel.glAction F A := by
      funext z; exact KPCuspSiegel.action_mk F A z
    rw [he]
    exact (KPArch.productAction_contDiff _ _).continuous
  continuous_invFun := by
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective g⁻¹
    have he : KPCuspSiegel.action F g⁻¹ = KPCuspSiegel.glAction F A := by
      funext z; rw [← hA]; exact KPCuspSiegel.action_mk F A z
    rw [he]
    exact (KPArch.productAction_contDiff _ _).continuous

def highCoordinatesHomeomorph (F : Type*) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    {p : Coordinates F // T < p.2} ≃ₜ KPCuspSiegel.highCusp F σ T :=
  ((toArchHomeomorph F hd).subtype (fun p => by
    change T < p.2 ↔ T < KPCuspLogShape.meanHeight _ (toArch F p)
    rw [toArch_meanHeight F hd])).trans
    ((projectiveHomeomorph F σ).image {z | T < KPCuspLogShape.meanHeight _ z})

 theorem conjugated_orbit_iff (F : Type*) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (z w : KPArch.Space (KPCuspLogShape.dimension F)) :
    MulAction.orbitRel (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) _ z w ↔
    MulAction.orbitRel (KPCuspSiegel.parabolic F Γ q) _ (σ • z) (σ • w) := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨k, hk, hkg⟩ := Subgroup.mem_map.mp g.property
    refine ⟨⟨k, hk⟩, ?_⟩
    have hkg' : σ⁻¹ * k * σ = (g : KPCuspArithmetic.PGL2 F) := by
      simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv] using hkg
    change k • (σ • w) = σ • z
    rw [← hg]
    change k • (σ • w) = σ • ((g : KPCuspArithmetic.PGL2 F) • w)
    rw [← hkg']
    simp only [mul_smul, smul_inv_smul]
  · rintro ⟨k, hk⟩
    let g : KPCuspArithmetic.conjugatedStabilizer F Γ q σ :=
      ⟨σ⁻¹ * (k : KPCuspArithmetic.PGL2 F) * σ,
        Subgroup.mem_map.mpr ⟨k.val, k.property, by
          simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]⟩⟩
    refine ⟨g, ?_⟩
    change (σ⁻¹ * (k : KPCuspArithmetic.PGL2 F) * σ) • w = z
    change (k : KPCuspArithmetic.PGL2 F) • (σ • w) = σ • z at hk
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun v => σ⁻¹ • v) hk

def highCuspQuotientHomeomorph (F : Type*) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    HighQuotient F (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T ≃ₜ
      KPCuspSiegel.CuspQuotient F Γ q (KPCuspSiegel.highCusp F σ T) :=
  Homeomorph.Quotient.congr (highCoordinatesHomeomorph F hd σ T) (fun p r =>
    conjugated_orbit_iff F Γ q σ (toArch F p.val) (toArch F r.val))

theorem highCuspQuotientHomeomorph_formula (F : Type*) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (p : {p : Coordinates F // T < p.2}) :
    ∃ z : KPCuspSiegel.highCusp F σ T,
      z.val = KPCuspSiegel.action F σ (toArch F p.val) ∧
      highCuspQuotientHomeomorph F hd Γ q σ T (Quotient.mk _ p) = Quotient.mk _ z := by
  exact ⟨highCoordinatesHomeomorph F hd σ T p, rfl, rfl⟩

theorem positive_dimension (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) :
    0 < KPCuspLogShape.dimension F := by
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hp : 0 < Module.finrank ℚ F := Module.finrank_pos
  change 0 < NumberField.InfinitePlace.nrComplexPlaces F
  omega

theorem highCuspQuotient_presentation (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    ∃ e : HighQuotient F (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T ≃ₜ
      KPCuspSiegel.CuspQuotient F Γ q (KPCuspSiegel.highCusp F σ T),
      ∀ p : {p : Coordinates F // T < p.2},
        ∃ z : KPCuspSiegel.highCusp F σ T,
          z.val = KPCuspSiegel.action F σ (toArch F p.val) ∧
          e (Quotient.mk _ p) = Quotient.mk _ z := by
  exact ⟨highCuspQuotientHomeomorph F (positive_dimension F hF) Γ q σ T,
    highCuspQuotientHomeomorph_formula F (positive_dimension F hF) Γ q σ T⟩

end KPCuspCharts

theorem kp_cusp_equivariant_nilmanifold_charts
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (hσ : σ • KPCuspArithmetic.infinity F = q) :
    let S := KPCuspArithmetic.conjugatedStabilizer F Γ q σ
    ∃ (D : KPCuspCharts.ParabolicData F S) (O : KPCuspCharts.ChartOutput F hF S D),
      ∀ T : ℝ,
      ∃ e : KPCuspCharts.HighQuotient F S T ≃ₜ
        KPCuspSiegel.CuspQuotient F Γ q (KPCuspSiegel.highCusp F σ T),
      ∀ p : {p : KPCuspCharts.Coordinates F // T < p.2},
        ∃ z : KPCuspSiegel.highCusp F σ T,
          z.val = KPCuspSiegel.action F σ (KPCuspCharts.toArch F p.val) ∧
          e (Quotient.mk _ p) = Quotient.mk _ z := by
  obtain ⟨D₀, hdisc, hlattice⟩ := KPCuspChart.arithmetic_extension_lattice
    F hF M hM Γ hΓ hcomm q σ hσ
  obtain ⟨G⟩ := KPCuspChart.finite_affine_bundle_atlas F hF _ D₀ hdisc hlattice
  obtain ⟨V⟩ := KPCuspChart.normalized_finite_section F hF _ D₀ hdisc hlattice G
  obtain ⟨R⟩ := KPCuspChart.radial_quotient_disintegration F hF _ D₀ G V
  let D : KPCuspCharts.ParabolicData F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) := {
    L := D₀.L
    E := D₀.E
    inclusion := D₀.inclusion
    ratio := D₀.ratio
    integralUnits := D₀.integralUnits
    unitIndex := D₀.unitIndex
    injective := D₀.injective
    surjective := D₀.surjective
    exact := D₀.exact
    upper := D₀.upper
    unipotentFormula := D₀.unipotentFormula
    ratioFormula := D₀.ratioFormula
  }
  let atlas : KPCuspCharts.BundleAtlas F hF _ D G.torusAction := {
    projection := G.atlas.projection
    continuous_projection := G.atlas.continuous_projection
    projection_formula := G.atlas.projection_formula
    lift := G.atlas.lift
    continuous_lift := G.atlas.continuous_lift
    lift_formula := G.atlas.lift_formula
    orbit_equivalence := G.atlas.orbit_equivalence
    chartCount := G.atlas.chartCount
    positive_chartCount := G.atlas.positive_chartCount
    shapeLift := G.atlas.shapeLift
    open_shapeLift := G.atlas.open_shapeLift
    nonempty_shapeLift := G.atlas.nonempty_shapeLift
    small_shapeLift := G.atlas.small_shapeLift
    baseOpen := G.atlas.baseOpen
    open_baseOpen := G.atlas.open_baseOpen
    baseOpen_formula := G.atlas.baseOpen_formula
    cover := G.atlas.cover
    baseChart := G.atlas.baseChart
    baseChart_formula := G.atlas.baseChart_formula
    coarseChart := G.atlas.coarseChart
    coarseChart_formula := G.atlas.coarseChart_formula
    transitions := G.atlas.transitions
  }
  let O : KPCuspCharts.ChartOutput F hF _ D := {
    positive_dimension := KPCuspCharts.positive_dimension F hF
    lattice := ⟨hdisc, hlattice⟩
    compact_torus := G.compact_torus
    compact_base := G.compact_base
    finite_isotropy := G.finite_isotropy
    torusAction := G.torusAction
    torusAction_formula := G.torusAction_formula
    compact_cross := G.compact_cross
    crossAction := G.crossAction
    crossAction_formula := G.crossAction_formula
    atlas := atlas
    actual_action := KPCuspCharts.actual_affine_action F hF _ D
    unipotent_action := KPCuspCharts.actual_unipotent_action F hF _ D
    metric_invariant := by
      intro g A _ _ p v
      exact KPCuspCharts.affine_metric_invariant F hF D.E D.integralUnits
        (D.ratio g) (A 0 1 / A 1 1) p v
    smooth_transitions := by
      intro g A _ _
      exact KPCuspCharts.affine_contDiff F hF D.E D.integralUnits
        (D.ratio g) (A 0 1 / A 1 1)
    density_formula := KPCuspCharts.volumeDensity_toArch F
    shapeMeasure := V.shapeMeasure
    haar_shapeMeasure := V.haar_shapeMeasure
    archVolume_formula := V.archVolume_formula
    measure_invariant := V.measure_invariant
    fundamentalDomain := V.fundamentalDomain
    measurable_fundamentalDomain := V.measurable_fundamentalDomain
    isFundamentalDomain := V.isFundamentalDomain
    sectionMeasure := V.sectionMeasure
    sectionMeasure_formula := V.sectionMeasure_formula
    finite_sectionMeasure := V.finite_sectionMeasure
    positive_sectionMeasure := V.positive_sectionMeasure
    radialPresentation := R.radialPresentation
    radialPresentation_formula := R.radialPresentation_formula
    quotientVolume_formula := R.quotientVolume_formula
    highPresentation := R.highPresentation
    highPresentation_formula := R.highPresentation_formula
    highVolume_formula := R.highVolume_formula
  }
  refine ⟨D, O, ?_⟩
  intro T
  exact KPCuspCharts.highCuspQuotient_presentation F hF Γ q σ T

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.SiegelReduction.CrossSectionRepresentatives
section







noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPCuspSiegel

private theorem compact_orbit_lifts {H X : Type*} [Group H] [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [MulAction H X] [ContinuousConstSMul H X]
    [CompactSpace (Quotient (MulAction.orbitRel H X))] :
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : H, g • x ∈ K := by
  have hq : IsOpenMap (Quotient.mk (MulAction.orbitRel H X)) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  choose V hVopen hxV hVcomp using fun x : X => exists_isOpen_mem_isCompact_closure x
  have hcover : (Set.univ : Set (Quotient (MulAction.orbitRel H X))) ⊆
      ⋃ x, Quotient.mk (MulAction.orbitRel H X) '' V x := by
    intro y _
    obtain ⟨x, rfl⟩ := MulAction.isOpenQuotientMap_quotientMk.surjective y
    exact Set.mem_iUnion.2 ⟨x, x, hxV x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun x => hq _ (hVopen x)) hcover
  refine ⟨⋃ x ∈ t, closure (V x), t.isCompact_biUnion fun x _ => hVcomp x, ?_⟩
  intro x
  have hx : Quotient.mk (MulAction.orbitRel H X) x ∈
      ⋃ y ∈ t, Quotient.mk (MulAction.orbitRel H X) '' V y := ht (Set.mem_univ _)
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hx
  obtain ⟨hyt, v, hvV, hvq⟩ := Set.mem_iUnion.1 hy
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact hvq))
  exact ⟨g, hg ▸ Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyt, subset_closure hvV⟩⟩⟩

variable (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S)
    (O : KPCuspCharts.ChartOutput F hF S D)

private theorem chart_action_radial (g : S) (p : KPCuspCharts.Cross F) (t : ℝ) :
    action F (g : KPCuspArithmetic.PGL2 F) (KPCuspCharts.toArch F (p, t)) =
      KPCuspCharts.toArch F (O.crossAction g p, t) := by
  obtain ⟨A, hA, hc⟩ := D.upper g g.property
  rw [O.actual_action g A hA hc, O.crossAction_formula g A hA hc p]
  rfl

private theorem chart_cross_orbit_relation :
    letI := KPCuspCharts.homeomorphAction O.crossAction
    KPCuspCharts.crossRelation F S = MulAction.orbitRel S (KPCuspCharts.Cross F) := by
  letI := KPCuspCharts.homeomorphAction O.crossAction
  have hinj : Function.Injective (fun p : KPCuspCharts.Cross F =>
      KPCuspCharts.toArch F (p, 0)) := by
    intro p q h
    have he := (KPCuspCharts.toArchHomeomorph F O.positive_dimension).injective h
    exact congrArg Prod.fst he
  apply Setoid.ext
  intro p q
  change (∃ g : S, g • KPCuspCharts.toArch F (q, 0) = KPCuspCharts.toArch F (p, 0)) ↔
    (∃ g : S, O.crossAction g q = p)
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hinj ((chart_action_radial F hF S D O g q 0).symm.trans hg)⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (chart_action_radial F hF S D O g q 0).trans
      (congrArg (fun p => KPCuspCharts.toArch F (p, 0)) hg)⟩

include hF D O in

theorem exists_compact_cross_section_representatives :
    ∃ (P : Set (Fin (KPCuspLogShape.dimension F) → ℂ))
      (B : Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F))),
      IsCompact P ∧ P.Nonempty ∧ IsCompact B ∧ B.Nonempty ∧
      ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
        ∃ (g : S), ∃ x ∈ P, ∃ b ∈ B,
          action F (g : KPCuspArithmetic.PGL2 F) z =
            fun i => (x i, KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
              (b : Fin (KPCuspLogShape.dimension F) → ℝ) i) := by
  letI := KPCuspCharts.homeomorphAction O.crossAction
  letI : ContinuousConstSMul S (KPCuspCharts.Cross F) :=
    ⟨fun g => (O.crossAction g).continuous⟩
  letI : CompactSpace (Quotient (MulAction.orbitRel S (KPCuspCharts.Cross F))) := by
    rw [← chart_cross_orbit_relation F hF S D O]
    exact O.compact_cross
  obtain ⟨K, hK, hcover⟩ := compact_orbit_lifts (H := S) (X := KPCuspCharts.Cross F)
  have hKne : K.Nonempty := by
    obtain ⟨g, hg⟩ := hcover 0
    exact ⟨g • 0, hg⟩
  refine ⟨Prod.fst '' K, Prod.snd '' K, hK.image continuous_fst,
    hKne.image _, hK.image continuous_snd, hKne.image _, ?_⟩
  intro z
  let p := (KPCuspCharts.toArchHomeomorph F O.positive_dimension).symm z
  obtain ⟨g, hg⟩ := hcover p.1
  refine ⟨g, (O.crossAction g p.1).1, ⟨O.crossAction g p.1, hg, rfl⟩,
    (O.crossAction g p.1).2, ⟨O.crossAction g p.1, hg, rfl⟩, ?_⟩
  have hp : KPCuspCharts.toArch F p = z :=
    (KPCuspCharts.toArchHomeomorph F O.positive_dimension).apply_symm_apply z
  have ht : p.2 = KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z := by
    rw [← hp, KPCuspCharts.toArch_meanHeight F O.positive_dimension]
  rw [← hp, chart_action_radial F hF S D O g p.1 p.2]
  change KPCuspCharts.toArch F (O.crossAction g p.1, p.2) = _
  rw [← hp] at ht
  rw [← ht]
  rfl

include hF in

theorem exists_arithmetic_cross_section_representatives
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) :
    ∃ (P : Set (Fin (KPCuspLogShape.dimension F) → ℂ))
      (B : Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F))),
      IsCompact P ∧ P.Nonempty ∧ IsCompact B ∧ B.Nonempty ∧
      ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
        ∃ (g : KPCuspArithmetic.conjugatedStabilizer F Γ q σ),
          ∃ x ∈ P, ∃ b ∈ B,
          action F (g : KPCuspArithmetic.PGL2 F) z =
            fun i => (x i, KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
              (b : Fin (KPCuspLogShape.dimension F) → ℝ) i) := by
  obtain ⟨D, O, _⟩ := kp_cusp_equivariant_nilmanifold_charts F hF M hM Γ hΓ hcomm q σ hσ
  exact exists_compact_cross_section_representatives F hF _ D O

include hF in

theorem exists_arithmetic_high_box_representatives
    (M : Submodule (KPCuspArithmetic.Order F) (KPCuspArithmetic.Vec F))
    (hM : KPCuspArithmetic.IsRankTwoLattice F M)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (hΓ : ∀ g ∈ Γ, KPCuspArithmetic.PreservesUpToHomothety F M g)
    (hcomm : Γ.Commensurable (KPCuspArithmetic.projectiveAutomorphisms F M))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) :
    ∃ (P : Set (Fin (KPCuspLogShape.dimension F) → ℂ))
      (B : Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F))),
      IsCompact P ∧ P.Nonempty ∧ IsCompact B ∧ B.Nonempty ∧
      (∀ z : KPArch.Space (KPCuspLogShape.dimension F),
        ∃ (g : KPCuspArithmetic.conjugatedStabilizer F Γ q σ),
          ∃ x ∈ P, ∃ b ∈ B,
          action F (g : KPCuspArithmetic.PGL2 F) z =
            fun i => (x i, KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
              (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) ∧
      ∀ T : ℝ, projection F Γ '' highCusp F σ T =
        projection F Γ '' (action F σ '' box F P B (Set.Ioi T)) := by
  obtain ⟨P, B, hP, hPne, hB, hBne, hrep⟩ :=
    exists_arithmetic_cross_section_representatives F hF M hM Γ hΓ hcomm q σ hσ
  refine ⟨P, B, hP, hPne, hB, hBne, hrep, ?_⟩
  intro T
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨g, x, hx, b, hb, he⟩ := hrep z
    obtain ⟨k, hk, hkg⟩ := Subgroup.mem_map.mp g.property
    have hkg' : σ⁻¹ * k * σ = (g : KPCuspArithmetic.PGL2 F) := by
      simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulAut.conj_apply, inv_inv] using hkg
    let w : KPArch.Space (KPCuspLogShape.dimension F) :=
      fun i => (x i, KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
        (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)
    have hw : w ∈ box F P B (Set.Ioi T) :=
      ⟨x, hx, b, hb, KPCuspLogShape.meanHeight _ z, hz, rfl⟩
    refine ⟨action F σ w, ⟨w, hw, rfl⟩, ?_⟩
    have hact : action F σ w = action F k (action F σ z) := by
      change action F σ (fun i => (x i,
        KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z +
        (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) = _
      rw [← he]
      change σ • ((g : KPCuspArithmetic.PGL2 F) • z) = k • (σ • z)
      rw [← hkg']
      simp only [mul_smul, smul_inv_smul]
    rw [hact]
    exact projection_action F Γ ⟨k, hk.1⟩ _
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨action F σ w, ⟨w, ?_, rfl⟩, rfl⟩
    obtain ⟨x, hx, b, hb, t, ht, rfl⟩ := hw
    change T < KPCuspLogShape.meanHeight _ _
    rw [meanHeight_box_coordinate F (KPCuspLogShape.dimension_pos F hF)]
    exact ht

end DedekindZetaZeroFree.KPCuspSiegel

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.FiniteAdelicLevelProjection
section








noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPCuspMonodromy
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Cover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ

def archProjection : Cover F ζ hζ →*
    (∀ w : NumberField.InfinitePlace F, Matrix.ProjGenLinGroup (Fin 2) w.Completion) :=
  QuotientGroup.lift (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ)
    ((MonoidHom.pi (fun w => Matrix.ProjGenLinGroup.mk.comp
      (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)))).comp
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ)) (by
      intro c hc
      obtain ⟨z, rfl⟩ := hc
      change (fun w => Matrix.ProjGenLinGroup.mk
        (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
          (KPAdelicCoverRestrictedProduct.projection F ζ hζ
            (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ z)))) = 1
      rw [KPAdelicCoverRestrictedProduct.projection_scalarHom]
      funext w
      simp [KPAdelicCoverRestrictedProduct.matrixEval,
        Matrix.GeneralLinearGroup.map_scalar])

def finiteProjection : Cover F ζ hζ →* KPFiniteComponents.FinitePGL2 F :=
  QuotientGroup.lift (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ)
    ((Matrix.ProjGenLinGroup.mk.comp
      (Matrix.GeneralLinearGroup.map (RingHom.snd _ _))).comp
        (KPAdelicCoverRestrictedProduct.projection F ζ hζ)) (by
      intro c hc
      obtain ⟨z, rfl⟩ := hc
      change Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
          (KPAdelicCoverRestrictedProduct.projection F ζ hζ
            (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ z))) = 1
      rw [KPAdelicCoverRestrictedProduct.projection_scalarHom]
      erw [Matrix.GeneralLinearGroup.map_scalar]
      exact Matrix.ProjGenLinGroup.mk_scalar _)

abbrev FiniteCover := (archProjection F ζ hζ).ker

def finiteBase : FiniteCover F ζ hζ →* KPFiniteComponents.FinitePGL2 F :=
  (finiteProjection F ζ hζ).comp (FiniteCover F ζ hζ).subtype

 def pairGL {R S : Type*} [CommRing R] [CommRing S]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (B : Matrix.GeneralLinearGroup (Fin 2) S) :
    Matrix.GeneralLinearGroup (Fin 2) (R × S) where
  val i j := (A i j, B i j)
  inv i j := (A⁻¹ i j, B⁻¹ i j)
  val_inv := by
    apply Matrix.ext
    intro i j
    erw [Matrix.mul_apply]
    simp only [Fin.sum_univ_two]
    apply Prod.ext
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) A.val_inv
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) B.val_inv
  inv_val := by
    apply Matrix.ext
    intro i j
    erw [Matrix.mul_apply]
    simp only [Fin.sum_univ_two]
    apply Prod.ext
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) A.inv_val
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) B.inv_val

 def finiteMatrix (A : Matrix.GeneralLinearGroup (Fin 2) (KPFiniteComponents.FiniteAdeles F)) :
    KPAdelicCoverRestrictedProduct.AdelicGL2 F :=
  pairGL (1 : Matrix.GeneralLinearGroup (Fin 2) (NumberField.InfiniteAdeleRing F)) A

private theorem finiteMatrix_continuous : Continuous (finiteMatrix F) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply continuous_matrix
    intro i j
    exact continuous_const.prodMk (by fun_prop)
  · apply continuous_matrix
    intro i j
    exact continuous_const.prodMk (by fun_prop)

theorem projected_finite_level_compact_open
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    IsCompact ((U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ)) :
      Set (KPFiniteComponents.FinitePGL2 F)) ∧
    IsOpen ((U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ)) :
      Set (KPFiniteComponents.FinitePGL2 F)) := by
  have hc : Continuous (finiteProjection F ζ hζ) := by
    apply (QuotientGroup.isQuotientMap_mk
      (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ)).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp
      ((continuous_snd.generalLinearGroup_map).comp
        (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.2.continuous)
  refine ⟨U.isCompact.image (hc.comp continuous_subtype_val), ?_⟩
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp U.toOpenSubgroup.isOpen
  have h1V : (1 : Cover F ζ hζ) ∈ V := by
    have hh : (1 : FiniteCover F ζ hζ) ∈ (U.toOpenSubgroup : Set _) := U.toOpenSubgroup.one_mem
    rw [← hVU] at hh
    exact hh
  let W : Set (KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ) :=
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ ⁻¹' V
  have hW : IsOpen W := hV.preimage QuotientGroup.continuous_mk
  have h1W : (1 : KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ) ∈ W := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ 1 ∈ V
    simpa using h1V
  obtain ⟨e, he, heq⟩ :=
    (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.2 1
  have he1 : e 1 = 1 := by rw [← heq]; exact map_one _
  have hm1 : finiteMatrix F 1 = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hN : {A : Matrix.GeneralLinearGroup (Fin 2) (KPFiniteComponents.FiniteAdeles F) |
      finiteMatrix F A ∈ e.target ∧ e.symm (finiteMatrix F A) ∈ W} ∈ nhds 1 := by
    have ht := e.open_target.mem_nhds (e.map_source he)
    have hw := (e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
      (hW.mem_nhds (by simpa [e.left_inv he] using h1W))
    have hh : e.target ∩ (e.symm ⁻¹' W) ∈ nhds (finiteMatrix F 1) := by
      simpa only [hm1, he1] using Filter.inter_mem ht hw
    exact (finiteMatrix_continuous F).continuousAt.preimage_mem_nhds hh
  let H := U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ)
  haveI : IsTopologicalGroup
      (Matrix.GeneralLinearGroup (Fin 2) (KPFiniteComponents.FiniteAdeles F)) := by
    unfold Matrix.GeneralLinearGroup
    infer_instance
  haveI : IsTopologicalGroup (KPFiniteComponents.FinitePGL2 F) :=
    KPFiniteAdelicLatticeStabilizers.projective_topological_group F
  apply H.isOpen_of_mem_nhds (g := 1)
  have hn := (QuotientGroup.isOpenMap_coe (N := Subgroup.center
    (Matrix.GeneralLinearGroup (Fin 2) (KPFiniteComponents.FiniteAdeles F)))).image_mem_nhds hN
  change Matrix.ProjGenLinGroup.mk '' _ ∈ nhds (Matrix.ProjGenLinGroup.mk 1) at hn
  rw [map_one] at hn
  apply Filter.mem_of_superset hn
  rintro _ ⟨A, hA, rfl⟩
  let c := e.symm (finiteMatrix F A)
  have hp : KPAdelicCoverRestrictedProduct.projection F ζ hζ c = finiteMatrix F A := by
    rw [heq]
    exact e.right_inv hA.1
  let t := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ c
  have ht : t ∈ FiniteCover F ζ hζ := by
    change archProjection F ζ hζ t = 1
    change (fun w => Matrix.ProjGenLinGroup.mk
      (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
        (KPAdelicCoverRestrictedProduct.projection F ζ hζ c))) = 1
    rw [hp]
    funext w
    have ha : KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w) (finiteMatrix F A) = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    simp [ha]
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · change (⟨t, ht⟩ : FiniteCover F ζ hζ) ∈ (U.toOpenSubgroup : Set _)
    rw [← hVU]
    exact hA.2
  · change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
        (KPAdelicCoverRestrictedProduct.projection F ζ hζ c)) = _
    rw [hp]
    rfl

end DedekindZetaZeroFree.KPCuspMonodromy

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.AffineTorusBundles.RadialProductPresentation
section






section
noncomputable section
open scoped Classical Matrix
namespace DedekindZetaZeroFree.KPCuspCharts

def coordinatesAction (F : Type*) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) : S →* (Coordinates F ≃ₜ Coordinates F) where
  toFun g := ((toArchHomeomorph F hd).trans (projectiveHomeomorph F g.val)).trans
    (toArchHomeomorph F hd).symm
  map_one' := by
    apply Homeomorph.ext
    intro p
    change (toArchHomeomorph F hd).symm
      ((↑(1 : S) : KPCuspArithmetic.PGL2 F) • (toArchHomeomorph F hd p)) = p
    rw [Subgroup.coe_one]
    simp
  map_mul' g k := by
    apply Homeomorph.ext
    intro p
    change (toArchHomeomorph F hd).symm ((g.val * k.val) • (toArchHomeomorph F hd p)) =
      (toArchHomeomorph F hd).symm (g.val • ((toArchHomeomorph F hd)
        ((toArchHomeomorph F hd).symm (k.val • ((toArchHomeomorph F hd) p)))))
    simp only [Homeomorph.apply_symm_apply, mul_smul]

theorem coordinatesAction_formula (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F))
    (hc : A 1 0 = 0) (p : Coordinates F) :
    coordinatesAction F (positive_dimension F hF) S g p =
      affine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p := by
  apply (toArchHomeomorph F (positive_dimension F hF)).injective
  change (toArchHomeomorph F (positive_dimension F hF))
    ((toArchHomeomorph F (positive_dimension F hF)).symm
      (KPCuspSiegel.action F g.val (toArch F p))) = _
  rw [Homeomorph.apply_symm_apply]
  exact actual_affine_action F hF S D g A hA hc p

theorem coordinatesAction_radial (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (g : S) (p : Coordinates F) :
    (coordinatesAction F (positive_dimension F hF) S g p).2 = p.2 := by
  obtain ⟨A, hA, hc⟩ := D.upper g.val g.property
  rw [coordinatesAction_formula F hF S D g A hA hc]
  rfl

def actualCrossHomeomorph (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (g : S) : Cross F ≃ₜ Cross F where
  toFun p := (coordinatesAction F (positive_dimension F hF) S g (p, 0)).1
  invFun p := (coordinatesAction F (positive_dimension F hF) S g⁻¹ (p, 0)).1
  left_inv p := by
    have he : ((coordinatesAction F (positive_dimension F hF) S g (p, 0)).1, 0) =
      coordinatesAction F (positive_dimension F hF) S g (p, 0) := by
      refine Prod.ext (by rfl) ?_
      exact (coordinatesAction_radial F hF S D g (p, 0)).symm
    change (coordinatesAction F (positive_dimension F hF) S g⁻¹
      ((coordinatesAction F (positive_dimension F hF) S g (p, 0)).1, 0)).1 = p
    rw [he]
    have h := congrArg (fun f : Coordinates F ≃ₜ Coordinates F => f (p, 0))
      ((coordinatesAction F (positive_dimension F hF) S).map_mul g⁻¹ g).symm
    simpa using congrArg Prod.fst h
  right_inv p := by
    have he : ((coordinatesAction F (positive_dimension F hF) S g⁻¹ (p, 0)).1, 0) =
      coordinatesAction F (positive_dimension F hF) S g⁻¹ (p, 0) := by
      refine Prod.ext (by rfl) ?_
      exact (coordinatesAction_radial F hF S D g⁻¹ (p, 0)).symm
    change (coordinatesAction F (positive_dimension F hF) S g
      ((coordinatesAction F (positive_dimension F hF) S g⁻¹ (p, 0)).1, 0)).1 = p
    rw [he]
    have h := congrArg (fun f : Coordinates F ≃ₜ Coordinates F => f (p, 0))
      ((coordinatesAction F (positive_dimension F hF) S).map_mul g g⁻¹).symm
    simpa using congrArg Prod.fst h
  continuous_toFun := (coordinatesAction F (positive_dimension F hF) S g).continuous.fst.comp
    (continuous_id.prodMk continuous_const)
  continuous_invFun := (coordinatesAction F (positive_dimension F hF) S g⁻¹).continuous.fst.comp
    (continuous_id.prodMk continuous_const)

def actualCrossAction (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S) :
    S →* (Cross F ≃ₜ Cross F) where
  toFun := actualCrossHomeomorph F hF S D
  map_one' := by
    apply Homeomorph.ext
    intro p
    change (coordinatesAction F (positive_dimension F hF) S 1 (p, 0)).1 = p
    rw [map_one]
    rfl
  map_mul' g k := by
    apply Homeomorph.ext
    intro p
    change (coordinatesAction F (positive_dimension F hF) S (g * k) (p, 0)).1 =
      (coordinatesAction F (positive_dimension F hF) S g
        ((coordinatesAction F (positive_dimension F hF) S k (p, 0)).1, 0)).1
    have he : ((coordinatesAction F (positive_dimension F hF) S k (p, 0)).1, 0) =
      coordinatesAction F (positive_dimension F hF) S k (p, 0) := by
      refine Prod.ext (by rfl) ?_
      exact (coordinatesAction_radial F hF S D k (p, 0)).symm
    rw [he, map_mul]
    rfl

theorem actualCrossAction_formula (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F))
    (hc : A 1 0 = 0) (p : Cross F) :
    actualCrossAction F hF S D g p =
      crossAffine F hF D.E D.integralUnits (D.ratio g) (A 0 1 / A 1 1) p := by
  exact congrArg Prod.fst (coordinatesAction_formula F hF S D g A hA hc (p, 0))

theorem coordinatesAction_product (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (g : S) (p : Coordinates F) :
    coordinatesAction F (positive_dimension F hF) S g p =
      (actualCrossAction F hF S D g p.1, p.2) := by
  obtain ⟨A, hA, hc⟩ := D.upper g.val g.property
  rw [coordinatesAction_formula F hF S D g A hA hc,
    actualCrossAction_formula F hF S D g A hA hc]
  rfl

theorem actualCrossAction_toArch (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (g : S) (p : Cross F) :
    toArch F (actualCrossAction F hF S D g p, 0) =
      KPCuspSiegel.action F g.val (toArch F (p, 0)) := by
  rw [← coordinatesAction_product F hF S D g (p, 0)]
  exact (toArchHomeomorph F (positive_dimension F hF)).apply_symm_apply _

theorem crossRelation_actualCrossAction (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S) :
    letI := homeomorphAction (actualCrossAction F hF S D)
    crossRelation F S = MulAction.orbitRel S (Cross F) := by
  letI := homeomorphAction (actualCrossAction F hF S D)
  apply Setoid.ext
  intro p r
  change MulAction.orbitRel S _ (toArch F (p, 0)) (toArch F (r, 0)) ↔
    MulAction.orbitRel S _ p r
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    change actualCrossAction F hF S D g r = p
    have he : toArch F (actualCrossAction F hF S D g r, 0) = toArch F (p, 0) := by
      rw [actualCrossAction_toArch F hF S D]
      exact hg
    exact congrArg Prod.fst ((toArchHomeomorph F (positive_dimension F hF)).injective he)
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    change KPCuspSiegel.action F g.val (toArch F (r, 0)) = toArch F (p, 0)
    rw [← actualCrossAction_toArch F hF S D]
    exact congrArg (fun c => toArch F (c, 0)) hg
end DedekindZetaZeroFree.KPCuspCharts

end

end

section
noncomputable section
open scoped Classical Matrix
namespace DedekindZetaZeroFree.KPCuspCharts

theorem totalRelation_product (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (p r : Coordinates F) :
    totalRelation F S p r ↔ crossRelation F S p.1 r.1 ∧ p.2 = r.2 := by
  have hi := (toArchHomeomorph F (positive_dimension F hF)).injective
  have he (g : S) (p : Coordinates F) :
      KPCuspSiegel.action F g.val (toArch F p) =
        toArch F (actualCrossAction F hF S D g p.1, p.2) := by
    rw [← coordinatesAction_product F hF S D g p]
    exact ((toArchHomeomorph F (positive_dimension F hF)).apply_symm_apply _).symm
  change MulAction.orbitRel S _ (toArch F p) (toArch F r) ↔ _
  rw [crossRelation_actualCrossAction F hF S D]
  letI := homeomorphAction (actualCrossAction F hF S D)
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    have hpr : (actualCrossAction F hF S D g r.1, r.2) = p := hi ((he g r).symm.trans hg)
    refine ⟨⟨g, ?_⟩, (congrArg Prod.snd hpr).symm⟩
    change actualCrossAction F hF S D g r.1 = p.1
    have hfst := congrArg (fun a : Coordinates F => a.1) hpr
    exact hfst
  · rintro ⟨⟨g, hg⟩, ht⟩
    refine ⟨g, ?_⟩
    change KPCuspSiegel.action F g.val (toArch F r) = toArch F p
    rw [he]
    exact congrArg (toArch F) (Prod.ext hg ht.symm)

def actualRadialPresentation (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S) :
    CrossQuotient F S × ℝ ≃ₜ TotalQuotient F S where
  toFun p := Quotient.lift (fun x : Cross F => Quotient.mk (totalRelation F S) (x, p.2))
    (fun x y h => Quotient.sound ((totalRelation_product F hF S D _ _).mpr ⟨h, rfl⟩)) p.1
  invFun := Quotient.lift (fun p : Coordinates F => (Quotient.mk (crossRelation F S) p.1, p.2))
    (fun p r h => by
      obtain ⟨hc, ht⟩ := (totalRelation_product F hF S D p r).mp h
      exact Prod.ext (Quotient.sound hc) ht)
  left_inv := by
    rintro ⟨p, t⟩
    induction p using Quotient.inductionOn
    rfl
  right_inv := by
    intro p
    induction p using Quotient.inductionOn
    rfl
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_lift_prod_left
    exact continuous_quotient_mk'
  continuous_invFun := by
    apply continuous_quot_lift
    exact (continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd

@[simp] theorem actualRadialPresentation_formula (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (p : Cross F) (t : ℝ) :
    actualRadialPresentation F hF S D (Quotient.mk _ p, t) = Quotient.mk _ (p, t) := rfl

theorem highRelation_product (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S) (T : ℝ)
    (p r : {p : Coordinates F // T < p.2}) :
    highRelation F S T p r ↔ crossRelation F S p.val.1 r.val.1 ∧ p.val.2 = r.val.2 :=
  totalRelation_product F hF S D p.val r.val

def actualHighPresentation (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S) (T : ℝ) :
    CrossQuotient F S × Set.Ioi T ≃ₜ HighQuotient F S T where
  toFun p := Quotient.lift (fun x : Cross F => Quotient.mk (highRelation F S T)
      ⟨(x, p.2.val), p.2.property⟩)
    (fun x y h => Quotient.sound ((highRelation_product F hF S D T _ _).mpr ⟨h, rfl⟩)) p.1
  invFun := Quotient.lift (fun p : {p : Coordinates F // T < p.2} =>
    (Quotient.mk (crossRelation F S) p.val.1, (⟨p.val.2, p.property⟩ : Set.Ioi T)))
    (fun p r h => by
      obtain ⟨hc, ht⟩ := (highRelation_product F hF S D T p r).mp h
      exact Prod.ext (Quotient.sound hc) (Subtype.ext ht))
  left_inv := by
    rintro ⟨p, t⟩
    induction p using Quotient.inductionOn
    rfl
  right_inv := by
    intro p
    induction p using Quotient.inductionOn
    rfl
  continuous_toFun := by
    letI : LocallyCompactSpace (Set.Ioi T) := isOpen_Ioi.locallyCompactSpace
    apply isQuotientMap_quotient_mk'.continuous_lift_prod_left
    apply continuous_quotient_mk'.comp
    exact (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    apply continuous_quot_lift
    exact (continuous_quotient_mk'.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

@[simp] theorem actualHighPresentation_formula (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ParabolicData F S)
    (T : ℝ) (p : Cross F) (t : Set.Ioi T) :
    actualHighPresentation F hF S D T (Quotient.mk _ p, t) =
      Quotient.mk _ ⟨(p, t.val), t.property⟩ := rfl
end DedekindZetaZeroFree.KPCuspCharts

end

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.CompactCrossRepresentatives
section






namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

open NumberField

theorem compact_cross_representatives
    (F : Type) [Field F] [NumberField F]
    (hF : InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S)
    (G : KPCuspCharts.ChartOutput F hF S D) :
    ∃ B : Set (KPCuspCharts.Cross F), IsCompact B ∧
      ∀ p : KPCuspCharts.Cross F, ∃ γ : S, G.crossAction γ p ∈ B := by
  obtain ⟨P, B, hP, _, hB, _, hrep⟩ :=
    KPCuspSiegel.exists_compact_cross_section_representatives F hF S D G
  refine ⟨P ×ˢ B, hP.prod hB, ?_⟩
  intro p
  obtain ⟨γ, x, hx, b, hb, he⟩ := hrep (KPCuspCharts.toArch F (p, 0))
  obtain ⟨A, hA, hc⟩ := D.upper γ γ.property
  rw [G.actual_action γ A hA hc] at he
  have hmean := KPCuspCharts.toArch_meanHeight F G.positive_dimension (p, 0)
  have hp : KPCuspCharts.crossAffine F hF D.E D.integralUnits
      (D.ratio γ) (A 0 1 / A 1 1) p = (x, b) := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (congrFun he i)
    · apply Subtype.ext
      funext i
      have hi := congrArg Prod.snd (congrFun he i)
      simpa only [KPCuspCharts.crossAffine, KPCuspCharts.affine,
        KPCuspCharts.toArch, hmean, zero_add] using hi
  refine ⟨γ, ?_⟩
  rw [G.crossAction_formula γ A hA hc p, hp]
  exact ⟨hx, hb⟩

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.PrincipalCriterion
section







open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.AbelianQuotient

theorem rayCharacterPrincipalCriterion
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (ψ : RayIdealClass K m hm →* ℂ)
    (h : ∀ I : Ideal (𝓞 K), χ I =
      match rayIdealClass K m hm I with
      | none => 0
      | some c => ψ c) :
    χ.IsPrincipal ↔ ψ = 1 := by
  constructor
  · intro hχ
    let μ := narrowIdealModulus K m hm
    have key : ψ.toHomUnits = (1 : RayIdealClass K m hm →* ℂˣ) := by
      apply ClassFieldTheory.rayClassGroup_hom_ext_finitePrime K μ
      intro v hv
      have hv' : v ∉ μ.finitePart.support := hv
      apply Units.ext
      rw [MonoidHom.coe_toHomUnits]
      show ψ (ClassFieldTheory.rayClassOfFinitePrime μ v hv) = 1
      have hnot : ¬ m ≤ v.asIdeal := by
        intro hle
        apply hv'
        rw [Finsupp.mem_support_iff, narrowIdealModulus_finitePart]
        exact Multiset.count_ne_zero.mpr
          ((Ideal.mem_normalizedFactors_iff hm).mpr ⟨v.isPrime, hle⟩)
      have hcoprime : v.asIdeal ⊔ m = ⊤ := by
        by_contra hne
        have heq := v.isMaximal.eq_of_le hne le_sup_left
        exact hnot (heq ▸ le_sup_right)
      have hval : χ v.asIdeal = 1 := hχ v.asIdeal v.ne_bot hcoprime
      have hs := rayIdealClass_of_finitePrime K m hm v hv'
      have hd := h v.asIdeal
      rw [hval, hs] at hd
      simpa using hd.symm
    apply MonoidHom.ext
    intro c
    have h1 : ψ.toHomUnits c = 1 := by simp [key]
    rw [← MonoidHom.coe_toHomUnits ψ c, h1]
    simp
  · intro hψ I hI hcoprime
    rw [h I, rayIdealClass_eq_some K m hm I hI hcoprime]
    simp [hψ]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterDescent
section









open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

instance rayIdealClass_finite
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : Finite (RayIdealClass K m hm) :=
  ClassFieldTheory.rayClassGroup_finite K (narrowIdealModulus K m hm)

theorem rayCharacterDescent
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) :
    ∃ ψ : RayIdealClass K m hm →* ℂ,
      (∀ I : Ideal (𝓞 K), χ I =
        match rayIdealClass K m hm I with
        | none => 0
        | some c => ψ c) ∧
      (χ.IsPrincipal ↔ ψ = 1) := by
  classical
  obtain ⟨f, hf⟩ :
      ∃ f : ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus K m hm) →* ℂˣ,
        (∀ I : Ideal (𝓞 K), I ≠ ⊥ → I ⊔ m = ⊤ →
          ∀ J : ClassFieldTheory.rayClassPrimeToIdeals (narrowIdealModulus K m hm),
            ((J : ClassFieldTheory.NumberFieldFractionalIdealGroup K) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
              (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) →
            (f J : ℂ) = χ I) :=
    rayFractionalCharacterExtension K m hm χ
  have hker : ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo
      (narrowIdealModulus K m hm) ≤ f.ker :=
    rayFractionalCharacterKernel K m hm χ f hf
  let N := ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (narrowIdealModulus K m hm)
  let lift : RayIdealClass K m hm →* ℂˣ := QuotientGroup.lift N f hker
  let ψ : RayIdealClass K m hm →* ℂ := (Units.coeHom ℂ).comp lift
  have hψ : ∀ I : Ideal (𝓞 K), χ I =
      match rayIdealClass K m hm I with
      | none => 0
      | some c => ψ c := by
    intro I
    by_cases h : I = ⊥ ∨ I ⊔ m ≠ ⊤
    · rw [rayIdealClass_eq_none K m hm I h]
      exact (χ.eq_zero_iff' I).mpr h
    · obtain ⟨hI, hcn⟩ := not_or.mp h
      have hI : I ≠ ⊥ := hI
      have hcoprime : I ⊔ m = ⊤ := not_not.mp hcn
      rw [rayIdealClass_eq_some K m hm I hI hcoprime]
      have hJ : ((rayIdealClassRepresentative K m hm I hI hcoprime :
          ClassFieldTheory.NumberFieldFractionalIdealGroup K) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        show ((rayIdealFractionalIdeal K I hI :
          ClassFieldTheory.NumberFieldFractionalIdealGroup K) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        rw [rayIdealFractionalIdeal_coe]
      have hfI := hf I hI hcoprime (rayIdealClassRepresentative K m hm I hI hcoprime) hJ
      have hlift : lift (QuotientGroup.mk' N
          (rayIdealClassRepresentative K m hm I hI hcoprime)) =
          f (rayIdealClassRepresentative K m hm I hI hcoprime) := by
        dsimp only [lift]
        rw [← MonoidHom.comp_apply, QuotientGroup.lift_comp_mk']
      simp only [ψ, MonoidHom.comp_apply, Units.coeHom_apply]
      rw [hlift]
      exact hfI.symm
  exact ⟨ψ, hψ, rayCharacterPrincipalCriterion K m hm χ ψ hψ⟩

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterOfGroupCharacter
section







noncomputable section

open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

def rayCharacterOfGroupCharacter
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ψ : RayIdealClass K m hm →* ℂˣ) :
    DedekindZetaZeroFree.RayClassCharacter K m where
  toFun I := match rayIdealClass K m hm I with
    | none => 0
    | some a => (ψ a : ℂ)
  map_mul' I J := by
    rw [rayIdealClass_mul]
    cases hI : rayIdealClass K m hm I <;>
      cases hJ : rayIdealClass K m hm J <;> simp [hI, hJ]
  map_top' := by simp
  eq_zero_iff' I := by
    rw [← rayIdealClass_eq_none_iff K m hm I]
    cases hI : rayIdealClass K m hm I <;> simp
  map_span' α hα hcong hpos := by
    rw [rayIdealClass_span K m hm α hα hcong hpos]
    simp

@[simp] theorem rayCharacterOfGroupCharacter_apply
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ψ : RayIdealClass K m hm →* ℂˣ)
    (I : Ideal (𝓞 K)) :
    rayCharacterOfGroupCharacter K m hm ψ I =
      match rayIdealClass K m hm I with
      | none => 0
      | some a => (ψ a : ℂ) := by
  rfl

theorem rayCharacterOfGroupCharacter_finitePrime
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ψ : RayIdealClass K m hm →* ℂˣ)
    (p : HeightOneSpectrum (𝓞 K))
    (hp : p ∉ (narrowIdealModulus K m hm).finitePart.support) :
    rayCharacterOfGroupCharacter K m hm ψ p.asIdeal =
      (ψ (ClassFieldTheory.rayClassOfFinitePrime (narrowIdealModulus K m hm) p hp) : ℂ) := by
  rw [rayCharacterOfGroupCharacter_apply, rayIdealClass_of_finitePrime K m hm p hp]

theorem rayCharacterOfGroupCharacter_isPrincipal_iff
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (ψ : RayIdealClass K m hm →* ℂˣ) :
    (rayCharacterOfGroupCharacter K m hm ψ).IsPrincipal ↔ ψ = 1 := by
  rw [rayCharacterPrincipalCriterion K m hm
    (rayCharacterOfGroupCharacter K m hm ψ) ((Units.coeHom ℂ).comp ψ)
    (fun I => rayCharacterOfGroupCharacter_apply K m hm ψ I)]
  constructor
  · intro h
    apply MonoidHom.ext
    intro a
    apply Units.ext
    exact congrArg (fun f : RayIdealClass K m hm →* ℂ => f a) h
  · intro h
    subst ψ
    apply MonoidHom.ext
    intro a
    simp

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.FiniteOrderAndNormBounds
section






open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem rayCharacterFiniteOrder
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) :
    ∃ n : ℕ, 0 < n ∧
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → I ⊔ m = ⊤ → χ I ^ n = 1 := by
  obtain ⟨ψ, hχ, -⟩ := rayCharacterDescent K m hm χ
  refine ⟨Nat.card (RayIdealClass K m hm), Nat.card_pos, ?_⟩
  intro I hI hcop
  have hne : rayIdealClass K m hm I ≠ none := by
    intro h
    rw [rayIdealClass_eq_none_iff] at h
    exact h.elim hI (fun h2 => h2 hcop)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
  rw [hχ I, hc]
  rw [← map_pow, pow_card_eq_one', map_one]

theorem rayCharacter_norm_le_one
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) :
    ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1 := by
  obtain ⟨ψ, hχ, -⟩ := rayCharacterDescent K m hm χ
  intro I
  have hn : Nat.card (RayIdealClass K m hm) ≠ 0 := Nat.card_pos.ne'
  rw [hχ I]
  cases h : rayIdealClass K m hm I with
  | none => simp
  | some c =>
    have hpow : ψ c ^ Nat.card (RayIdealClass K m hm) = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hpow hn]

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterUnitarityAndOrthogonality
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped NumberField
open DedekindZetaZeroFree.AbelianQuotient

variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}

theorem rayClassCharacter_norm_eq_one
    (hm : m ≠ ⊥) (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hIm : I ⊔ m = ⊤) :
    ‖η I‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := rayCharacterFiniteOrder F m hm η
  exact Complex.norm_eq_one_of_pow_eq_one (hpow I hI hIm) hn.ne'

theorem rayClassCharacter_norm_le_one
    (hm : m ≠ ⊥) (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : Ideal (𝓞 F)) : ‖η I‖ ≤ 1 := by
  exact rayCharacter_norm_le_one F m hm η I

theorem rayCharacterDescent_norm_eq_one
    (hm : m ≠ ⊥) (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (ψ : RayIdealClass F m hm →* ℂ)
    (hdescent : ∀ I : Ideal (𝓞 F), η I =
      match rayIdealClass F m hm I with
      | none => 0
      | some c => ψ c)
    (c : RayIdealClass F m hm) : ‖ψ c‖ = 1 := by
  have hpow : ψ c ^ Nat.card (RayIdealClass F m hm) = 1 := by
    rw [← map_pow, pow_card_eq_one', map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne'

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.ResidueUnitCharacters
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}

private theorem residueLift_coprime (α : 𝓞 F) (u : (𝓞 F ⧸ m)ˣ)
    (hu : (u : 𝓞 F ⧸ m) = Ideal.Quotient.mk m α) :
    Ideal.span {α} ⊔ m = ⊤ := by
  obtain ⟨δ, hδ⟩ := Ideal.Quotient.mk_surjective ((↑(u⁻¹)) : 𝓞 F ⧸ m)
  have hprod : Ideal.Quotient.mk m (α * δ) = 1 := by
    rw [map_mul, ← hu, hδ]
    exact u.val_inv
  have hmem : α * δ - 1 ∈ m := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hprod
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  have hmul : α * δ ∈ Ideal.span {α} ⊔ m :=
    Ideal.mem_sup_left (Ideal.mul_mem_right δ _ (Ideal.subset_span (by simp)))
  have hsub := (Ideal.span {α} ⊔ m).sub_mem hmul (Ideal.mem_sup_right hmem)
  simpa using hsub

theorem residueUnit_exists_nonzero_lift
    (hmt : m ≠ ⊤) (u : (𝓞 F ⧸ m)ˣ) :
    ∃ α : 𝓞 F, α ≠ 0 ∧ Ideal.span {α} ⊔ m = ⊤ ∧
      (u : 𝓞 F ⧸ m) = Ideal.Quotient.mk m α := by
  letI : Nontrivial (𝓞 F ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hmt
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ m)
  refine ⟨α, ?_, residueLift_coprime α u hα.symm, hα.symm⟩
  intro hz
  have hu0 : (u : 𝓞 F ⧸ m) = 0 := by simpa [hz] using hα.symm
  exact u.isUnit.ne_zero hu0

private theorem residue_positive (hF : NumberField.IsTotallyComplex F)
    (α : 𝓞 F) : ∀ φ : F →+* ℝ, 0 < φ (α : F) := by
  letI := hF
  intro φ
  exfalso
  apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal
    (Complex.ofRealHom.comp φ)
  change star (Complex.ofRealHom.comp φ) = Complex.ofRealHom.comp φ
  ext x
  simp

theorem residueRayCharacter_lift_compatible
    (hF : NumberField.IsTotallyComplex F) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (α β : 𝓞 F) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαcop : Ideal.span {α} ⊔ m = ⊤) (hβcop : Ideal.span {β} ⊔ m = ⊤)
    (hres : Ideal.Quotient.mk m α = Ideal.Quotient.mk m β) :
    η (Ideal.span {α}) = η (Ideal.span {β}) := by
  letI : Nontrivial (𝓞 F ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hmt
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp
    (Ideal.isCoprime_iff_sup_eq.mpr hαcop)
  obtain ⟨δ, haδ⟩ := Ideal.mem_span_singleton.mp ha
  have hprod : Ideal.Quotient.mk m (α * δ) = 1 := by
    have h := congrArg (Ideal.Quotient.mk m) hab
    simpa [← haδ, hb, Ideal.Quotient.eq_zero_iff_mem.mpr hb] using h
  let u : (𝓞 F ⧸ m)ˣ :=
    ⟨Ideal.Quotient.mk m α, Ideal.Quotient.mk m δ,
      by simpa using hprod, by simpa [mul_comm] using hprod⟩
  have hδ : δ ≠ 0 := by
    intro hz
    have : (↑(u⁻¹) : 𝓞 F ⧸ m) = 0 := by change Ideal.Quotient.mk m δ = 0; simp [hz]
    exact (u⁻¹).isUnit.ne_zero this
  have hδcop : Ideal.span {δ} ⊔ m = ⊤ := residueLift_coprime δ (u⁻¹) rfl
  have hβprod : Ideal.Quotient.mk m (β * δ) = 1 := by
    rw [map_mul, ← hres, ← map_mul]
    exact hprod
  have hαδ := η.map_span' (α * δ) (mul_ne_zero hα hδ)
    ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hprod) (residue_positive hF _)
  have hβδ := η.map_span' (β * δ) (mul_ne_zero hβ hδ)
    ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hβprod) (residue_positive hF _)
  rw [← Ideal.span_singleton_mul_span_singleton, η.map_mul'] at hαδ hβδ
  have hηδ : η (Ideal.span {δ}) ≠ 0 := by
    rw [ne_eq, η.eq_zero_iff']
    simp [Ideal.span_singleton_eq_bot, hδ, hδcop]
  exact mul_right_cancel₀ hηδ (hαδ.trans hβδ.symm)

 def residueLift (hmt : m ≠ ⊤) (u : (𝓞 F ⧸ m)ˣ) : 𝓞 F :=
  Classical.choose (residueUnit_exists_nonzero_lift hmt u)

 theorem residueLift_spec (hmt : m ≠ ⊤) (u : (𝓞 F ⧸ m)ˣ) :
    residueLift hmt u ≠ 0 ∧ Ideal.span {residueLift hmt u} ⊔ m = ⊤ ∧
      (u : 𝓞 F ⧸ m) = Ideal.Quotient.mk m (residueLift hmt u) :=
  Classical.choose_spec (residueUnit_exists_nonzero_lift hmt u)

 def residueValue (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (u : (𝓞 F ⧸ m)ˣ) : ℂˣ :=
  Units.mk0 (η (Ideal.span {residueLift hmt u})) (by
    rw [ne_eq, η.eq_zero_iff']
    simp [Ideal.span_singleton_eq_bot, (residueLift_spec hmt u).1,
      (residueLift_spec hmt u).2.1])

 theorem residueValue_apply
    (hF : NumberField.IsTotallyComplex F) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (α : 𝓞 F) (hα : α ≠ 0) (hcop : Ideal.span {α} ⊔ m = ⊤)
    (u : (𝓞 F ⧸ m)ˣ) (hu : (u : 𝓞 F ⧸ m) = Ideal.Quotient.mk m α) :
    (residueValue hmt η u : ℂ) = η (Ideal.span {α}) := by
  exact residueRayCharacter_lift_compatible hF hm hmt η _ α
    (residueLift_spec hmt u).1 hα (residueLift_spec hmt u).2.1 hcop
    ((residueLift_spec hmt u).2.2.symm.trans hu)

def residueRayCharacter
    (hF : NumberField.IsTotallyComplex F) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    (𝓞 F ⧸ m)ˣ →* ℂˣ where
  toFun := residueValue hmt η
  map_one' := by
    apply Units.ext
    change (residueValue hmt η 1 : ℂ) = 1
    rw [residueValue_apply hF hm hmt η 1 one_ne_zero (by simp) 1 (by simp)]
    simpa using η.map_top'
  map_mul' u v := by
    apply Units.ext
    change (residueValue hmt η (u * v) : ℂ) =
      (residueValue hmt η u : ℂ) * (residueValue hmt η v : ℂ)
    let α := residueLift hmt u
    let β := residueLift hmt v
    have hα := residueLift_spec hmt u
    have hβ := residueLift_spec hmt v
    have hcop : Ideal.span {α * β} ⊔ m = ⊤ := by
      rw [← Ideal.span_singleton_mul_span_singleton,
        Ideal.mul_sup_eq_of_coprime_left hα.2.1, hβ.2.1]
    rw [residueValue_apply hF hm hmt η (α * β) (mul_ne_zero hα.1 hβ.1) hcop
      (u * v) (by simp only [Units.val_mul, map_mul]; rw [hα.2.2, hβ.2.2])]
    exact (congrArg η (Ideal.span_singleton_mul_span_singleton α β)).symm.trans
      (η.map_mul' _ _)

theorem residueRayCharacter_apply
    (hF : NumberField.IsTotallyComplex F) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (α : 𝓞 F) (hα : α ≠ 0) (hcop : Ideal.span {α} ⊔ m = ⊤)
    (u : (𝓞 F ⧸ m)ˣ) (hu : (u : 𝓞 F ⧸ m) = Ideal.Quotient.mk m α) :
    (residueRayCharacter hF hm hmt η u : ℂ) = η (Ideal.span {α}) := by
  exact residueValue_apply hF hm hmt η α hα hcop u hu

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveResidueCharacterKernels
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}

theorem residueRayCharacter_kernel_trivial_iff
    (hF : NumberField.IsTotallyComplex F) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (f : Ideal (𝓞 F)) (hmf : m ≤ f) :
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ f → Ideal.span {α} ⊔ m = ⊤ →
      η (Ideal.span {α}) = 1) ↔
    (∀ u : (𝓞 F ⧸ m)ˣ,
      Units.map (Ideal.Quotient.factor hmf).toMonoidHom u = 1 →
      residueRayCharacter hF hm hmt η u = 1) := by
  classical
  constructor
  · intro h u hu
    obtain ⟨α, hα, hcop, hlift⟩ := residueUnit_exists_nonzero_lift hmt u
    have hq : Ideal.Quotient.mk f α = 1 := by
      have hv := congrArg (fun v : (𝓞 F ⧸ f)ˣ => (v : 𝓞 F ⧸ f)) hu
      simpa [Units.coe_map, hlift, Ideal.Quotient.factor_mk] using hv
    apply Units.ext
    simpa only [Units.val_one, residueRayCharacter_apply hF hm hmt η α hα hcop u hlift]
      using h α hα ((Ideal.Quotient.mk_eq_one_iff_sub_mem α).mp hq) hcop
  · intro h α hα hcong hcop
    have hunit : IsUnit (Ideal.Quotient.mk m α) := by
      apply Ideal.span_singleton_eq_top.mp
      have hx := congrArg (Ideal.map (Ideal.Quotient.mk m)) hcop
      simpa only [Ideal.map_sup, Ideal.map_span, Ideal.map_quotient_self,
        Ideal.map_top, sup_bot_eq, Set.image_singleton] using hx
    obtain ⟨u, hu⟩ := hunit
    have hker : Units.map (Ideal.Quotient.factor hmf).toMonoidHom u = 1 := by
      apply Units.ext
      simpa [Units.coe_map, hu, Ideal.Quotient.factor_mk] using
        (Ideal.Quotient.mk_eq_one_iff_sub_mem α).mpr hcong
    have hv := congrArg (fun v : ℂˣ => (v : ℂ)) (h u hker)
    simpa only [Units.val_one, residueRayCharacter_apply hF hm hmt η α hα hcop u hu] using hv

theorem isPrimitive_iff_residueRayCharacter_kernel_nontrivial
    (hF : NumberField.IsTotallyComplex F) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    η.IsPrimitive ↔
    ∀ (f : Ideal (𝓞 F)) (hmf : m < f), ∃ u : (𝓞 F ⧸ m)ˣ,
      Units.map (Ideal.Quotient.factor hmf.le).toMonoidHom u = 1 ∧
      residueRayCharacter hF hm hmt η u ≠ 1 := by
  classical
  constructor
  · intro hprim f hmf
    by_contra hn
    have hker : ∀ u : (𝓞 F ⧸ m)ˣ,
        Units.map (Ideal.Quotient.factor hmf.le).toMonoidHom u = 1 →
        residueRayCharacter hF hm hmt η u = 1 := by
      simpa only [not_exists, not_and, not_not] using hn
    have htriv := (residueRayCharacter_kernel_trivial_iff hF hm hmt η f hmf.le).mpr hker
    obtain ⟨α, hα, hcong, _, hcop, hne⟩ := hprim f hmf
    exact hne (htriv α hα hcong hcop)
  · intro h f hmf
    have hn : ¬ (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ f →
        Ideal.span {α} ⊔ m = ⊤ → η (Ideal.span {α}) = 1) := by
      intro htriv
      obtain ⟨u, hker, hne⟩ := h f hmf
      exact hne ((residueRayCharacter_kernel_trivial_iff hF hm hmt η f hmf.le).mp htriv u hker)
    push_neg at hn
    obtain ⟨α, hα, hcong, hcop, hne⟩ := hn
    refine ⟨α, hα, hcong, ?_, hcop, hne⟩
    letI := hF
    intro φ
    have hc := NumberField.IsTotallyComplex.complexEmbedding_not_isReal
      (Complex.ofRealHom.comp φ)
    apply (hc ?_).elim
    apply NumberField.ComplexEmbedding.isReal_iff.mpr
    ext x
    simp [NumberField.ComplexEmbedding.conjugate]

theorem residueRayCharacter_exists_kernel_ne_one
    (hF : NumberField.IsTotallyComplex F) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (hprim : η.IsPrimitive)
    (f : Ideal (𝓞 F)) (hmf : m < f) :
    ∃ u : (𝓞 F ⧸ m)ˣ,
      Units.map (Ideal.Quotient.factor hmf.le).toMonoidHom u = 1 ∧
      residueRayCharacter hF hm hmt η u ≠ 1 := by
  exact (isPrimitive_iff_residueRayCharacter_kernel_nontrivial hF hm hmt η).mp hprim f hmf

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PrimeClassFactorization
section







open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient

theorem rayClassFinitePrimeFactorization
    (K : Type) [Field K] [NumberField K]
    (μ : ClassFieldTheory.RayClassModulus K)
    (c : ClassFieldTheory.RayClassGroup μ) :
    let V := {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
      v ∉ μ.finitePart.support}
    ∃ (s : Finset V) (e : V → ℤ),
      c = ∏ v ∈ s,
        (ClassFieldTheory.rayClassOfFinitePrime μ v.val v.property) ^ e v := by
  classical
  let V := {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
    v ∉ μ.finitePart.support}
  obtain ⟨J, rfl⟩ := QuotientGroup.mk'_surjective
    (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo μ) c
  let f := ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector J.val
  have hf : ∀ v ∈ f.support, v ∉ μ.finitePart.support := by
    intro v hv hμ
    have hz := J.property v hμ
    exact (Finsupp.mem_support_iff.mp hv) hz
  let s : Finset V := f.support.subtype (fun v => v ∉ μ.finitePart.support)
  let P : V → ClassFieldTheory.rayClassPrimeToIdeals μ := fun v =>
    ⟨ClassFieldTheory.finitePrimeFractionalIdeal v.val, by
      intro w hw
      exact FractionalIdeal.count_maximal_coprime K w
        (fun h => (h ▸ v.property) hw)⟩
  have hfac : J.val = ∏ v ∈ f.support,
      ClassFieldTheory.finitePrimeFractionalIdeal v ^ f v := by
    have h := ClassFieldTheory.NumberFieldFractionalIdealGroup.ext_count
      (I := ClassFieldTheory.NumberFieldFractionalIdealGroup.factorization
        (Multiplicative.ofAdd f)) (J := J.val) (fun v => by
          rw [ClassFieldTheory.NumberFieldFractionalIdealGroup.count_factorization]
          exact ClassFieldTheory.NumberFieldFractionalIdealGroup.countVector_apply J.val v)
    exact h.symm
  have hJ : J = ∏ v ∈ s, P v ^ f v.val := by
    apply Subtype.ext
    change J.val = (ClassFieldTheory.rayClassPrimeToIdeals μ).subtype
      (∏ v ∈ s, P v ^ f v.val)
    rw [map_prod]
    simp only [map_zpow]
    exact hfac.trans (Finset.prod_subtype_of_mem
      (fun v => ClassFieldTheory.finitePrimeFractionalIdeal v ^ f v) hf).symm
  refine ⟨s, (fun v => f v.val), ?_⟩
  rw [hJ, map_prod]
  simp only [map_zpow]
  rfl

end DedekindZetaZeroFree.AbelianQuotient

end
