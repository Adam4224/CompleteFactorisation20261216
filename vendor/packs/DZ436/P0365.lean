-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0362
public import DZ436.P0336
public import DZ436.P0316
public import DZ436.P0313
public import DZ436.P0248
public import DZ436.P0255
public import DZ436.P0349

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.RationalComponents.Defs
section








noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPActualComponentHaarSources

open KPMsFixedHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
variable (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

abbrev Gi (i : Fin A.componentCount) :=
  KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)

def rationalEquiv : KPCuspArithmetic.PGL2 F ≃*
    KPRationalAdelicSplitting.RationalPGL2 F :=
  QuotientGroup.quotientMulEquivOfEq Matrix.GeneralLinearGroup.center_eq_range_scalar

def Ga (i : Fin A.componentCount) :
    Subgroup (KPSmoothActualFlowData.GInfinity F) :=
  (Gi F ζ hζ hF U A i).map
    ((KPSmoothLocalQuotientCharts.archProjection F ζ hζ).comp
      ((KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).comp
        (rationalEquiv F).toMonoidHom))

def B (i : Fin A.componentCount) :=
  KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U (A.representative i)

def C (i : Fin A.componentCount) :=
  Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i))

def m (p : KPSmoothActualFlowData.GInfinity F ×
    KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2.val

end DedekindZetaZeroFree.KPActualComponentHaarSources

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.RationalComponents.PartialRationalTiling
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal Pointwise
open MeasureTheory Function

namespace DedekindZetaZeroFree.KPActualComponentHaarSources

open KPMsFixedHaar

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem actual_archProjection_compare
    (g : KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w =
      Matrix.ProjGenLinGroup.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) := by
  open KPAdelicCoverRestrictedProduct in
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) g
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _ (projection F ζ hζ g)) =
    Matrix.ProjGenLinGroup.map _ (Matrix.ProjGenLinGroup.mk
      (matrixEval F (Sum.inl w) (projection F ζ hζ g)))
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.GeneralLinearGroup.map_comp]
  rfl

private theorem actual_finiteSubgroup_eq :
    PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ =
      KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  obtain ⟨e, he, hi, hs, hker, hrest⟩ :=
    PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  rw [← hker]
  ext g
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hg
    funext w
    let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have hw := congrFun hg w
    rw [actual_archProjection_compare] at hw
    have hw' := congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom) hw
    simp only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp] at hw'
    simpa [e] using hw'
  · intro hg
    funext w
    rw [actual_archProjection_compare, hg]
    exact map_one _

 theorem actual_product_splitting :
    ∃ e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ*
      KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ,
      ∀ a c, e (a, c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e, he, hrest⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hf := actual_finiteSubgroup_eq F ζ hζ
  change ∃ e : (PGLComplex.AdelicSlicesRaw.ArchGroup F ×
    KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* _, _
  rw [← hf]
  exact ⟨e, he⟩

open KPAdelicCoverRestrictedProduct

private theorem finiteProjection_local_infinite (v : NumberField.InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v)) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v) g)) = 1 := by
  classical
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g))) = 1
  have he : Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
      (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g)) = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    apply Subtype.ext
    funext q
    have h := restrictedProjection_eval F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g) (Sum.inr q)
    have hn : localToRestricted F ζ hζ (Sum.inl v) g (Sum.inr q) = 1 := by
      exact RestrictedProduct.mulSingle_eq_of_ne' _ _ (by simp)
    rw [hn, map_one] at h
    convert congrArg (fun m => m i j) h using 1
    · rfl
    · by_cases hij : i = j <;> subst_vars <;> simp [Matrix.one_apply, *] <;> rfl
  rw [he, map_one]

private theorem finiteProjection_archimedeanInsertion (a : KPSmoothActualFlowData.GInfinity F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = 1 := by
  unfold KPSmoothActualFlowData.archimedeanInsertion
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, finiteProjection_local_infinite]
  simp

 def tilingLift : KPCuspArithmetic.PGL2 F →* Cover F ζ hζ :=
  (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).comp (rationalEquiv F).toMonoidHom

 def tilingArch : KPCuspArithmetic.PGL2 F →* KPSmoothActualFlowData.GInfinity F :=
  (KPSmoothLocalQuotientCharts.archProjection F ζ hζ).comp (tilingLift F ζ hζ)

 theorem tilingLift_finite (γ : KPCuspArithmetic.PGL2 F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ (tilingLift F ζ hζ γ) =
      KPFiniteComponents.diagonal F γ := by
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  have he : rationalEquiv F (Matrix.ProjGenLinGroup.mk a) =
      KPRationalAdelicSplitting.rationalPGLQuotient F a :=
    QuotientGroup.quotientMulEquivOfEq_mk _ a
  simp only [tilingLift, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, he, KPRationalAdelicSplitting.rationalPGLHom_mk]
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (projection F ζ hζ (rationalSection F ζ hζ a))) = _
  exact congrArg (fun k => Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) k))
      (projection_rationalSection F ζ hζ a)

 theorem tilingArch_injective : Function.Injective (tilingArch F ζ hζ) := by
  have hi : Function.Injective (tilingLift F ζ hζ) :=
    (KPRationalAdelicSplitting.rationalPGL_splitting F ζ hζ).1.comp (rationalEquiv F).injective
  intro x y hxy
  apply hi
  have hx : tilingLift F ζ hζ x ∈ ActualQuotient.rationalSubgroup F ζ hζ :=
    ⟨rationalEquiv F x, rfl⟩
  have hy : tilingLift F ζ hζ y ∈ ActualQuotient.rationalSubgroup F ζ hζ :=
    ⟨rationalEquiv F y, rfl⟩
  exact congrArg Subtype.val (ActualQuotient.actual_rational_arch_injective F ζ hζ
    (a₁ := ⟨tilingLift F ζ hζ x, hx⟩) (a₂ := ⟨tilingLift F ζ hζ y, hy⟩) hxy)

 theorem tiling_arch_m (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPSmoothLocalQuotientCharts.archProjection F ζ hζ (m F ζ hζ (a,c)) = a := by
  have hc : KPSmoothLocalQuotientCharts.archProjection F ζ hζ c.val = 1 := by
    change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ c.val = 1
    funext w
    rw [actual_archProjection_compare]
    have hh := c.property
    change KPCuspGenuineMonodromy.archProjection F ζ hζ c.val = 1 at hh
    rw [hh]
    exact map_one _
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
    (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a * c.val) = a
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ c.val = 1 at hc
  rw [map_mul, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion, hc, mul_one]

 theorem tiling_finite_m (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ (m F ζ hζ (a,c)) =
      KPCuspGenuineMonodromy.finiteBase F ζ hζ c := by
  simp only [m, map_mul, finiteProjection_archimedeanInsertion, one_mul]
  rfl

 theorem tiling_central_base (ε : rootsOfUnity 3 F) :
    KPCuspGenuineMonodromy.finiteBase F ζ hζ (KPCuspGenuineMonodromy.central F ζ hζ ε) = 1 := by
  have hm : KPCuspGenuineMonodromy.central F ζ hζ ε ∈
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ).ker := by
    rw [← (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1]
    exact ⟨ε, rfl⟩
  exact hm

 theorem tiling_orbit_base (U : Level F ζ hζ)
    (g c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    c ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g ↔
      ∃ u : U.toOpenSubgroup,
        KPCuspGenuineMonodromy.finiteBase F ζ hζ c =
          KPCuspGenuineMonodromy.finiteBase F ζ hζ g *
            KPCuspGenuineMonodromy.finiteBase F ζ hζ u := by
  constructor
  · rintro ⟨ε,u,rfl⟩
    exact ⟨u, by simp only [map_mul, tiling_central_base, one_mul]⟩
  · rintro ⟨u, hu⟩
    have hk : c * (g * u)⁻¹ ∈ (KPCuspGenuineMonodromy.central F ζ hζ).range := by
      rw [(KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1,
        MonoidHom.mem_ker, map_mul, map_inv, map_mul, hu, mul_inv_cancel]
    obtain ⟨ε, hε⟩ := hk
    refine ⟨ε, u, ?_⟩
    rw [hε]
    group

 theorem tiling_overlap_primitive (U : Level F ζ hζ)
    (g b c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (δ : KPCuspArithmetic.PGL2 F)
    (hb : b ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g)
    (hc : c ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g)
    (he : KPFiniteComponents.diagonal F δ * KPCuspGenuineMonodromy.finiteBase F ζ hζ b =
      KPCuspGenuineMonodromy.finiteBase F ζ hζ c) :
    δ ∈ KPCuspGenuineMonodromy.Component F ζ hζ U g := by
  obtain ⟨u,hu⟩ := (tiling_orbit_base F ζ hζ U g b).mp hb
  obtain ⟨v,hv⟩ := (tiling_orbit_base F ζ hζ U g c).mp hc
  change KPFiniteComponents.diagonal F δ ∈
    (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
      (MulAut.conj (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)).toMonoidHom
  refine ⟨KPCuspGenuineMonodromy.finiteBase F ζ hζ (v * u⁻¹),
    ⟨v * u⁻¹, (v * u⁻¹).property, rfl⟩, ?_⟩
  rw [hu,hv] at he
  simp only [MulAut.conj_apply, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  have hh := congrArg (fun x => x * (KPCuspGenuineMonodromy.finiteBase F ζ hζ u)⁻¹ *
    (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)⁻¹) he
  simpa [mul_assoc] using hh.symm

 theorem tiling_preserve_base (U : Level F ζ hζ)
    (g b c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (δ : KPCuspGenuineMonodromy.Component F ζ hζ U g)
    (hb : b ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g)
    (he : KPCuspGenuineMonodromy.finiteBase F ζ hζ c =
      KPFiniteComponents.diagonal F δ * KPCuspGenuineMonodromy.finiteBase F ζ hζ b) :
    c ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g := by
  obtain ⟨u,hu⟩ := (tiling_orbit_base F ζ hζ U g b).mp hb
  obtain ⟨ε,v,hv⟩ := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U g δ
  have hh := congrArg (KPCuspGenuineMonodromy.finiteBase F ζ hζ) hv
  simp only [map_mul, tiling_central_base, one_mul] at hh
  rw [← MonoidHom.comp_apply,
    (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1] at hh
  apply (tiling_orbit_base F ζ hζ U g c).mpr
  refine ⟨v*u, ?_⟩
  rw [he,hu,← mul_assoc,hh]
  change _ = KPCuspGenuineMonodromy.finiteBase F ζ hζ g *
    KPCuspGenuineMonodromy.finiteBase F ζ hζ (v.val*u.val)
  simp only [map_mul,mul_assoc]

 def tilingRational (δ : KPCuspArithmetic.PGL2 F) :
    KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ :=
  ⟨tilingLift F ζ hζ δ, ⟨rationalEquiv F δ, rfl⟩⟩

 theorem tilingRational_surjective : Function.Surjective (tilingRational F ζ hζ) := by
  rintro ⟨x,δ,hδ⟩
  exact ⟨(rationalEquiv F).symm δ, Subtype.ext (by simpa [tilingRational,tilingLift] using hδ)⟩

 theorem tiling_quotient_invariant
    (δ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (x : Cover F ζ hζ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (δ.val*x) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change x*(δ.val*x)⁻¹ ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ
  simpa [mul_inv_rev, mul_assoc] using
    (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem δ.property

 theorem tiling_projection_mem (U : Level F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (g b : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (a : KPSmoothActualFlowData.GInfinity F)
    (hb : b ∈ KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g) :
    P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (m F ζ hζ (a,b))) ∈
      Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U g) := by
  obtain ⟨ε,u,rfl⟩ := hb
  refine ⟨Quotient.mk _ (archBasepoint F a), ?_⟩
  simp only [m, P.formula]
  change Quotient.mk _ (archBasepoint F a,g) =
    Quotient.mk _ (archBasepoint F a,KPCuspGenuineMonodromy.central F ζ hζ ε * g * u)
  apply Quotient.sound
  exact ⟨1,ε,u,by simp,by simp⟩

 theorem tiling_projection_cover (U : Level F ζ hζ)
    (P : SphericalTransport F ζ hζ)
    (g c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (a : KPSmoothActualFlowData.GInfinity F)
    (hc : P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (m F ζ hζ (a,c))) ∈
      Set.range (KPFiniteCuspAtlas.componentMap F ζ hζ U g)) :
    ∃ δ : KPCuspArithmetic.PGL2 F, ∃ u : U.toOpenSubgroup,
      KPFiniteComponents.diagonal F δ * KPCuspGenuineMonodromy.finiteBase F ζ hζ c =
        KPCuspGenuineMonodromy.finiteBase F ζ hζ g *
          KPCuspGenuineMonodromy.finiteBase F ζ hζ u := by
  obtain ⟨y,hy⟩ := hc
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective y
  simp only [m, P.formula] at hy
  change Quotient.mk _ (y,g) = Quotient.mk _ (archBasepoint F a,c) at hy
  obtain ⟨δ,ε,u,hx,he⟩ := Quotient.exact hy.symm
  refine ⟨δ,u⁻¹,?_⟩
  have hh := congrArg (KPCuspGenuineMonodromy.finiteBase F ζ hζ) he
  simp only [map_mul,tiling_central_base, mul_one] at hh
  rw [← MonoidHom.comp_apply,
    (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1] at hh
  have hh' := congrArg (fun x => x * (KPCuspGenuineMonodromy.finiteBase F ζ hζ u.val)⁻¹) hh
  simpa [mul_assoc] using hh'.symm

private theorem tiling_normalize
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount)
    (D : Set (KPSmoothActualFlowData.GInfinity F))
    (hDexact : ∀ x : KPSmoothActualFlowData.GInfinity F,
      ∃! γ : Ga F ζ hζ hF U A i, γ.val*x ∈ D)
    (a : KPSmoothActualFlowData.GInfinity F)
    (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) (hb : b ∈ B F ζ hζ hF U A i) :
    ∃ δ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ,
      δ.val * m F ζ hζ (a,b) ∈ m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i) := by
  obtain ⟨γ,hγ,_⟩ := hDexact a
  obtain ⟨δ,hδ,he⟩ := γ.property
  let δ' : Gi F ζ hζ hF U A i := ⟨δ,hδ⟩
  obtain ⟨e,heq⟩ := actual_product_splitting F ζ hζ
  obtain ⟨⟨v,c⟩,hc⟩ := e.surjective (tilingLift F ζ hζ δ * m F ζ hζ (a,b))
  have hc' : m F ζ hζ (v,c) = tilingLift F ζ hζ δ * m F ζ hζ (a,b) :=
    (heq v c).symm.trans hc
  have hv := congrArg (KPSmoothLocalQuotientCharts.archProjection F ζ hζ) hc'
  rw [tiling_arch_m,map_mul,tiling_arch_m] at hv
  have hbase := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hc'
  rw [tiling_finite_m,map_mul,tilingLift_finite,tiling_finite_m] at hbase
  have hcb : c ∈ B F ζ hζ hF U A i :=
    tiling_preserve_base F ζ hζ U (A.representative i) b c δ' hb hbase
  refine ⟨tilingRational F ζ hζ δ, ⟨(v,c), ⟨?_,hcb⟩,hc'⟩⟩
  change tilingArch F ζ hζ δ = γ.val at he
  change v ∈ D
  change v = tilingArch F ζ hζ δ * a at hv
  rw [hv,he]
  exact hγ

theorem actual_component_partial_rational_tiling
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (P : SphericalTransport F ζ hζ) (i : Fin A.componentCount)
    (D : Set (KPSmoothActualFlowData.GInfinity F)) (hDm : MeasurableSet D)
    (hDexact : ∀ x : KPSmoothActualFlowData.GInfinity F,
      ∃! γ : Ga F ζ hζ hF U A i, γ.val * x ∈ D) :
    let S := m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)
    Pairwise (Disjoint on fun γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ =>
      γ • S) ∧
    (⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • S) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹'
        (P.projection U ⁻¹' C F ζ hζ hF U A i) := by
  let S := m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)
  change Pairwise (Disjoint on fun γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ =>
    γ • S) ∧ (⋃ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, γ • S) = _
  constructor
  · intro γ η hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyS,hye⟩ := Set.mem_smul_set.mp hx
    obtain ⟨z,hz,hze⟩ := Set.mem_smul_set.mp hy
    have he := hze.trans hye.symm
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hyS
    obtain ⟨⟨v,c⟩,⟨hv,hc⟩,rfl⟩ := hz
    obtain ⟨δ,rfl⟩ := tilingRational_surjective F ζ hζ γ
    obtain ⟨θ,rfl⟩ := tilingRational_surjective F ζ hζ η
    have hh : tilingLift F ζ hζ (θ⁻¹*δ) * m F ζ hζ (a,b) =
        m F ζ hζ (v,c) := by
      change tilingLift F ζ hζ θ * m F ζ hζ (v,c) =
        tilingLift F ζ hζ δ * m F ζ hζ (a,b) at he
      rw [map_mul,map_inv]
      rw [mul_assoc, ← he]
      group
    have hhf := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hh
    rw [map_mul,tilingLift_finite,tiling_finite_m,tiling_finite_m] at hhf
    have hδ : θ⁻¹*δ ∈ Gi F ζ hζ hF U A i :=
      tiling_overlap_primitive F ζ hζ U (A.representative i) b c _ hb hc hhf
    let α : Ga F ζ hζ hF U A i :=
      ⟨tilingArch F ζ hζ (θ⁻¹*δ), ⟨θ⁻¹*δ,hδ,rfl⟩⟩
    have hha := congrArg (KPSmoothLocalQuotientCharts.archProjection F ζ hζ) hh
    rw [map_mul,tiling_arch_m,tiling_arch_m] at hha
    have hα : α.val*a ∈ D := by
      change KPSmoothLocalQuotientCharts.archProjection F ζ hζ
        (tilingLift F ζ hζ (θ⁻¹*δ))*a ∈ D
      rw [hha]
      exact hv
    obtain ⟨ω,hω,huniq⟩ := hDexact a
    have hα1 : α = 1 := (huniq α hα).trans (huniq 1 (by simpa using ha)).symm
    have harch : tilingArch F ζ hζ (θ⁻¹*δ) = tilingArch F ζ hζ 1 := by
      simpa [α] using congrArg Subtype.val hα1
    have hr : θ⁻¹*δ = 1 := tilingArch_injective F ζ hζ harch
    have hδθ : δ = θ := by
      have hh' := congrArg (fun x => θ*x) hr
      simpa [mul_assoc] using hh'
    exact hne (congrArg (tilingRational F ζ hζ) hδθ)
  · ext x
    constructor
    · intro hx
      obtain ⟨γ,hγ⟩ := Set.mem_iUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hγ
      obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hy
      change P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (γ.val*m F ζ hζ (a,b))) ∈ C F ζ hζ hF U A i
      rw [tiling_quotient_invariant]
      exact tiling_projection_mem F ζ hζ U P (A.representative i) b a hb
    · intro hx
      obtain ⟨e,heq⟩ := actual_product_splitting F ζ hζ
      obtain ⟨⟨a,c⟩,hc⟩ := e.surjective x
      have he : m F ζ hζ (a,c) = x := (heq a c).symm.trans hc
      rw [← he] at hx ⊢
      obtain ⟨δ,u,hδ⟩ := tiling_projection_cover F ζ hζ U P (A.representative i) c a hx
      obtain ⟨⟨v,b⟩,hb⟩ := e.surjective
        (tilingLift F ζ hζ δ*m F ζ hζ (a,c))
      have hb' : m F ζ hζ (v,b) = tilingLift F ζ hζ δ*m F ζ hζ (a,c) :=
        (heq v b).symm.trans hb
      have hbase := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hb'
      rw [tiling_finite_m,map_mul,tilingLift_finite,tiling_finite_m] at hbase
      have hbB : b ∈ B F ζ hζ hF U A i :=
        (tiling_orbit_base F ζ hζ U (A.representative i) b).mpr ⟨u,hbase.trans hδ⟩
      obtain ⟨ρ,hρ⟩ := tiling_normalize F ζ hζ hF U A i D hDexact v b hbB
      rw [hb'] at hρ
      apply Set.mem_iUnion.mpr
      refine ⟨(ρ*tilingRational F ζ hζ δ)⁻¹, Set.mem_smul_set.mpr ?_⟩
      refine ⟨ρ.val*(tilingLift F ζ hζ δ*m F ζ hζ (a,c)), hρ, ?_⟩
      change (ρ.val * tilingLift F ζ hζ δ)⁻¹ *
        (ρ.val*(tilingLift F ζ hζ δ*m F ζ hζ (a,c))) = m F ζ hζ (a,c)
      group

end DedekindZetaZeroFree.KPActualComponentHaarSources

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ArithmeticComponents.HyperbolicQuotientVolume
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPActualComponentHaarSources

open KPMsFixedHaar

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 instance instBorelSpaceHyperbolicVolumeGInfinity : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩

end DedekindZetaZeroFree.KPActualComponentHaarSources

end

section

noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPActualComponentHaarSources

open KPMsFixedHaar

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def placeEquiv : NumberField.InfinitePlace F ≃ Fin (KPCuspLogShape.dimension F) where
  toFun w := Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}
    ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
  invFun := KPCusp.complexPlace F
  left_inv w := congrArg Subtype.val
    ((Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}).symm_apply_apply
      ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩)
  right_inv i := by
    change Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}
      ⟨KPCusp.complexPlace F i, _⟩ = i
    unfold KPCusp.complexPlace
    convert (Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}).apply_symm_apply i

 def archEquiv : KPSmoothActualFlowData.GInfinity F ≃ₜ*
    KPCompactStabilizerHaarSources.G (KPCuspLogShape.dimension F) where
  toMulEquiv :=
    { toFun g := fun i => g (KPCusp.complexPlace F i)
      invFun g := fun w => g (placeEquiv F ζ hζ w)
      left_inv g := by funext w; exact congrArg g ((placeEquiv F ζ hζ).left_inv w)
      right_inv g := by funext i; exact congrArg g ((placeEquiv F ζ hζ).right_inv i)
      map_mul' _ _ := rfl }
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun w => continuous_apply _

 lemma basepoint_eq (g : KPSmoothActualFlowData.GInfinity F) :
    archBasepoint F g = archEquiv F ζ hζ g •
      KPCompactStabilizerHaarSources.o (KPCuspLogShape.dimension F) := by
  funext i
  show KPArch.action (g (KPCusp.complexPlace F i)).out (0, 0) =
    (g (KPCusp.complexPlace F i)) • ((0, 0) : KPArch.H3)
  conv_rhs => rw [← Quotient.out_eq (g (KPCusp.complexPlace F i))]
  change KPArch.action (Quotient.out (g (KPCusp.complexPlace F i))) (0, 0) =
    Matrix.ProjGenLinGroup.mk (Quotient.out (g (KPCusp.complexPlace F i))) •
      ((0, 0) : KPArch.H3)
  rw [Matrix.ProjGenLinGroup.mk_smul KPArch.scalar_action]
  rfl

include ζ hζ in
 lemma basepoint_continuous : Continuous (archBasepoint F) := by
  have he : archBasepoint F = fun g => archEquiv F ζ hζ g •
      KPCompactStabilizerHaarSources.o (KPCuspLogShape.dimension F) := funext (basepoint_eq F ζ hζ)
  rw [he]
  exact (archEquiv F ζ hζ).continuous.smul continuous_const

private lemma arch_pushforward (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) :
    ∃ c : ℝ≥0, 0 < c ∧ Measure.map (archBasepoint F) R.archHaar =
      (c : ℝ≥0∞) • KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
  letI := R.arch_isHaar
  let e := archEquiv F ζ hζ
  letI : (Measure.map e R.archHaar).IsHaarMeasure := e.isHaarMeasure_map R.archHaar
  obtain ⟨c, hc, hmap⟩ := KPCompactStabilizerHaarSources.arch_haar_pushforward_hyperbolic
    (KPCuspLogShape.dimension F) (Measure.map e R.archHaar)
  refine ⟨c, hc, ?_⟩
  have hm : Measurable (fun g : KPCompactStabilizerHaarSources.G (KPCuspLogShape.dimension F) =>
      g • KPCompactStabilizerHaarSources.o (KPCuspLogShape.dimension F)) :=
    (continuous_id.smul continuous_const).measurable
  rw [Measure.map_map hm (show Measurable (fun g => e g) from e.continuous.measurable)] at hmap
  convert hmap using 1
  exact congrArg (fun f => Measure.map f R.archHaar) (funext (basepoint_eq F ζ hζ))

 def rationalArch : KPCuspArithmetic.PGL2 F →* KPSmoothActualFlowData.GInfinity F :=
  (KPSmoothLocalQuotientCharts.archProjection F ζ hζ).comp
    ((KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).comp (rationalEquiv F).toMonoidHom)

private lemma rationalArch_mk (m : Matrix.GeneralLinearGroup (Fin 2) F)
    (w : NumberField.InfinitePlace F) :
    rationalArch F ζ hζ (Matrix.ProjGenLinGroup.mk m) w =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map w.embedding m) := by
  have he : rationalEquiv F (Matrix.ProjGenLinGroup.mk m) =
      KPRationalAdelicSplitting.rationalPGLQuotient F m :=
    QuotientGroup.quotientMulEquivOfEq_mk _ m
  unfold rationalArch
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, he,
    KPRationalAdelicSplitting.rationalPGLHom_mk]
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (KPAdelicCoverRestrictedProduct.projection F ζ hζ
      (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ m))) = _
  rw [KPAdelicCoverRestrictedProduct.projection_rationalSection]
  have hmap : (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
      ((KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)).comp
        (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F))) = w.embedding := by
    ext x
    change NumberField.InfinitePlace.Completion.extensionEmbedding w
      (algebraMap F (NumberField.InfiniteAdeleRing F) x w) = _
    rw [NumberField.InfiniteAdeleRing.algebraMap_apply]
    simp
  change Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ m)) = _
  simp only [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  rw [RingHom.comp_assoc, hmap]

lemma rationalArch_injective : Function.Injective (rationalArch F ζ hζ) := by
  let lift : KPCuspArithmetic.PGL2 F →* KPSmoothLocalQuotientCharts.ActualCover F ζ hζ :=
    (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).comp (rationalEquiv F).toMonoidHom
  have hi : Function.Injective lift :=
    (KPRationalAdelicSplitting.rationalPGL_splitting F ζ hζ).1.comp (rationalEquiv F).injective
  intro x y hxy
  apply hi
  have hx : lift x ∈ ActualQuotient.rationalSubgroup F ζ hζ := ⟨rationalEquiv F x, rfl⟩
  have hy : lift y ∈ ActualQuotient.rationalSubgroup F ζ hζ := ⟨rationalEquiv F y, rfl⟩
  exact congrArg Subtype.val (ActualQuotient.actual_rational_arch_injective F ζ hζ
    (a₁ := ⟨lift x, hx⟩) (a₂ := ⟨lift y, hy⟩) hxy)

 lemma rationalArch_equivariant (γ : KPCuspArithmetic.PGL2 F)
    (g : KPSmoothActualFlowData.GInfinity F) :
    archBasepoint F (rationalArch F ζ hζ γ * g) = γ • archBasepoint F g := by
  obtain ⟨m, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  rw [basepoint_eq F ζ hζ, map_mul, mul_smul, ← basepoint_eq F ζ hζ]
  change _ = KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk m) (archBasepoint F g)
  rw [KPCuspSiegel.action_mk]
  funext i
  change rationalArch F ζ hζ (Matrix.ProjGenLinGroup.mk m) (KPCusp.complexPlace F i) •
    (archBasepoint F g i) = _
  rw [rationalArch_mk, Matrix.ProjGenLinGroup.mk_smul KPArch.scalar_action]
  rfl

 def subgroupEquiv (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount) : Gi F ζ hζ hF U A i ≃* Ga F ζ hζ hF U A i :=
  (Gi F ζ hζ hF U A i).equivMapOfInjective (rationalArch F ζ hζ)
    (rationalArch_injective F ζ hζ)

theorem arch_group_domain_quotient_volume
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (i : Fin A.componentCount)
    (D : Set (KPSmoothActualFlowData.GInfinity F))
    (hDm : MeasurableSet D)
    (hD : IsFundamentalDomain (Ga F ζ hζ hF U A i) D R.archHaar) :
    ∃ c : ℝ≥0, 0 < c ∧
      Measure.map (archBasepoint F) R.archHaar =
        (c : ℝ≥0∞) • KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) ∧
      Measure.map (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) ∘ archBasepoint F)
        (R.archHaar.restrict D) =
        (c : ℝ≥0∞) • KPFiniteCuspAtlas.quotientVolume F (Gi F ζ hζ hF U A i)
          (A.cuspAtlas i).fundamentalDomain := by
  obtain ⟨c, hc, hpush⟩ := arch_pushforward F ζ hζ R
  refine ⟨c, hc, hpush, ?_⟩
  let E := (A.cuspAtlas i).fundamentalDomain
  let D₀ := archBasepoint F ⁻¹' E
  have hb := (basepoint_continuous F ζ hζ).measurable
  have hE : MeasurableSet E := (A.cuspAtlas i).measurable_fundamentalDomain
  have hD₀m : MeasurableSet D₀ := hb hE
  have hqmp : Measure.QuasiMeasurePreserving (archBasepoint F) R.archHaar
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) :=
    ⟨hb.aemeasurable, by rw [hpush]; exact Measure.smul_absolutelyContinuous⟩
  have hD₀ : IsFundamentalDomain (Ga F ζ hζ hF U A i) D₀ R.archHaar := by
    exact (A.cuspAtlas i).isFundamentalDomain.preimage_of_equiv hqmp
      (subgroupEquiv F ζ hζ hF U A i).bijective
      (fun γ g => rationalArch_equivariant F ζ hζ γ g)
  have hp : Measurable (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i)) :=
    measurable_quotient_mk''
  have hcompare : Measure.map
      (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) ∘ archBasepoint F)
      (R.archHaar.restrict D) = Measure.map
      (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) ∘ archBasepoint F)
      (R.archHaar.restrict D₀) := by
    letI := R.arch_isHaar
    letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
    letI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
    letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
    letI : Countable (KPCuspArithmetic.PGL2 F) := Matrix.ProjGenLinGroup.mk_surjective.countable
    letI : Countable (Ga F ζ hζ hF U A i) := (subgroupEquiv F ζ hζ hF U A i).surjective.countable
    apply Measure.ext
    intro T hT
    rw [Measure.map_apply (hp.comp hb) hT, Measure.map_apply (hp.comp hb) hT,
      Measure.restrict_apply ((hp.comp hb) hT), Measure.restrict_apply ((hp.comp hb) hT)]
    apply hD.measure_set_eq hD₀ ((hp.comp hb) hT)
    intro γ
    ext g
    have he : (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) ∘ archBasepoint F)
        (γ • g) = (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) ∘ archBasepoint F) g := by
      let δ := (subgroupEquiv F ζ hζ hF U A i).symm γ
      change KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) (archBasepoint F (γ * g)) = _
      have hγ : (γ : KPSmoothActualFlowData.GInfinity F) = rationalArch F ζ hζ δ :=
        congrArg Subtype.val ((subgroupEquiv F ζ hζ hF U A i).apply_symm_apply γ).symm
      rw [hγ, rationalArch_equivariant]
      exact Quotient.sound ⟨δ, rfl⟩
    simpa only [Set.mem_preimage, he]
  rw [hcompare]
  rw [← Measure.map_map hp hb]
  change Measure.map _ (Measure.map (archBasepoint F) (R.archHaar.restrict (archBasepoint F ⁻¹' E))) = _
  rw [← Measure.restrict_map hb hE, hpush,
    Measure.restrict_smul, Measure.map_smul _ hp.aemeasurable]
  rfl

end DedekindZetaZeroFree.KPActualComponentHaarSources

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.TraceCovolumeHaarCancellation
section








namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

local instance finiteLevelCovolume_measurableSpace (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (FiniteAdeleRing (𝓞 F) F) := borel _

private theorem finiteLevelFieldSubgroup_integralFiniteAdeles
    (F : Type) [Field F] [NumberField F] :
    finiteLevelFieldSubgroup (integralFiniteAdeles F) = integerFieldSubgroup F := by
  ext lam
  rw [finiteLevelFieldSubgroup, AddSubgroup.mem_comap, integerFieldSubgroup,
    AddMonoidHom.mem_range]
  constructor
  · intro h
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) (K := F)
      lam ?_
    intro v
    have hv : ((algebraMap F (FiniteAdeleRing (𝓞 F) F) lam) v) ∈
        v.adicCompletionIntegers F := h v
    rw [FiniteAdeleRing.algebraMap_apply] at hv
    rw [← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hv
  · rintro ⟨a, rfl⟩ v
    have hv : ((algebraMap F (FiniteAdeleRing (𝓞 F) F) ((algebraMap (𝓞 F) F) a)) v) ∈
        v.adicCompletionIntegers F := by
      rw [FiniteAdeleRing.algebraMap_apply]
      exact IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem (𝓞 F) F v a
    exact hv

private theorem finiteLevelLattice_integralFiniteAdeles
    (F : Type) [Field F] [NumberField F] :
    finiteLevelLattice (integralFiniteAdeles F) = NumberField.mixedEmbedding.integerLattice F := by
  ext x
  rw [mem_finiteLevelLattice_iff, NumberField.mixedEmbedding.integerLattice, LinearMap.mem_range]
  constructor
  · rintro ⟨lam, hmem, rfl⟩
    have h2 : lam ∈ integerFieldSubgroup F := by
      rw [← finiteLevelFieldSubgroup_integralFiniteAdeles F]
      exact hmem
    rw [integerFieldSubgroup, AddMonoidHom.mem_range] at h2
    obtain ⟨a, ha⟩ := h2
    refine ⟨a, ?_⟩
    show NumberField.mixedEmbedding F (algebraMap (𝓞 F) F a) = NumberField.mixedEmbedding F lam
    rw [← ha]
    rfl
  · rintro ⟨a, ha⟩
    refine ⟨algebraMap (𝓞 F) F a, ?_, ha⟩
    show (algebraMap (𝓞 F) F) a ∈ finiteLevelFieldSubgroup (integralFiniteAdeles F)
    rw [finiteLevelFieldSubgroup_integralFiniteAdeles F, integerFieldSubgroup,
      AddMonoidHom.mem_range]
    exact ⟨a, rfl⟩

set_option linter.style.haveILetI false in

private lemma ZLattice.covolume_smul_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) :
    ZLattice.covolume L (ENNReal.ofReal c • μ) = c * ZLattice.covolume L μ := by
  have hc0 : (ENNReal.ofReal c) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hctop : (ENNReal.ofReal c) ≠ ⊤ := ENNReal.ofReal_ne_top
  haveI : (ENNReal.ofReal c • μ).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul μ hc0 hctop
  have hac : (ENNReal.ofReal c • μ).AbsolutelyContinuous μ := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro s _ hs
    rw [Measure.smul_apply, hs, smul_zero]
  let b := Module.Free.chooseBasis ℤ L
  have hfd : IsAddFundamentalDomain L (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) μ :=
    ZLattice.isAddFundamentalDomain b μ
  have hfd' : IsAddFundamentalDomain L (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ))
      (ENNReal.ofReal c • μ) := hfd.mono hac
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L _ hfd,
    ZLattice.covolume_eq_measure_fundamentalDomain L _ hfd',
    Measure.real_def, Measure.real_def, Measure.smul_apply]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]

lemma finiteLevelCovolume_index_mul_measure
    {A : Type*} [AddGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    (μ : Measure A) [μ.IsAddLeftInvariant]
    (K H : AddSubgroup A) (hHK : H ≤ K)
    (hK : MeasurableSet (K : Set A)) (hH : MeasurableSet (H : Set A))
    [Finite (K ⧸ H.comap K.subtype)] :
    (Nat.card (K ⧸ H.comap K.subtype) : ENNReal) * μ (H : Set A) =
      μ (K : Set A) := by
  let ν : Measure K := μ.comap K.subtype
  have he : MeasurableEmbedding (K.subtype : K → A) :=
    MeasurableEmbedding.subtype_coe hK
  letI : MeasurableAdd K := ⟨fun k => (measurable_subtype_coe.const_add (k : A)).subtype_mk,
    fun k => (measurable_subtype_coe.add_const (k : A)).subtype_mk⟩
  letI : ν.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap μ he
  let U := H.comap K.subtype
  letI : U.FiniteIndex := ⟨by change Nat.card (K ⧸ U) ≠ 0; exact Nat.card_pos.ne'⟩
  have hu : MeasurableSet (U : Set K) := hH.preimage measurable_subtype_coe
  have hmass := U.index_mul_measure hu ν
  have hHU : K.subtype '' (U : Set K) = H := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hHK hx⟩, hx, rfl⟩
  have hrange : Set.range (K.subtype : K → A) = K := Subtype.range_coe
  simpa only [AddSubgroup.index, ν, he.comap_apply μ, hHU,
    Set.image_univ, hrange] using hmass

theorem integralFiniteLevel_trace_covolume
    (F : Type) [Field F] [NumberField F] :
    ZLattice.covolume (finiteLevelLattice (integralFiniteAdeles F))
      (ENNReal.ofReal (PoissonArch.haarScalar F) • volume) =
        Real.sqrt |(NumberField.discr F : ℝ)| := by
  rw [finiteLevelLattice_integralFiniteAdeles F]
  rw [PoissonArch.haarScalar]
  rw [ZLattice.covolume_smul_ofReal _ volume (by positivity)]
  rw [NumberField.mixedEmbedding.covolume_integerLattice F]
  have h2 : (2:ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
      ((2:ℝ)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces F = 1 := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, h2, one_mul]

private lemma integral_isCompact (F : Type) [Field F] [NumberField F] :
    IsCompact (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  convert KPAdelicTopology.integralAdeles_isCompact F using 1 <;> rfl
private lemma integral_isOpen (F : Type) [Field F] [NumberField F] :
    IsOpen (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  convert KPAdelicTopology.integralAdeles_isOpen F using 1 <;> rfl
private lemma scaled_topology (F : Type) [Field F] [NumberField F] (a : ℕ) (ha : 0 < a) :
    IsCompact (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) : Set (FiniteAdeleRing (𝓞 F) F)) ∧
    IsOpen (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) : Set (FiniteAdeleRing (𝓞 F) F)) := by
  let u : (FiniteAdeleRing (𝓞 F) F)ˣ := Units.map (algebraMap F (FiniteAdeleRing (𝓞 F) F)).toMonoidHom
    (Units.mk0 (a : F) (by exact_mod_cast ha.ne'))
  let e := ContinuousAddEquiv.mulLeft u
  have he : ⇑e = ⇑(integerScaleHom (a : ℤ) : FiniteAdeleRing (𝓞 F) F →+ _) := by
    ext x
    simp [e, u, integerScaleHom, zsmul_eq_mul]
  have hs : (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) : Set (FiniteAdeleRing (𝓞 F) F)) =
      e '' (integralFiniteAdeles F : Set _) := by
    rw [he]; rfl
  rw [hs]
  exact ⟨(integral_isCompact F).image e.continuous, e.toHomeomorph.isOpenMap _ (integral_isOpen F)⟩

private lemma mixed_covolume_ratio (F : Type) [Field F] [NumberField F]
    (L₁ L₂ : Submodule ℤ (mixedEmbedding.mixedSpace F))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (h : L₁ ≤ L₂) :
    ZLattice.covolume L₁ volume / ZLattice.covolume L₂ volume =
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
  let e := mixedEmbedding.euclidean.toMixed F
  have hr := ZLattice.covolume_div_covolume_eq_relIndex'
    (ZLattice.comap ℝ L₁ e.toLinearMap) (ZLattice.comap ℝ L₂ e.toLinearMap)
    (fun _ hx => h hx)
  rw [ZLattice.covolume_comap L₁ volume volume (mixedEmbedding.euclidean.volumePreserving_toMixed F),
    ZLattice.covolume_comap L₂ volume volume (mixedEmbedding.euclidean.volumePreserving_toMixed F),
    ZLattice.comap_toAddSubgroup, ZLattice.comap_toAddSubgroup,
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective e.surjective] at hr
  exact hr

private lemma lattice_map (F : Type) [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) :
    (finiteLevelLattice K).toAddSubgroup =
      (finiteLevelFieldSubgroup K).map (mixedEmbedding F).toAddMonoidHom := by
  rfl
private lemma lattice_monotone (F : Type) [Field F] [NumberField F]
    {K H : AddSubgroup (FiniteAdeleRing (𝓞 F) F)} (h : H ≤ K) :
    finiteLevelLattice H ≤ finiteLevelLattice K := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_finiteLevelLattice_iff H x).mp hx
  exact (mem_finiteLevelLattice_iff K _).mpr ⟨y, h hy, rfl⟩
private lemma lattice_relIndex (F : Type) [Field F] [NumberField F]
    (K H : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) :
    (finiteLevelLattice H).toAddSubgroup.relIndex (finiteLevelLattice K).toAddSubgroup =
      (finiteLevelFieldSubgroup H).relIndex (finiteLevelFieldSubgroup K) := by
  rw [lattice_map, lattice_map]
  exact AddSubgroup.relIndex_map_map_of_injective _ _ (mixedEmbedding F).injective

private lemma scaled_field (F : Type) [Field F] [NumberField F] (a : ℕ) (ha : 0 < a) :
    finiteLevelFieldSubgroup (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)) =
      integerScaledSubgroup (a : ℤ) (integerFieldSubgroup F) := by
  ext x
  exact FiniteLevelHelpers.scaled_integral_diagonal_iff a ha x

private lemma relIndex_eq_quotient_card (F : Type) [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (a : ℕ) (ha : 0 < a)
    (hK : integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ≤ K) :
    (finiteLevelFieldSubgroup (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F))).relIndex
      (finiteLevelFieldSubgroup K) =
      (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)).relIndex K := by
  let U := integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)
  have hFld : finiteLevelFieldSubgroup U = integerScaledSubgroup (a : ℤ) (integerFieldSubgroup F) :=
    scaled_field F a ha
  have h := finiteLevel_quotient_comparison K hcompact hopen a ha hK
  dsimp only at h
  rcases h with ⟨hfin₁, hfin₂, ⟨e, he⟩⟩
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card,
    AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  rw [hFld]
  exact Nat.card_congr e.toEquiv

private lemma comparison_finite (F : Type) [Field F] [NumberField F]
    (μ : Measure (FiniteAdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (a : ℕ) (ha : 0 < a)
    (hK : integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ≤ K) :
    (((integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)).relIndex K : ℕ) : ℝ) *
      μ.real (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) : Set _) =
      μ.real (K : Set _) := by
  let U := integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)
  have hfin := (finiteLevel_quotient_comparison K hcompact hopen a ha hK).2.1
  letI : Finite (K ⧸ U.comap K.subtype) := hfin
  have hu : MeasurableSet (U : Set (FiniteAdeleRing (𝓞 F) F)) :=
    (scaled_topology F a ha).2.measurableSet
  have hk : MeasurableSet (K : Set (FiniteAdeleRing (𝓞 F) F)) := hopen.measurableSet
  have hm := finiteLevelCovolume_index_mul_measure μ K U hK hk hu
  change ((U.relIndex K : ℕ) : ENNReal) * μ (U : Set _) = μ (K : Set _) at hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.real_def, U] using
    congrArg ENNReal.toReal hm

private lemma comparison_arch (F : Type) [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (a : ℕ) (ha : 0 < a)
    (hK : integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ≤ K) :
    ZLattice.covolume (finiteLevelLattice (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F))) volume =
      (((integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)).relIndex K : ℕ) : ℝ) *
        ZLattice.covolume (finiteLevelLattice K) volume := by
  let U := integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)
  letI : DiscreteTopology (finiteLevelLattice K) := finiteLevelLattice_discrete K hcompact hopen
  letI : IsZLattice ℝ (finiteLevelLattice K) :=
    (finiteLevelLattice_full_rank K hcompact hopen).1
  have hU := scaled_topology F a ha
  letI : DiscreteTopology (finiteLevelLattice U) := finiteLevelLattice_discrete U hU.1 hU.2
  letI : IsZLattice ℝ (finiteLevelLattice U) :=
    (finiteLevelLattice_full_rank U hU.1 hU.2).1
  have hr := mixed_covolume_ratio F (finiteLevelLattice U) (finiteLevelLattice K)
    (lattice_monotone F hK)
  rw [lattice_relIndex F K U, relIndex_eq_quotient_card F K hcompact hopen a ha hK] at hr
  exact (div_eq_iff (ZLattice.covolume_pos (finiteLevelLattice K) volume).ne').mp hr

private lemma cancellation_volume (F : Type) [Field F] [NumberField F]
    (μ : Measure (FiniteAdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ZLattice.covolume (finiteLevelLattice K) volume * μ.real (K : Set _) =
      ZLattice.covolume (finiteLevelLattice (integralFiniteAdeles F)) volume *
        μ.real (integralFiniteAdeles F : Set _) := by
  obtain ⟨a, b, ha, hb, hK, _⟩ := finiteLevel_integer_bounds K hcompact hopen
  have hO : integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ≤ integralFiniteAdeles F := by
    rintro x ⟨y, hy, rfl⟩
    exact (integralFiniteAdeles F).zsmul_mem hy _
  have hacK := comparison_arch F K hcompact hopen a ha hK
  have hacO := comparison_arch F (integralFiniteAdeles F) (integral_isCompact F) (integral_isOpen F) a ha hO
  have hmK := comparison_finite F μ K hcompact hopen a ha hK
  have hmO := comparison_finite F μ (integralFiniteAdeles F) (integral_isCompact F) (integral_isOpen F) a ha hO
  rw [← hmK, ← hmO]
  calc
    _ = (((integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)).relIndex K : ℝ) *
        ZLattice.covolume (finiteLevelLattice K) volume) *
        μ.real (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) : Set _) := by ring
    _ = _ := by rw [← hacK, hacO]; ring

theorem finiteLevel_covolume_mul_finiteHaar (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure]
    (hnorm : μf (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) =
      ENNReal.ofReal (1 / Real.sqrt |(NumberField.discr F : ℝ)|))
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ZLattice.covolume (finiteLevelLattice K)
      (ENNReal.ofReal (PoissonArch.haarScalar F) • volume) *
      μf.real (K : Set (FiniteAdeleRing (𝓞 F) F)) = 1 := by
  letI : DiscreteTopology (finiteLevelLattice K) := finiteLevelLattice_discrete K hcompact hopen
  letI : IsZLattice ℝ (finiteLevelLattice K) :=
    (finiteLevelLattice_full_rank K hcompact hopen).1
  letI : DiscreteTopology (finiteLevelLattice (integralFiniteAdeles F)) :=
    finiteLevelLattice_discrete _ (integral_isCompact F) (integral_isOpen F)
  letI : IsZLattice ℝ (finiteLevelLattice (integralFiniteAdeles F)) :=
    (finiteLevelLattice_full_rank _ (integral_isCompact F) (integral_isOpen F)).1
  have hunit : (0 : ℝ) < Real.sqrt |(NumberField.discr F : ℝ)| := by
    apply Real.sqrt_pos.2
    exact abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  calc
    _ = PoissonArch.haarScalar F *
        (ZLattice.covolume (finiteLevelLattice K) volume * μf.real (K : Set _)) := by
      rw [ZLattice.covolume_smul_ofReal _ volume (PoissonArch.haarScalar_pos F)]
      ring
    _ = PoissonArch.haarScalar F *
        (ZLattice.covolume (finiteLevelLattice (integralFiniteAdeles F)) volume *
          μf.real (integralFiniteAdeles F : Set _)) := by
      rw [cancellation_volume F μf K hcompact hopen]
    _ = Real.sqrt |(NumberField.discr F : ℝ)| *
          μf.real (integralFiniteAdeles F : Set _) := by
      rw [← mul_assoc, ← ZLattice.covolume_smul_ofReal _ volume (PoissonArch.haarScalar_pos F),
        integralFiniteLevel_trace_covolume F]
    _ = 1 := by
      rw [Measure.real_def, hnorm, ENNReal.toReal_ofReal (by positivity)]
      field_simp

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.AdditiveFundamentalDomainMeasure
section







namespace DedekindZetaZeroFree.QuotientProbability
noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

local instance quotientProbability_finiteMeasurable (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (FiniteAdeleRing (𝓞 F) F) := borel _
local instance quotientProbability_adeleMeasurable (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (AdeleRing (𝓞 F) F) := borel _
local instance quotientProbability_quotientMeasurable (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := borel _

def finiteLevelInfiniteHaar (F : Type) [Field F] [NumberField F] :
    Measure (mixedEmbedding.mixedSpace F) :=
  ENNReal.ofReal (PoissonArch.haarScalar F) • volume

def additiveProductHaar (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) : Measure (AdeleRing (𝓞 F) F) :=
  Measure.map
    (fun x : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F =>
      (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1, x.2) :
        AdeleRing (𝓞 F) F))
    ((finiteLevelInfiniteHaar F).prod μf)

def additiveQuotientMeasureFromDomain (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) (Ω : Set (AdeleRing (𝓞 F) F)) :
    Measure (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  Measure.map (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F))
    ((additiveProductHaar F μf).restrict Ω)

def finiteLevelProductDomain {F : Type} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (D : Set (mixedEmbedding.mixedSpace F)) : Set (AdeleRing (𝓞 F) F) :=
  {a | InfiniteAdeleRing.ringEquiv_mixedSpace F a.1 ∈ D ∧ a.2 ∈ K}

end
end DedekindZetaZeroFree.QuotientProbability

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdditiveAdelicQuotientDomains
section






section

namespace DedekindZetaZeroFree.QuotientProbability
noncomputable section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory NumberField.InfinitePlace

local instance tilingInfiniteMeasurable (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (InfiniteAdeleRing F) := borel _

attribute [local instance] quotientProbability_finiteMeasurable
  quotientProbability_adeleMeasurable quotientProbability_quotientMeasurable

 def tilingMixedHomeo (F : Type) [Field F] [NumberField F] :
    InfiniteAdeleRing F ≃ₜ mixedEmbedding.mixedSpace F :=
  (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace F => IsReal v)
    (fun v => v.Completion)).trans
    ((Homeomorph.prodCongr
      (Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph))
      ((Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (not_isReal_iff_isComplex.mp v.2)).toHomeomorph)).trans
        (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
          (Equiv.subtypeEquivRight (fun _ => not_isReal_iff_isComplex))))))

 def tilingEquiv (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F ≃ᵐ AdeleRing (𝓞 F) F :=
  let e : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F ≃ₜ AdeleRing (𝓞 F) F :=
    (tilingMixedHomeo F).symm.prodCongr (Homeomorph.refl _)
  e.toMeasurableEquiv

private theorem tilingEquiv_apply (F : Type) [Field F] [NumberField F]
    (x : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F) :
    tilingEquiv F x = ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1, x.2) := rfl

private theorem tilingEquiv_measure (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) :
    MeasurePreserving (tilingEquiv F) ((finiteLevelInfiniteHaar F).prod μf)
      (additiveProductHaar F μf) := ⟨(tilingEquiv F).measurable, rfl⟩

private theorem tilingEquiv_add (F : Type) [Field F] [NumberField F]
    (x y : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F) :
    tilingEquiv F (x + y) = tilingEquiv F x + tilingEquiv F y := by
  simp only [tilingEquiv_apply, Prod.fst_add, Prod.snd_add, map_add]
  rfl

theorem product_domain_tiles
    {F : Type} [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (D : Set (mixedEmbedding.mixedSpace F)) (hDmeas : MeasurableSet D)
    (hD : IsAddFundamentalDomain (finiteLevelLattice K).toAddSubgroup.op D
      (finiteLevelInfiniteHaar F)) :
    MeasurableSet (finiteLevelProductDomain K D) ∧
      IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op
        (finiteLevelProductDomain K D) (additiveProductHaar F μf) := by
  classical
  open scoped Pointwise in
  haveI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let E := mixedEmbedding.mixedSpace F
  let A := AdeleRing (𝓞 F) F
  let e := tilingEquiv F
  let ν := (finiteLevelInfiniteHaar F).prod μf
  haveI : (finiteLevelInfiniteHaar F).IsAddRightInvariant := by
    unfold finiteLevelInfiniteHaar
    infer_instance
  haveI : SFinite (finiteLevelInfiniteHaar F) := by
    unfold finiteLevelInfiniteHaar
    infer_instance
  have he := tilingEquiv_measure F μf
  have hes := (MeasurePreserving.symm e he)
  have hΩ : MeasurableSet (finiteLevelProductDomain K D) := by
    have hpre : finiteLevelProductDomain K D = e.symm ⁻¹' (D ×ˢ (K : Set _)) := by rfl
    rw [hpre]
    exact e.symm.measurable (hDmeas.prod hopen.measurableSet)
  refine ⟨hΩ, IsAddFundamentalDomain.mk'' hΩ.nullMeasurableSet ?_ ?_ ?_⟩
  · have hall : ∀ᵐ x ∂finiteLevelInfiniteHaar F, ∀ r : F,
        ∃ l : (finiteLevelLattice K).toAddSubgroup.op,
          l +ᵥ (x - mixedEmbedding F r) ∈ D := by
      apply ae_all_iff.mpr
      intro r
      exact (measurePreserving_add_right (finiteLevelInfiniteHaar F)
        (-mixedEmbedding F r)).quasiMeasurePreserving.ae hD.ae_covers
    have hprod := (Measure.quasiMeasurePreserving_fst (μ := finiteLevelInfiniteHaar F)
      (ν := μf)).ae hall
    apply e.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hprod] with x hx
    obtain ⟨r, k, hr⟩ := finiteAdele_strongApprox F K hopen hcompact x.2
    obtain ⟨l, hl⟩ := hx r
    obtain ⟨t, htK, ht⟩ := (mem_finiteLevelLattice_iff K _).mp l.property
    refine ⟨⟨AddOpposite.op (algebraMap F A (t - r)), ?_⟩, ?_⟩
    · exact ⟨t - r, rfl⟩
    · change InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((e x).1 + (algebraMap F A (t - r)).1) ∈ D ∧
        (e x).2 + (algebraMap F A (t - r)).2 ∈ K
      constructor
      · change x.1 - mixedEmbedding F r + (AddOpposite.unop l : E) ∈ D at hl
        change InfiniteAdeleRing.ringEquiv_mixedSpace F
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1 +
            algebraMap F (InfiniteAdeleRing F) (t - r)) ∈ D
        rw [map_add, RingEquiv.apply_symm_apply,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, map_sub, ht]
        simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hl
      · change x.2 + algebraMap F (FiniteAdeleRing (𝓞 F) F) (t - r) ∈ K
        rw [hr, map_sub]
        convert K.add_mem k.property htK using 1 <;> abel
  · intro g hg
    obtain ⟨r, hr⟩ := g.property
    have hr0 : r ≠ 0 := by
      intro hz
      apply hg
      apply Subtype.ext
      change (g : Aᵃᵒᵖ) = 0
      apply AddOpposite.unop_injective
      simpa only [hz, map_zero, AddOpposite.unop_zero] using hr.symm
    by_cases hrK : algebraMap F (FiniteAdeleRing (𝓞 F) F) r ∈ K
    · let l : (finiteLevelLattice K).toAddSubgroup.op :=
        ⟨AddOpposite.op (mixedEmbedding F r),
          (mem_finiteLevelLattice_iff K _).mpr ⟨r, hrK, rfl⟩⟩
      have hl0 : l ≠ 0 := by
        intro hl
        apply hr0
        apply mixedEmbedding_injective
        have hh := congrArg (fun z : (finiteLevelLattice K).toAddSubgroup.op =>
          AddOpposite.unop z.val) hl
        change mixedEmbedding F r = 0 at hh
        simpa only [map_zero] using hh
      have hd : AEDisjoint (finiteLevelInfiniteHaar F) (l +ᵥ D) D := by
        simpa only [Function.onFun, zero_vadd] using hD.aedisjoint hl0
      have hn : ∀ᵐ x ∂finiteLevelInfiniteHaar F, x ∉ (l +ᵥ D) ∩ D := by
        simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hd.eq
      have hp := (Measure.quasiMeasurePreserving_fst (μ := finiteLevelInfiniteHaar F)
        (ν := μf)).ae hn
      suffices hnΩ : ∀ᵐ a ∂additiveProductHaar F μf,
          a ∉ (g +ᵥ finiteLevelProductDomain K D) ∩ finiteLevelProductDomain K D by
        simpa only [AEDisjoint, ae_iff, not_not, Set.setOf_mem_eq] using hnΩ
      apply e.measurableEmbedding.ae_map_iff.mpr
      filter_upwards [hp] with x hx
      intro hh
      obtain ⟨y, hy, hye⟩ := hh.1
      apply hx
      constructor
      · refine ⟨InfiniteAdeleRing.ringEquiv_mixedSpace F y.1, hy.1, ?_⟩
        have heq := congrArg (fun a : A => InfiniteAdeleRing.ringEquiv_mixedSpace F a.1) hye
        change InfiniteAdeleRing.ringEquiv_mixedSpace F
          (y.1 + (AddOpposite.unop g.val).1) =
          InfiniteAdeleRing.ringEquiv_mixedSpace F (e x).1 at heq
        rw [← hr] at heq
        change InfiniteAdeleRing.ringEquiv_mixedSpace F
          (y.1 + algebraMap F (InfiniteAdeleRing F) r) =
          InfiniteAdeleRing.ringEquiv_mixedSpace F
            ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1) at heq
        rw [RingEquiv.apply_symm_apply] at heq
        change InfiniteAdeleRing.ringEquiv_mixedSpace F y.1 + mixedEmbedding F r = x.1
        simpa only [map_add, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp] using heq
      · simpa only [e, tilingEquiv_apply, RingEquiv.apply_symm_apply] using hh.2.1
    · apply Disjoint.aedisjoint
      apply Set.disjoint_left.mpr
      intro a ha hb
      obtain ⟨y, hy, hya⟩ := ha
      apply hrK
      have heq := congrArg (fun a : A => a.2) hya
      change y.2 + (AddOpposite.unop g.val).2 = a.2 at heq
      rw [← hr] at heq
      change y.2 + algebraMap F (FiniteAdeleRing (𝓞 F) F) r = a.2 at heq
      have hm := K.sub_mem hb.2 hy.2
      rw [← heq, add_sub_cancel_left] at hm
      exact hm
  · intro g
    have hm := measurePreserving_add_right ν (e.symm (AddOpposite.unop g))
    have hc := he.comp (hm.comp hes)
    convert hc.quasiMeasurePreserving using 1
    funext x
    change x + AddOpposite.unop g = e (e.symm x + e.symm (AddOpposite.unop g))
    rw [tilingEquiv_add, e.apply_symm_apply, e.apply_symm_apply]

end
end DedekindZetaZeroFree.QuotientProbability

end

section

namespace DedekindZetaZeroFree.QuotientProbability
noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory
attribute [local instance] quotientProbability_finiteMeasurable
  quotientProbability_adeleMeasurable quotientProbability_quotientMeasurable

set_option backward.isDefEq.respectTransparency false in
 def archEquiv (F : Type) [Field F] [NumberField F] :
    InfiniteAdeleRing F ≃ₜ+ mixedEmbedding.mixedSpace F where
  toAddEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toAddEquiv
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  continuous_invFun := by
    apply continuous_pi
    intro v
    by_cases hv : v.IsReal
    · have he (x : mixedEmbedding.mixedSpace F) :
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x v =
            (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm (x.1 ⟨v,hv⟩) := by
        apply (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).injective
        have hh := congrArg (fun y : mixedEmbedding.mixedSpace F => y.1 ⟨v,hv⟩)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x)
        rw [IsometryEquiv.apply_symm_apply]
        exact hh
      convert (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous.comp
        ((continuous_apply (⟨v,hv⟩ : {w : InfinitePlace F // w.IsReal})).comp
          (continuous_fst : Continuous (Prod.fst : mixedEmbedding.mixedSpace F → _))) using 1
      funext x
      exact he x
    · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      have he (x : mixedEmbedding.mixedSpace F) :
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x v =
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm (x.2 ⟨v,hv'⟩) := by
        apply (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').injective
        have hh := congrArg (fun y : mixedEmbedding.mixedSpace F => y.2 ⟨v,hv'⟩)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x)
        rw [IsometryEquiv.apply_symm_apply]
        exact hh
      convert (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm.continuous.comp
        ((continuous_apply (⟨v,hv'⟩ : {w : InfinitePlace F // w.IsComplex})).comp
          (continuous_snd : Continuous (Prod.snd : mixedEmbedding.mixedSpace F → _))) using 1
      funext x
      exact he x

private theorem product_haar (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure] :
    (additiveProductHaar F μf).IsAddHaarMeasure := by
  letI : (finiteLevelInfiniteHaar F).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume (ENNReal.ofReal_ne_zero_iff.mpr
      (PoissonArch.haarScalar_pos F)) ENNReal.ofReal_ne_top
  let e : (mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F) ≃ₜ+
      AdeleRing (𝓞 F) F :=
    { toAddEquiv := (archEquiv F).symm.toAddEquiv.prodCongr (AddEquiv.refl _)
      continuous_toFun := (archEquiv F).symm.continuous.prodMap continuous_id
      continuous_invFun := (archEquiv F).continuous.prodMap continuous_id }
  letI : SigmaFinite μf := inferInstance
  letI : SigmaFinite (finiteLevelInfiniteHaar F) := inferInstance
  change (Measure.map e ((finiteLevelInfiniteHaar F).prod μf)).IsAddHaarMeasure
  exact e.isAddHaarMeasure_map _

private theorem abstract_haar {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    [PolishSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (Γ : AddSubgroup G) [Countable Γ] [CompactSpace (G ⧸ Γ)] [T2Space (G ⧸ Γ)]
    [mQ : MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (ν : Measure G) [ν.IsAddHaarMeasure]
    (Ω : Set G) (hΩ : IsAddFundamentalDomain Γ.op Ω ν) :
    (Measure.map (QuotientAddGroup.mk' Γ) (ν.restrict Ω)).IsAddHaarMeasure ∧
    ∀ Ω' : Set G, MeasurableSet Ω' → IsAddFundamentalDomain Γ.op Ω' ν →
      Measure.map (QuotientAddGroup.mk' Γ) (ν.restrict Ω) =
      Measure.map (QuotientAddGroup.mk' Γ) (ν.restrict Ω') := by
  have hm : mQ = (QuotientAddGroup.measurableSpace Γ) := by
    exact (BorelSpace.measurable_eq (α := G ⧸ Γ)).trans
      (@BorelSpace.measurable_eq _ _ (QuotientAddGroup.measurableSpace Γ)
        (AddCosetSpace.borelSpace (G := G))).symm
  cases hm
  letI : BorelSpace (G ⧸ Γ) := AddCosetSpace.borelSpace
  letI : HasAddFundamentalDomain Γ.op G ν := ⟨Ω, hΩ⟩
  let μ : Measure (G ⧸ Γ) := Measure.map (QuotientAddGroup.mk' Γ) (ν.restrict Ω)
  letI : AddQuotientMeasureEqMeasurePreimage ν μ :=
    hΩ.addQuotientMeasureEqMeasurePreimage rfl
  letI : μ.IsAddLeftInvariant :=
    AddQuotientMeasureEqMeasurePreimage.addInvariantMeasure_quotient ν
  letI : SigmaFinite μ := AddQuotientMeasureEqMeasurePreimage.sigmaFiniteQuotient (ν := ν) μ
  have hscalar := Measure.addHaarMeasure_unique μ (⊤ : TopologicalSpace.PositiveCompacts (G ⧸ Γ))
  have hpos : μ Set.univ ≠ 0 := by
    dsimp [μ]
    rw [Measure.map_apply QuotientAddGroup.continuous_mk.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    apply hΩ.measure_ne_zero
    intro hν
    have hp := Measure.IsOpenPosMeasure.open_pos (μ := ν) Set.univ isOpen_univ Set.univ_nonempty
    simpa [hν] using hp
  have hfin : μ Set.univ ≠ ⊤ := by
    intro ht
    obtain ⟨n, hn⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := μ) Set.univ).mpr
      (bot_lt_iff_ne_bot.mpr hpos)
    have hnfin : μ (Set.univ ∩ spanningSets μ n) < ⊤ := by
      simpa using measure_spanningSets_lt_top μ n
    have hz := congrArg (fun m : Measure (G ⧸ Γ) => m (Set.univ ∩ spanningSets μ n)) hscalar
    simp only [TopologicalSpace.PositiveCompacts.coe_top, ht, Measure.smul_apply,
      smul_eq_mul] at hz
    have hnotzero : Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (G ⧸ Γ))
        (Set.univ ∩ spanningSets μ n) ≠ 0 := by
      intro hh
      rw [hh, mul_zero] at hz
      exact (ne_of_gt hn) hz
    rw [ENNReal.top_mul hnotzero] at hz
    exact hnfin.ne hz
  have hhaar : μ.IsAddHaarMeasure := by
    rw [hscalar]
    apply Measure.IsAddHaarMeasure.smul
    · simpa only [TopologicalSpace.PositiveCompacts.coe_top] using hpos
    · simpa only [TopologicalSpace.PositiveCompacts.coe_top] using hfin
  refine ⟨hhaar, ?_⟩
  intro Ω' _ hΩ'
  exact hΩ.addQuotientMeasure_eq ν hΩ'

theorem quotient_haar_and_domain_independence
    (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure]
    (Ω : Set (AdeleRing (𝓞 F) F)) (hΩmeas : MeasurableSet Ω)
    (hΩ : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op Ω
      (additiveProductHaar F μf)) :
    (additiveQuotientMeasureFromDomain F μf Ω).IsAddHaarMeasure ∧
      ∀ Ω' : Set (AdeleRing (𝓞 F) F), MeasurableSet Ω' →
        IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op Ω'
          (additiveProductHaar F μf) →
        additiveQuotientMeasureFromDomain F μf Ω =
          additiveQuotientMeasureFromDomain F μf Ω' := by
  letI : (additiveProductHaar F μf).IsAddHaarMeasure := product_haar F μf
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (AdeleRing.principalSubgroup (𝓞 F) F) := by
    have hs : Function.Surjective (fun x : F =>
        (⟨algebraMap F (AdeleRing (𝓞 F) F) x, ⟨x, rfl⟩⟩ :
          AdeleRing.principalSubgroup (𝓞 F) F)) := by
      rintro ⟨a, x, rfl⟩
      exact ⟨x,rfl⟩
    exact hs.countable
  letI := (additiveAdeleQuotient_compactHausdorff F).1
  letI := (additiveAdeleQuotient_compactHausdorff F).2
  letI : BorelSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := ⟨rfl⟩
  letI : PolishSpace (AdeleRing (𝓞 F) F) := by
    letI := IsTopologicalAddGroup.rightUniformSpace (AdeleRing (𝓞 F) F)
    letI := isUniformAddGroup_of_addCommGroup (G := AdeleRing (𝓞 F) F)
    letI := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace (AdeleRing (𝓞 F) F)
    letI := IsUniformAddGroup.uniformity_countably_generated (α := AdeleRing (𝓞 F) F)
    infer_instance
  letI : HasAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op
      (AdeleRing (𝓞 F) F) (additiveProductHaar F μf) := ⟨Ω, hΩ⟩
  have hMeas : (quotientProbability_quotientMeasurable F) =
      (Quotient.instMeasurableSpace : MeasurableSpace
        (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)) := by
    exact (@BorelSpace.measurable_eq _ _ (Quotient.instMeasurableSpace)
      (AddCosetSpace.borelSpace (G := AdeleRing (𝓞 F) F))).symm
  unfold additiveQuotientMeasureFromDomain
  exact
    abstract_haar (AdeleRing.principalSubgroup (𝓞 F) F) (additiveProductHaar F μf) Ω hΩ

end
end DedekindZetaZeroFree.QuotientProbability

end

section

namespace DedekindZetaZeroFree.QuotientProbability
noncomputable section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory
attribute [local instance] quotientProbability_finiteMeasurable
  quotientProbability_adeleMeasurable quotientProbability_quotientMeasurable

private lemma fd_op {A : Type*} [AddCommGroup A] [MeasurableSpace A] (L : AddSubgroup A)
    (D : Set A) (μ : Measure A) (h : IsAddFundamentalDomain L D μ) :
    IsAddFundamentalDomain L.op D μ := by
  have hv (g : L.op) (x : A) : g +ᵥ x = (L.equivOp.symm g) +ᵥ x := by
    change x + AddOpposite.unop g.val = AddOpposite.unop g.val + x
    exact add_comm _ _
  refine ⟨h.nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [h.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    refine ⟨L.equivOp g, ?_⟩
    simpa only [hv, Equiv.symm_apply_apply] using hg
  · intro a b hab
    have hh := h.aedisjoint (show L.equivOp.symm a ≠ L.equivOp.symm b from
      fun he => hab (L.equivOp.symm.injective he))
    simpa only [← Set.image_vadd, hv] using hh

theorem real_domain_exists
    {F : Type} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ∃ D : Set (mixedEmbedding.mixedSpace F), MeasurableSet D ∧
      IsAddFundamentalDomain (finiteLevelLattice K).toAddSubgroup.op D
        (finiteLevelInfiniteHaar F) := by
  letI := finiteLevelLattice_discrete K hcompact hopen
  letI := (finiteLevelLattice_full_rank K hcompact hopen).1
  let b := Module.Free.chooseBasis ℤ (finiteLevelLattice K)
  refine ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ),
    ZSpan.fundamentalDomain_measurableSet _, ?_⟩
  exact fd_op _ _ _ (ZLattice.isAddFundamentalDomain b (finiteLevelInfiniteHaar F))

end
end DedekindZetaZeroFree.QuotientProbability

end

section

namespace DedekindZetaZeroFree.QuotientProbability
noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory
open NumberField.InfinitePlace
set_option allowUnsafeReducibility true in
attribute [local reducible] AdeleRing
attribute [local instance] quotientProbability_finiteMeasurable
  quotientProbability_adeleMeasurable quotientProbability_quotientMeasurable

end
end DedekindZetaZeroFree.QuotientProbability

end

section

namespace DedekindZetaZeroFree.QuotientProbability
noncomputable section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory
attribute [local instance] quotientProbability_finiteMeasurable
  quotientProbability_adeleMeasurable quotientProbability_quotientMeasurable

set_option backward.isDefEq.respectTransparency false in
 def massArchEquiv (F : Type) [Field F] [NumberField F] :
    InfiniteAdeleRing F ≃ₜ+ mixedEmbedding.mixedSpace F where
  toAddEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toAddEquiv
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  continuous_invFun := by
    apply continuous_pi
    intro v
    by_cases hv : v.IsReal
    · have he (x : mixedEmbedding.mixedSpace F) :
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x v =
            (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm (x.1 ⟨v,hv⟩) := by
        apply (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).injective
        have hh := congrArg (fun y : mixedEmbedding.mixedSpace F => y.1 ⟨v,hv⟩)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x)
        rw [IsometryEquiv.apply_symm_apply]
        exact hh
      convert (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous.comp
        ((continuous_apply (⟨v,hv⟩ : {w : InfinitePlace F // w.IsReal})).comp
          (continuous_fst : Continuous (Prod.fst : mixedEmbedding.mixedSpace F → _))) using 1
      funext x
      exact he x
    · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      have he (x : mixedEmbedding.mixedSpace F) :
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x v =
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm (x.2 ⟨v,hv'⟩) := by
        apply (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').injective
        have hh := congrArg (fun y : mixedEmbedding.mixedSpace F => y.2 ⟨v,hv'⟩)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x)
        rw [IsometryEquiv.apply_symm_apply]
        exact hh
      convert (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm.continuous.comp
        ((continuous_apply (⟨v,hv'⟩ : {w : InfinitePlace F // w.IsComplex})).comp
          (continuous_snd : Continuous (Prod.snd : mixedEmbedding.mixedSpace F → _))) using 1
      funext x
      exact he x

set_option backward.isDefEq.respectTransparency false in

theorem quotient_mass_eq_covolume_mul
    (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure]
    (Ω : Set (AdeleRing (𝓞 F) F)) (hΩmeas : MeasurableSet Ω)
    (hΩ : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op Ω
      (additiveProductHaar F μf))
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (D : Set (mixedEmbedding.mixedSpace F)) (hDmeas : MeasurableSet D)
    (hD : IsAddFundamentalDomain (finiteLevelLattice K).toAddSubgroup.op D
      (finiteLevelInfiniteHaar F)) :
    additiveQuotientMeasureFromDomain F μf Ω Set.univ =
      ENNReal.ofReal (ZLattice.covolume (finiteLevelLattice K) (finiteLevelInfiniteHaar F) *
        μf.real (K : Set (FiniteAdeleRing (𝓞 F) F))) := by
  letI : MeasurableSpace (InfiniteAdeleRing F) := borel _
  letI : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩
  letI : MeasurableSpace (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) := borel _
  letI : BorelSpace (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  letI : MeasurableSpace (Quotient (QuotientAddGroup.leftRel (AdeleRing.principalSubgroup (𝓞 F) F))) := borel _
  letI : BorelSpace (Quotient (QuotientAddGroup.leftRel (AdeleRing.principalSubgroup (𝓞 F) F))) := ⟨rfl⟩
  letI : BorelSpace (FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  letI : BorelSpace (AdeleRing (𝓞 F) F) := ⟨rfl⟩
  letI : BorelSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := ⟨rfl⟩
  letI : (finiteLevelInfiniteHaar F).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr (PoissonArch.haarScalar_pos F)) ENNReal.ofReal_ne_top
  letI : DiscreteTopology (finiteLevelLattice K) := finiteLevelLattice_discrete K hcompact hopen
  letI : IsZLattice ℝ (finiteLevelLattice K) :=
    (finiteLevelLattice_full_rank K hcompact hopen).1
  have hDleft : IsAddFundamentalDomain (finiteLevelLattice K) D (finiteLevelInfiniteHaar F) := by
    refine ⟨hD.nullMeasurableSet, ?_, ?_⟩
    · filter_upwards [hD.ae_covers] with x hx
      obtain ⟨g, hg⟩ := hx
      refine ⟨⟨AddOpposite.unop g.1, g.2⟩, ?_⟩
      change AddOpposite.unop g.1 + x ∈ D
      change x + AddOpposite.unop g.1 ∈ D at hg
      simpa only [add_comm] using hg
    · intro g h hne
      have hn : (⟨AddOpposite.op g.1, g.2⟩ : (finiteLevelLattice K).toAddSubgroup.op) ≠
          ⟨AddOpposite.op h.1, h.2⟩ := by
        intro heq
        apply hne
        exact Subtype.ext (AddOpposite.op_injective (congrArg Subtype.val heq))
      have hd := hD.aedisjoint hn
      have hgset : g +ᵥ D = (⟨AddOpposite.op g.1, g.2⟩ : (finiteLevelLattice K).toAddSubgroup.op) +ᵥ D := by
        ext x
        simp only [Set.mem_vadd_set]
        constructor <;> rintro ⟨y, hy, heq⟩ <;> refine ⟨y, hy, ?_⟩
        · change y + g.1 = x
          change g.1 + y = x at heq
          simpa only [add_comm] using heq
        · change g.1 + y = x
          change y + g.1 = x at heq
          simpa only [add_comm] using heq
      have hhset : h +ᵥ D = (⟨AddOpposite.op h.1, h.2⟩ : (finiteLevelLattice K).toAddSubgroup.op) +ᵥ D := by
        ext x
        simp only [Set.mem_vadd_set]
        constructor <;> rintro ⟨y, hy, heq⟩ <;> refine ⟨y, hy, ?_⟩
        · change y + h.1 = x
          change h.1 + y = x at heq
          simpa only [add_comm] using heq
        · change h.1 + y = x
          change y + h.1 = x at heq
          simpa only [add_comm] using heq
      change AEDisjoint _ (g +ᵥ D) (h +ᵥ D)
      rw [hgset, hhset]
      exact hd
  have hcovol := ZLattice.covolume_eq_measure_fundamentalDomain
    (finiteLevelLattice K) (finiteLevelInfiniteHaar F) hDleft
  have hDfinite : (finiteLevelInfiniteHaar F) D ≠ ⊤ := by
    intro htop
    have hn := ZLattice.covolume_ne_zero (finiteLevelLattice K) (finiteLevelInfiniteHaar F)
    rw [hcovol] at hn
    exact hn (by simp [Measure.real_def, htop])
  have hKfinite : μf (K : Set (FiniteAdeleRing (𝓞 F) F)) ≠ ⊤ :=
    hcompact.measure_lt_top.ne
  obtain ⟨hPm, hP⟩ := product_domain_tiles μf K hcompact hopen D hDmeas hD
  rw [(quotient_haar_and_domain_independence F μf Ω hΩmeas hΩ).2
    (finiteLevelProductDomain K D) hPm hP]
  have hπ : Measurable (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) :=
    (continuous_quotient_mk' : Continuous (QuotientAddGroup.mk : AdeleRing (𝓞 F) F →
      AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)).measurable
  rw [additiveQuotientMeasureFromDomain, Measure.map_apply hπ MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have he : Continuous (fun x : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F =>
      (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1, x.2) : AdeleRing (𝓞 F) F)) :=
    (massArchEquiv F).symm.continuous.prodMap continuous_id
  have hem : Measurable (fun x : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F =>
      (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1, x.2) : AdeleRing (𝓞 F) F)) := he.measurable
  unfold additiveProductHaar
  have hm := Measure.map_apply (μ := (finiteLevelInfiniteHaar F).prod μf) hem hPm
  change (Measure.map (fun x : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F =>
      (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1, x.2) : AdeleRing (𝓞 F) F))
        ((finiteLevelInfiniteHaar F).prod μf)) (finiteLevelProductDomain K D) = _
  rw [hm]
  have hpre : (fun x : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F =>
      (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1, x.2) : AdeleRing (𝓞 F) F)) ⁻¹'
        finiteLevelProductDomain K D = D ×ˢ (K : Set (FiniteAdeleRing (𝓞 F) F)) := by
    ext x
    change (InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1) ∈ D ∧ x.2 ∈ K) ↔
        (x.1 ∈ D ∧ x.2 ∈ K)
    rw [RingEquiv.apply_symm_apply]
  rw [hpre, Measure.prod_prod, hcovol, ENNReal.ofReal_mul (measureReal_nonneg)]
  rw [ofReal_measureReal hDfinite, ofReal_measureReal hKfinite]

end
end DedekindZetaZeroFree.QuotientProbability

end

section

namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

local instance quotientProbability_finiteMeasurable (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (FiniteAdeleRing (𝓞 F) F) := borel _
local instance quotientProbability_adeleMeasurable (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (AdeleRing (𝓞 F) F) := borel _
local instance quotientProbability_quotientMeasurable (F : Type) [Field F] [NumberField F] :
    MeasurableSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := borel _

def finiteLevelInfiniteHaar (F : Type) [Field F] [NumberField F] :
    Measure (mixedEmbedding.mixedSpace F) :=
  ENNReal.ofReal (PoissonArch.haarScalar F) • volume

def additiveProductHaar (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) : Measure (AdeleRing (𝓞 F) F) :=
  Measure.map
    (fun x : mixedEmbedding.mixedSpace F × FiniteAdeleRing (𝓞 F) F =>
      (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x.1, x.2) :
        AdeleRing (𝓞 F) F))
    ((finiteLevelInfiniteHaar F).prod μf)

def additiveQuotientMeasureFromDomain (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) (Ω : Set (AdeleRing (𝓞 F) F)) :
    Measure (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  Measure.map (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F))
    ((additiveProductHaar F μf).restrict Ω)

def finiteLevelProductDomain {F : Type} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (D : Set (mixedEmbedding.mixedSpace F)) : Set (AdeleRing (𝓞 F) F) :=
  {a | InfiniteAdeleRing.ringEquiv_mixedSpace F a.1 ∈ D ∧ a.2 ∈ K}

private theorem quotientProbability_integral_compact (F : Type) [Field F] [NumberField F] :
    IsCompact (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  let A := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  let h : (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 F))) ≤ ⊤ := le_top
  letI (v : HeightOneSpectrum (𝓞 F)) : CompactSpace (A v) :=
    Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance
  have hc : IsCompact (Set.univ : Set (Π v, A v)) := isCompact_univ
  have he := (RestrictedProduct.continuous_inclusion (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F) (A := A) h).comp
    (RestrictedProduct.homeoTop (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F) (A := A)).continuous
  have hi := hc.image he
  change IsCompact ((RestrictedProduct.inclusion (fun v => v.adicCompletion F) A h ∘
    RestrictedProduct.homeoTop) '' Set.univ) at hi
  have heq : (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) =
      (RestrictedProduct.inclusion (fun v => v.adicCompletion F) A h ∘
        RestrictedProduct.homeoTop) '' Set.univ := by
    ext x
    simp only [Set.image_univ, Set.mem_range]
    constructor
    · intro hx
      refine ⟨fun v => ⟨x v, hx v⟩, ?_⟩
      rfl
    · rintro ⟨y, rfl⟩ v
      exact (y v).property
  rw [heq]
  exact hi

private theorem quotientProbability_integral_open (F : Type) [Field F] [NumberField F] :
    IsOpen (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  exact RestrictedProduct.isOpen_forall_mem
    (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (A := fun v => (v.adicCompletionIntegers F : Set _))
    (fun v => Valued.isOpen_valuationSubring _)

theorem finiteLevel_exists_real_fundamentalDomain
    {F : Type} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ∃ D : Set (mixedEmbedding.mixedSpace F), MeasurableSet D ∧
      IsAddFundamentalDomain (finiteLevelLattice K).toAddSubgroup.op D
        (finiteLevelInfiniteHaar F) := by
  exact QuotientProbability.real_domain_exists K hcompact hopen

theorem finiteLevel_product_isFundamentalDomain
    {F : Type} [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (D : Set (mixedEmbedding.mixedSpace F)) (hDmeas : MeasurableSet D)
    (hD : IsAddFundamentalDomain (finiteLevelLattice K).toAddSubgroup.op D
      (finiteLevelInfiniteHaar F)) :
    MeasurableSet (finiteLevelProductDomain K D) ∧
      IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op
        (finiteLevelProductDomain K D) (additiveProductHaar F μf) := by
  exact QuotientProbability.product_domain_tiles μf K hcompact hopen D hDmeas hD

theorem additiveProductHaar_exists_fundamentalDomain
    (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure] :
    ∃ Ω : Set (AdeleRing (𝓞 F) F), MeasurableSet Ω ∧
      IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op Ω
        (additiveProductHaar F μf) := by
  have hc : IsCompact (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    KPAdelicTopology.integralAdeles_isCompact F
  have ho : IsOpen (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    KPAdelicTopology.integralAdeles_isOpen F
  obtain ⟨D, hDm, hD⟩ := finiteLevel_exists_real_fundamentalDomain (integralFiniteAdeles F) hc ho
  exact ⟨finiteLevelProductDomain (integralFiniteAdeles F) D,
    finiteLevel_product_isFundamentalDomain μf (integralFiniteAdeles F) hc ho D hDm hD⟩

theorem additiveQuotientMeasureFromDomain_haar_probability
    (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure]
    (hnorm : μf (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) =
      ENNReal.ofReal (1 / Real.sqrt |(NumberField.discr F : ℝ)|))
    (Ω : Set (AdeleRing (𝓞 F) F)) (hΩmeas : MeasurableSet Ω)
    (hΩ : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op Ω
      (additiveProductHaar F μf)) :
    (additiveQuotientMeasureFromDomain F μf Ω).IsAddHaarMeasure ∧
      IsProbabilityMeasure (additiveQuotientMeasureFromDomain F μf Ω) ∧
      additiveQuotientMeasureFromDomain F μf Ω Set.univ = 1 := by
  have hc := quotientProbability_integral_compact F
  have ho := quotientProbability_integral_open F
  obtain ⟨D, hDm, hD⟩ := finiteLevel_exists_real_fundamentalDomain
    (integralFiniteAdeles F) hc ho
  have hmass := QuotientProbability.quotient_mass_eq_covolume_mul
    F μf Ω hΩmeas hΩ (integralFiniteAdeles F) hc ho D hDm hD
  have hcancel := finiteLevel_covolume_mul_finiteHaar F μf hnorm
    (integralFiniteAdeles F) hc ho
  change ZLattice.covolume (finiteLevelLattice (integralFiniteAdeles F))
    (finiteLevelInfiniteHaar F) * μf.real (integralFiniteAdeles F : Set _) = 1 at hcancel
  change additiveQuotientMeasureFromDomain F μf Ω Set.univ =
    ENNReal.ofReal (ZLattice.covolume (finiteLevelLattice (integralFiniteAdeles F))
      (finiteLevelInfiniteHaar F) * μf.real (integralFiniteAdeles F : Set _)) at hmass
  rw [hcancel, ENNReal.ofReal_one] at hmass
  exact ⟨(QuotientProbability.quotient_haar_and_domain_independence
    F μf Ω hΩmeas hΩ).1, ⟨hmass⟩, hmass⟩

end
end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

attribute [local instance] quotientProbability_finiteMeasurable
  quotientProbability_adeleMeasurable quotientProbability_quotientMeasurable

set_option backward.isDefEq.respectTransparency false in
private def archEquiv (F : Type) [Field F] [NumberField F] :
    InfiniteAdeleRing F ≃ₜ+ mixedEmbedding.mixedSpace F where
  toAddEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toAddEquiv
  continuous_toFun := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  continuous_invFun := by
    apply continuous_pi
    intro v
    by_cases hv : v.IsReal
    · have he (x : mixedEmbedding.mixedSpace F) :
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x v =
            (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm (x.1 ⟨v,hv⟩) := by
        apply (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).injective
        have hh := congrArg (fun y : mixedEmbedding.mixedSpace F => y.1 ⟨v,hv⟩)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x)
        rw [IsometryEquiv.apply_symm_apply]
        exact hh
      convert (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous.comp
        ((continuous_apply (⟨v,hv⟩ : {w : InfinitePlace F // w.IsReal})).comp
          (continuous_fst : Continuous (Prod.fst : mixedEmbedding.mixedSpace F → _))) using 1
      funext x
      exact he x
    · have hv' := InfinitePlace.not_isReal_iff_isComplex.mp hv
      have he (x : mixedEmbedding.mixedSpace F) :
          (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x v =
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm (x.2 ⟨v,hv'⟩) := by
        apply (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').injective
        have hh := congrArg (fun y : mixedEmbedding.mixedSpace F => y.2 ⟨v,hv'⟩)
          ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x)
        rw [IsometryEquiv.apply_symm_apply]
        exact hh
      convert (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm.continuous.comp
        ((continuous_apply (⟨v,hv'⟩ : {w : InfinitePlace F // w.IsComplex})).comp
          (continuous_snd : Continuous (Prod.snd : mixedEmbedding.mixedSpace F → _))) using 1
      funext x
      exact he x

theorem finiteLevel_torus_exists_haar_probability
    {F : Type} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ∃ ν : Measure (mixedEmbedding.mixedSpace F ⧸
        (finiteLevelLattice K).toAddSubgroup),
      ν.IsAddHaarMeasure ∧ IsProbabilityMeasure ν := by
  letI := finiteLevelLattice_discrete K hcompact hopen
  letI := (finiteLevelLattice_full_rank K hcompact hopen).1
  let L := (finiteLevelLattice K).toAddSubgroup
  have hcomp : CompactSpace (mixedEmbedding.mixedSpace F ⧸ L) := by
    apply isCompact_univ_iff.mp
    have hp := IsZLattice.isCompact_range_of_periodic (finiteLevelLattice K)
      (QuotientAddGroup.mk : mixedEmbedding.mixedSpace F → mixedEmbedding.mixedSpace F ⧸ L)
      QuotientAddGroup.continuous_mk (by
        intro z w hw
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero])
    simpa only [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] using hp
  letI := hcomp
  letI : DiscreteTopology L := inferInstanceAs (DiscreteTopology (finiteLevelLattice K))
  letI : IsClosed (L : Set (mixedEmbedding.mixedSpace F)) :=
    AddSubgroup.isClosed_of_discrete
  letI : BorelSpace (mixedEmbedding.mixedSpace F ⧸ L) := AddCosetSpace.borelSpace
  let ν : Measure (mixedEmbedding.mixedSpace F ⧸ L) :=
    Measure.addHaarMeasure (⊤ : PositiveCompacts (mixedEmbedding.mixedSpace F ⧸ L))
  refine ⟨ν, inferInstance, ?_⟩
  exact ⟨by simpa only [ν, PositiveCompacts.coe_top] using
    (Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (mixedEmbedding.mixedSpace F ⧸ L))))⟩

theorem finiteLevel_quotient_integral_torus_probability
    (F : Type) [Field F] [NumberField F]
    (μf : Measure (FiniteAdeleRing (𝓞 F) F)) [μf.IsAddHaarMeasure]
    (hnorm : μf (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) =
      ENNReal.ofReal (1 / Real.sqrt |(NumberField.discr F : ℝ)|))
    (Ω : Set (AdeleRing (𝓞 F) F)) (hΩmeas : MeasurableSet Ω)
    (hΩ : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F).op Ω
      (additiveProductHaar F μf))
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (g : (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) → ℂ)
    (hg : Continuous g)
    (hinv : ∀ q h, h ∈ finiteLevelImage K → g (q + h) = g q) :
    ∃ gK : (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup) → ℂ,
      Continuous gK ∧
      (∀ x : mixedEmbedding.mixedSpace F,
        gK (QuotientAddGroup.mk x) =
          g ((QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F))
            (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0) :
              AdeleRing (𝓞 F) F))) ∧
      ∀ ν : Measure (mixedEmbedding.mixedSpace F ⧸
          (finiteLevelLattice K).toAddSubgroup),
        ν.IsAddHaarMeasure → IsProbabilityMeasure ν →
          ∫ q, g q ∂(additiveQuotientMeasureFromDomain F μf Ω) = ∫ t, gK t ∂ν := by
  let Q := AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F
  let T := mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup
  let R := finiteLevelAdditiveQuotient K
  letI : MeasurableSpace R := borel _
  letI : BorelSpace R := ⟨rfl⟩
  letI : BorelSpace Q := ⟨rfl⟩
  letI : CompactSpace Q := (additiveAdeleQuotient_compactHausdorff F).1
  letI : T2Space Q := (additiveAdeleQuotient_compactHausdorff F).2
  letI := finiteLevelLattice_discrete K hcompact hopen
  letI := (finiteLevelLattice_full_rank K hcompact hopen).1
  let L := (finiteLevelLattice K).toAddSubgroup
  letI : DiscreteTopology L := inferInstanceAs (DiscreteTopology (finiteLevelLattice K))
  letI : IsClosed (L : Set (mixedEmbedding.mixedSpace F)) := AddSubgroup.isClosed_of_discrete
  letI : BorelSpace T := AddCosetSpace.borelSpace
  obtain ⟨e, he⟩ := finiteLevel_torus_homeomorph K hcompact hopen
  let gg : R → ℂ := Quotient.lift g (by
    intro a b hab
    have hab' : -a + b ∈ finiteLevelImage K := QuotientAddGroup.leftRel_apply.mp hab
    have hh := hinv a (-a + b) hab'
    simpa only [add_neg_cancel_left] using hh.symm)
  have hgg : Continuous gg := by
    apply (QuotientAddGroup.isQuotientMap_mk (finiteLevelImage K)).continuous_iff.mpr
    exact hg
  let gK : T → ℂ := gg ∘ e
  have hgK : Continuous gK := hgg.comp e.continuous
  refine ⟨gK, hgK, ?_, ?_⟩
  · intro x
    change gg (e (QuotientAddGroup.mk x)) = _
    rw [he]
    rfl
  · intro ν hν hpν
    let μQ := additiveQuotientMeasureFromDomain F μf Ω
    letI : μQ.IsAddHaarMeasure := (additiveQuotientMeasureFromDomain_haar_probability F μf hnorm Ω hΩmeas hΩ).1
    letI : IsProbabilityMeasure μQ := (additiveQuotientMeasureFromDomain_haar_probability F μf hnorm Ω hΩmeas hΩ).2.1
    let π : Q →+ R := QuotientAddGroup.mk' (finiteLevelImage K)
    have hπ : Continuous π := QuotientAddGroup.continuous_mk
    let μR := Measure.map π μQ
    letI : μR.IsAddHaarMeasure := Measure.isAddHaarMeasure_map_of_isFiniteMeasure μQ π hπ
      QuotientAddGroup.mk_surjective
    letI : IsProbabilityMeasure μR := inferInstance
    let μT := Measure.map e.symm μR
    letI : μT.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μR
    letI : IsProbabilityMeasure μT := inferInstance
    letI := hν
    letI := hpν
    have hm : μT = ν := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μT ν
    rw [← hm]
    change (∫ q, g q ∂μQ) = ∫ t, gK t ∂Measure.map (e.symm : R → T) μR
    rw [integral_map (show AEMeasurable (e.symm : R → T) μR from e.symm.continuous.measurable.aemeasurable) hgK.aestronglyMeasurable]
    change (∫ q, g q ∂μQ) = ∫ r, gK (e.symm r) ∂μR
    have hfun : (fun r => gK (e.symm r)) = gg := by
      funext r
      exact congrArg gg (e.apply_symm_apply r)
    rw [hfun]
    change (∫ q, g q ∂μQ) = ∫ r, gg r ∂Measure.map π μQ
    rw [integral_map hπ.measurable.aemeasurable hgg.aestronglyMeasurable]
    rfl

end
end DedekindZetaZeroFree

end

end
