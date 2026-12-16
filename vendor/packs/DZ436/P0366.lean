-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0362
public import DZ436.P0365
public import DZ436.P0274
public import DZ436.P0292
public import DZ436.P0273
public import DZ436.P0264
public import DZ436.P0342
public import DZ436.P0270
public import DZ436.P0284

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SphericalProjection
section






noncomputable section
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace DedekindZetaZeroFree.KPMsFixedHaar
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F

 theorem archProjection_compare (g : KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w =
      Matrix.ProjGenLinGroup.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) g
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _ (projection F ζ hζ g)) =
    Matrix.ProjGenLinGroup.map _ (Matrix.ProjGenLinGroup.mk (matrixEval F (Sum.inl w) (projection F ζ hζ g)))
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.GeneralLinearGroup.map_comp]
  rfl

private theorem insertion_commutes_cover (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  have hc : c.val ∈ (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).ker := by
    rw [MonoidHom.mem_ker]
    funext w
    rw [archProjection_compare]
    have he := c.property
    rw [MonoidHom.mem_ker] at he
    rw [he]
    exact map_one _
  have hm := (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.2.2.2.1
  rw [hm] at hc
  exact RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a ⟨c.val, hc⟩

private theorem projective_equiv_injective {K L : Type} [Field K] [Field L]
    (e : K ≃+* L) : Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) e.toRingHom) := by
  intro x y h
  have h' := congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom) h
  simp only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp] at h'
  simpa using h'

private theorem complex_kernel_mem {g : KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ}
    (hg : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g = 1) :
    g ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  rw [MonoidHom.mem_ker]
  funext w
  apply projective_equiv_injective
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w))
  rw [← archProjection_compare, hg]
  exact (map_one _).symm

 theorem projective_action_mk (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out q = KPArch.action g q := by
  have he : Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk g).out =
      Matrix.ProjGenLinGroup.mk g := Quotient.out_eq _
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  calc
    _ = KPArch.action ((Matrix.ProjGenLinGroup.mk g).out *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u) q := by
      rw [(KPArch.action_laws _ _ _).2, KPArch.scalar_action]
    _ = KPArch.action g q := congrArg (fun k => KPArch.action k q) hu

 theorem projective_action_mul (g h : Matrix.ProjGenLinGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action (g * h).out q =
      KPArch.action g.out (KPArch.action h.out q) := by
  have he : g * h = Matrix.ProjGenLinGroup.mk (g.out * h.out) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (Quotient.out_eq g).symm (Quotient.out_eq h).symm
  rw [he, projective_action_mk, (KPArch.action_laws _ _ _).2]

private theorem archBasepoint_mul (g h : KPSmoothActualFlowData.GInfinity F) :
    archBasepoint F (g * h) = fun i =>
      KPArch.action (g (KPCusp.complexPlace F i)).out
        (archBasepoint F h i) := by
  funext i
  exact projective_action_mul _ _ _

 def archRational (σ : KPCuspArithmetic.PGL2 F) :
    KPSmoothActualFlowData.GInfinity F := fun v =>
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map v.embedding σ.out)

 theorem archRational_action (σ : KPCuspArithmetic.PGL2 F)
    (q : KPFiniteCuspAtlas.SymmetricSpace F) :
    (fun i => KPArch.action (archRational F σ (KPCusp.complexPlace F i)).out (q i)) =
      KPCuspSiegel.action F σ q := by
  have he : σ = Matrix.ProjGenLinGroup.mk σ.out := (Quotient.out_eq σ).symm
  conv_rhs => rw [he, KPCuspSiegel.action_mk]
  funext i
  exact projective_action_mk _ _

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

 def rationalEquiv : KPCuspArithmetic.PGL2 F ≃* KPRationalAdelicSplitting.RationalPGL2 F :=
  QuotientGroup.quotientMulEquivOfEq Matrix.GeneralLinearGroup.center_eq_range_scalar

private theorem rationalEquiv_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalEquiv F (Matrix.ProjGenLinGroup.mk m) = KPRationalAdelicSplitting.rationalPGLQuotient F m :=
  QuotientGroup.quotientMulEquivOfEq_mk _ m

 def rationalLift : KPCuspArithmetic.PGL2 F →* Cover F ζ hζ :=
  (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).comp (rationalEquiv F).toMonoidHom

private theorem rationalLift_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk m) = scalarQuotient F ζ hζ (rationalSection F ζ hζ m) := by
  simp [rationalLift, rationalEquiv_mk]

 theorem rationalLift_finite (γ : KPCuspArithmetic.PGL2 F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ (rationalLift F ζ hζ γ) = KPFiniteComponents.diagonal F γ := by
  obtain ⟨m, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  rw [rationalLift_mk]
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (projection F ζ hζ (rationalSection F ζ hζ m))) = _
  exact congrArg (fun k => Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) k))
      (projection_rationalSection F ζ hζ m)

 theorem rationalLift_arch (γ : KPCuspArithmetic.PGL2 F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (rationalLift F ζ hζ γ) = archRational F γ := by
  obtain ⟨m, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  rw [rationalLift_mk]
  funext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (projection F ζ hζ (rationalSection F ζ hζ m))) = _
  rw [projection_rationalSection]
  have hmap : (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
      ((adeleEval F (Sum.inl w)).comp (algebraMap F (Adeles F))) = w.embedding := by
    ext x
    change NumberField.InfinitePlace.Completion.extensionEmbedding w
      (algebraMap F (NumberField.InfiniteAdeleRing F) x w) = _
    rw [NumberField.InfiniteAdeleRing.algebraMap_apply]
    simp
  change Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ m)) = _
  simp only [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  rw [RingHom.comp_assoc, hmap]
  unfold archRational
  simp only [MonoidHom.comp_apply]
  rw [← Matrix.ProjGenLinGroup.map_mk, ← Matrix.ProjGenLinGroup.map_mk]
  exact congrArg (Matrix.ProjGenLinGroup.map w.embedding)
    (Quotient.out_eq (Matrix.ProjGenLinGroup.mk m)).symm

 theorem rationalLift_split (γ : KPCuspArithmetic.PGL2 F) :
    ∃ ε : rootsOfUnity 3 F, rationalLift F ζ hζ γ =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ) *
        ((KPCuspGenuineMonodromy.central F ζ hζ ε *
          KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) : KPFiniteCuspAtlas.FiniteCover F ζ hζ) := by
  let r := rationalLift F ζ hζ γ
  let i := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ)
  have hm : i⁻¹ * r ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    apply complex_kernel_mem F ζ hζ
    rw [map_mul, map_inv]
    change (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (archRational F γ)))⁻¹ *
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ r = 1
    rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion, rationalLift_arch, inv_mul_cancel]
  let s : KPFiniteCuspAtlas.FiniteCover F ζ hζ := ⟨i⁻¹ * r, hm⟩
  have hs : r = i * s.val := by dsimp [s]; group
  have hp := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hs
  simp only [r, i, rationalLift_finite, map_mul, finiteProjection_archimedeanInsertion, one_mul] at hp
  have hf : KPCuspGenuineMonodromy.finiteBase F ζ hζ s =
      KPCuspGenuineMonodromy.finiteBase F ζ hζ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) := by
    rw [← MonoidHom.comp_apply, (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1]
    exact hp.symm
  have hm' : s * (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)⁻¹ ∈
      (KPCuspGenuineMonodromy.central F ζ hζ).range := by
    rw [(KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1, MonoidHom.mem_ker,
      map_mul, map_inv, hf, mul_inv_cancel]
  obtain ⟨ε, hε⟩ := hm'
  refine ⟨ε, ?_⟩
  have he : s = KPCuspGenuineMonodromy.central F ζ hζ ε * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ := by
    rw [hε]; group
  exact hs.trans (congrArg (fun c : KPFiniteCuspAtlas.FiniteCover F ζ hζ => i * c.val) he)

 theorem actual_split : ∃ e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ Cover F ζ hζ,
    ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e, he, _, _, hker, _, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hf : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ = KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    rw [← hker]
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro h
      exact MonoidHom.mem_ker.mp (complex_kernel_mem F ζ hζ h)
    · intro h
      funext w
      rw [archProjection_compare, h]
      exact map_one _
  let ee : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ Cover F ζ hζ :=
    (Homeomorph.prodCongr (Homeomorph.refl _)
      (Homeomorph.setCongr (congrArg (fun L : Subgroup (Cover F ζ hζ) =>
        (L : Set (Cover F ζ hζ))) hf.symm))).trans e.toHomeomorph
  exact ⟨ee, fun a c => he a _⟩

private theorem insertion_mul (a b : KPSmoothActualFlowData.GInfinity F) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (a * b) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ b := by
  obtain ⟨i, hi⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
  change RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ (a * b) =
    RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ a * RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ b
  rw [← hi, ← hi, ← hi]
  exact map_mul i a b

private theorem central_comm (ε : rootsOfUnity 3 F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c = c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

private theorem archBasepoint_rational (γ : KPCuspArithmetic.PGL2 F) (a : KPSmoothActualFlowData.GInfinity F) :
    archBasepoint F (archRational F γ * a) = γ • archBasepoint F a := by
  rw [archBasepoint_mul, archRational_action]
  rfl

private theorem glOrbit_continuous (z : KPArch.H3) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => KPArch.action g z) := by
  have hc (i j : Fin 2) : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => g i j) :=
    Units.continuous_val.matrix_elem i j
  have hd : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => KPArch.actionDenominator g z) := by
    unfold KPArch.actionDenominator
    fun_prop
  have hn : ∀ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, KPArch.actionDenominator g z ≠ 0 :=
    fun g => ne_of_gt (KPArch.actionDenominator_pos g z)
  apply Continuous.prodMk
  · exact (((hc 0 0 |>.mul continuous_const |>.add (hc 0 1)).mul
      (hc 1 0 |>.mul continuous_const |>.add (hc 1 1)).star).add
        (((hc 0 0).mul (hc 1 0).star).mul continuous_const)).div
          (Complex.continuous_ofReal.comp hd) (fun g => by exact_mod_cast hn g)
  · have hp : ∀ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * KPArch.height z /
          KPArch.actionDenominator g z ≠ 0 := by
      intro g
      exact ne_of_gt (div_pos (mul_pos (norm_pos_iff.mpr g.det_ne_zero)
        (Real.exp_pos _)) (KPArch.actionDenominator_pos g z))
    exact (((Units.continuous_val.matrix_det).norm.mul continuous_const).div hd hn).log hp

 theorem projectiveOrbit_continuous (z : KPArch.H3) :
    Continuous (fun g : Matrix.ProjGenLinGroup (Fin 2) ℂ => KPArch.action g.out z) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => KPArch.action (Matrix.ProjGenLinGroup.mk g).out z)
  simpa only [projective_action_mk] using glOrbit_continuous z

private theorem archBasepoint_continuous : Continuous (archBasepoint F) := by
  apply continuous_pi
  intro i
  exact (projectiveOrbit_continuous (0,0)).comp (continuous_apply (KPCusp.complexPlace F i))

 def forgetMap (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) : Spherical F ζ hζ V → Spherical F ζ hζ U :=
  Quotient.lift (fun p => Quotient.mk _ p) (by
    intro p q hpq
    obtain ⟨γ, ε, u, hx, hc⟩ := hpq
    apply Quotient.sound
    exact ⟨γ, ε, ⟨u.val, h u.property⟩, hx, hc⟩)

private theorem forgetMap_continuous (V U : Level F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup) : Continuous (forgetMap F ζ hζ V U h) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_quotient_mk'

 def rawProjection (U : Level F ζ hζ)
    (e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ Cover F ζ hζ)
    (g : Cover F ζ hζ) : Spherical F ζ hζ U :=
  Quotient.mk _ (archBasepoint F (e.symm g).1, (e.symm g).2)

private theorem rawProjection_formula (U : Level F ζ hζ)
    (e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ Cover F ζ hζ)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)
    (a : KPSmoothActualFlowData.GInfinity F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    rawProjection F ζ hζ U e (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) =
      Quotient.mk _ (archBasepoint F a, c) := by
  rw [← he]
  simp [rawProjection]

 theorem rawProjection_rational (U : Level F ζ hζ)
    (e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ Cover F ζ hζ)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)
    (γ : KPCuspArithmetic.PGL2 F) (g : Cover F ζ hζ) :
    rawProjection F ζ hζ U e g = rawProjection F ζ hζ U e (rationalLift F ζ hζ γ * g) := by
  obtain ⟨ε, hε⟩ := rationalLift_split F ζ hζ γ
  let a := (e.symm g).1
  let c := (e.symm g).2
  have hg : g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
    rw [← he]
    exact (e.apply_symm_apply g).symm
  let d := KPCuspGenuineMonodromy.central F ζ hζ ε * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ
  have hprod : rationalLift F ζ hζ γ * g =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ * a) * (d * c).val := by
    rw [hε, hg, insertion_mul]
    change (_ * d.val) * (_ * c.val) = (_ * _) * (d.val * c.val)
    have hcomm := (insertion_commutes_cover F ζ hζ a d).symm
    exact hcomm.mul_mul_mul_comm _ _
  rw [hg, rawProjection_formula F ζ hζ U e he, ← hg, hprod, rawProjection_formula F ζ hζ U e he]
  apply Quotient.sound
  refine ⟨γ, ε, 1, archBasepoint_rational F γ a, ?_⟩
  change d * c = _
  dsimp [d]
  rw [central_comm]
  simp

 def projection (U : Level F ζ hζ)
    (e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ Cover F ζ hζ)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) :
    X F ζ hζ → Spherical F ζ hζ U :=
  Quotient.lift (rawProjection F ζ hζ U e) (by
    intro x y h
    obtain ⟨δ, hδ⟩ := QuotientGroup.rightRel_apply.mp h
    let γ := (rationalEquiv F).symm δ
    have hl : rationalLift F ζ hζ γ = KPRationalAdelicSplitting.rationalPGLHom F ζ hζ δ := by
      simp [rationalLift, γ]
    have hy : y = rationalLift F ζ hζ γ * x := by
      rw [hl, hδ]
      group
    rw [hy]
    exact rawProjection_rational F ζ hζ U e he γ x)

private theorem projection_continuous (U : Level F ζ hζ)
    (e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ Cover F ζ hζ)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) :
    Continuous (projection F ζ hζ U e he) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (rawProjection F ζ hζ U e)
  exact continuous_quotient_mk'.comp
    (((archBasepoint_continuous F).comp (continuous_fst.comp e.symm.continuous)).prodMk
      (continuous_snd.comp e.symm.continuous))

theorem spherical_transport_exists
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    Nonempty (SphericalTransport F ζ hζ) := by
  obtain ⟨e, he⟩ := actual_split F ζ hζ
  refine ⟨{
    projection := fun U => projection F ζ hζ U e he
    continuous := fun U => projection_continuous F ζ hζ U e he
    formula := ?_
    forget := fun V U h => forgetMap F ζ hζ V U h
    forget_formula := ?_
    forget_continuous := fun V U h => forgetMap_continuous F ζ hζ V U h
    compatible := ?_
  }⟩
  · intro U a c
    exact rawProjection_formula F ζ hζ U e he a c
  · intro V U h x c
    rfl
  · intro V U h x
    induction x using Quotient.inductionOn with
    | h g => rfl

end DedekindZetaZeroFree.KPMsFixedHaar

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicComponents.ArchimedeanSelector
section







noncomputable section
open scoped Classical NumberField Pointwise
open MeasureTheory Topology Set

namespace DedekindZetaZeroFree.KPActualComponentHaarSources

open KPMsFixedHaar

open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming rationalLift_split → rationalLift_split
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming rationalLift → rationalLift
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming rationalLift_arch → rationalLift_arch
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming rationalLift_finite → rationalLift_finite
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming actual_split → actual_split
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming archProjection_compare → archProjection_compare
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
private theorem restricted_discrete
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : Fin A.componentCount) :
    DiscreteTopology (Ga F ζ hζ hF U A j) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  obtain ⟨e, he⟩ := actual_split F ζ hζ
  letI : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    e.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F) :=
    (isOpenQuotientMap_fst (Y := KPFiniteCuspAtlas.FiniteCover F ζ hζ)).locallyCompactSpace
  letI : T2Space (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) := e.isEmbedding.t2Space
  letI : T2Space (KPSmoothActualFlowData.GInfinity F) :=
    (IsEmbedding.of_leftInverse (fun _ => rfl) continuous_fst
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : KPSmoothActualFlowData.GInfinity F => (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ))))).t2Space
  let g := A.representative j
  let H : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    ⋃ ε : rootsOfUnity 3 F, (fun u => KPCuspGenuineMonodromy.central F ζ hζ ε * g * u * g⁻¹) '' (U.toOpenSubgroup : Set _)
  have hH : IsCompact H := isCompact_iUnion fun ε => U.isCompact.image (by fun_prop)
  obtain ⟨W, ho, h1W, hc⟩ := exists_isOpen_mem_isCompact_closure (1 : KPSmoothActualFlowData.GInfinity F)
  let C := e '' (closure W ×ˢ H)
  have hC : IsCompact C := (hc.prod hH).image e.continuous
  let Γ := ActualQuotient.rationalSubgroup F ζ hζ
  let T : Set (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ) := (Γ : Set _) ∩ C
  have hd := ActualQuotient.actual_rational_closed_discrete F ζ hζ
  have hT : T.Finite := (hC.inter_left hd.1).finite (hd.2.mono inter_subset_left)
  let p := KPSmoothLocalQuotientCharts.archProjection F ζ hζ
  let Bad := p '' T \ {1}
  have hBad : Bad.Finite := (hT.image p).diff
  have h1Bad : (1 : KPSmoothActualFlowData.GInfinity F) ∉ Bad := by simp [Bad]
  have hsmall : ∀ a ∈ Ga F ζ hζ hF U A j, a ∈ W → a ∈ p '' T := by
    intro a ha haw
    obtain ⟨σ, hσ, rfl⟩ := ha
    let r := rationalLift F ζ hζ σ
    have hrΓ : r ∈ Γ := ⟨rationalEquiv F σ, rfl⟩
    obtain ⟨ε, hε⟩ := rationalLift_split F ζ hζ σ
    obtain ⟨η, u, hu⟩ := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U g ⟨σ, hσ⟩
    let c := KPCuspGenuineMonodromy.central F ζ hζ ε * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ
    have hcH : c ∈ H := by
      refine mem_iUnion.mpr ⟨ε * η, ?_⟩
      refine ⟨u, u.property, ?_⟩
      have hu' := congrArg (fun x : KPFiniteCuspAtlas.FiniteCover F ζ hζ => x * g⁻¹) hu
      simp only [mul_assoc, mul_inv_cancel, mul_one] at hu'
      dsimp [c]
      rw [hu']
      simp [map_mul, mul_assoc]
    have hp : p r = _ := rationalLift_arch F ζ hζ σ
    have hrC : r ∈ C := by
      refine ⟨(p r, c), ⟨?_, hcH⟩, ?_⟩
      · exact subset_closure haw
      · rw [he, hp]
        exact hε.symm
    exact ⟨r, ⟨hrΓ, hrC⟩, rfl⟩
  apply discreteTopology_of_isOpen_singleton_one
  have hopen : IsOpen (W \ Bad) := ho.inter hBad.isClosed.isOpen_compl
  have hpre : (Subtype.val : Ga F ζ hζ hF U A j → _) ⁻¹' (W \ Bad) = {1} := by
    ext a
    constructor
    · intro ha
      have heq : a.val = 1 := by
        by_contra hn
        exact ha.2 ⟨hsmall a.val a.property ha.1, hn⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext heq)
    · rintro rfl
      exact ⟨h1W, h1Bad⟩
  rw [← hpre]
  exact hopen.preimage continuous_subtype_val

theorem actual_component_arch_group_selector
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount) :
    IsClosed (Ga F ζ hζ hF U A i : Set (KPSmoothActualFlowData.GInfinity F)) ∧
      DiscreteTopology (Ga F ζ hζ hF U A i) ∧
      ∃ D : Set (KPSmoothActualFlowData.GInfinity F), MeasurableSet D ∧
        ∀ x : KPSmoothActualFlowData.GInfinity F,
          ∃! γ : Ga F ζ hζ hF U A i, γ.val * x ∈ D := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  obtain ⟨e, he⟩ := actual_split F ζ hζ
  letI : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    e.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F) :=
    (isOpenQuotientMap_fst (Y := KPFiniteCuspAtlas.FiniteCover F ζ hζ)).locallyCompactSpace
  letI : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isOpenQuotientMap_fst.comp e.symm.isOpenQuotientMap).secondCountableTopology
  letI : T2Space (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) := e.isEmbedding.t2Space
  letI : T2Space (KPSmoothActualFlowData.GInfinity F) :=
    (IsEmbedding.of_leftInverse (fun _ => rfl) continuous_fst
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : KPSmoothActualFlowData.GInfinity F => (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ))))).t2Space
  let Γ := Ga F ζ hζ hF U A i
  letI : DiscreteTopology Γ := restricted_discrete F ζ hζ hF U A i
  have hclosed : IsClosed (Γ : Set (KPSmoothActualFlowData.GInfinity F)) := Subgroup.isClosed_of_discreteTopology
  letI : Countable Γ := (hclosed.isLindelof.countable_of_isDiscrete
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).to_subtype
  letI : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  haveI : ProperlyDiscontinuousSMul Γ (KPSmoothActualFlowData.GInfinity F) := by
    have hstab : MulAction.stabilizer (KPSmoothActualFlowData.GInfinity F) (1 : KPSmoothActualFlowData.GInfinity F) = ⊥ := by
      ext g; simp [MulAction.mem_stabilizer_iff]
    apply KPArithmeticAction.properlyDiscontinuous_of_section (1 : KPSmoothActualFlowData.GInfinity F) id
      continuous_id (fun x => by simp)
    rw [hstab]
    exact isCompact_singleton
  have hfree : ∀ᵐ x ∂(Measure.count : Measure (KPSmoothActualFlowData.GInfinity F)),
      ∀ g : Γ, g • x = x → g = 1 := by
    apply Filter.Eventually.of_forall
    intro x g hg
    change g.val * x = x at hg
    apply Subtype.ext
    exact mul_right_cancel (hg.trans (one_mul x).symm)
  obtain ⟨D, hD, hfund⟩ :=
    KPCuspChart.SectionConstruction.measurable_fundamental_domain_of_properly_discontinuous_ae_free
      (H := Γ) Measure.count hfree
  refine ⟨hclosed, inferInstance, D, hD, ?_⟩
  intro x
  obtain ⟨g, hg⟩ := Measure.ae_count_iff.mp hfund.ae_covers x
  refine ⟨g, hg, ?_⟩
  intro a ha
  by_contra hne
  have hd := hfund.aedisjoint (show a⁻¹ ≠ g⁻¹ from fun h => hne (inv_injective h))
  have hempty : a⁻¹ • D ∩ g⁻¹ • D = ∅ := Measure.count_eq_zero_iff.mp hd
  have hx : x ∈ a⁻¹ • D ∩ g⁻¹ • D := by
    constructor
    · exact ⟨a • x, ha, by simp⟩
    · exact ⟨g • x, hg, by simp⟩
  rw [hempty] at hx
  exact hx

end DedekindZetaZeroFree.KPActualComponentHaarSources

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ComponentProductTiling
section







noncomputable section
open scoped Classical NumberField ENNReal NNReal Pointwise
open MeasureTheory Function

namespace DedekindZetaZeroFree.KPActualComponentHaarSources.ProductDisintegration
open KPMsFixedHaar

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingLift → tilingLift
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingArch → tilingArch
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingRational → tilingRational
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingLift_finite → tilingLift_finite
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_arch_m → tiling_arch_m
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_finite_m → tiling_finite_m
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_preserve_base → tiling_preserve_base
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming actual_product_splitting → actual_product_splitting
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_central_base → tiling_central_base
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_orbit_base → tiling_orbit_base
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingRational_surjective → tilingRational_surjective
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_overlap_primitive → tiling_overlap_primitive
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingArch_injective → tilingArch_injective
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_projection_mem → tiling_projection_mem
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_projection_cover → tiling_projection_cover
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_quotient_invariant → tiling_quotient_invariant

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem component_measurable
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount) : MeasurableSet (C F ζ hζ hF U A i) := by
  have he : C F ζ hζ hF U A i = A.components '' Set.range
      (fun y : KPCuspSiegel.OrbitQuotient F (Gi F ζ hζ hF U A i) =>
        (⟨i, y⟩ : Σ j : Fin A.componentCount,
          KPCuspSiegel.OrbitQuotient F (Gi F ζ hζ hF U A j))) := by
    ext x
    simp only [C, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨i, y⟩, ⟨y, rfl⟩, A.components_formula i y⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, (A.components_formula i y).symm⟩
  rw [he]
  exact (A.components.isOpenMap _ isOpen_range_sigmaMk).measurableSet

private theorem finiteOrbit_measurable
    (U : Level F ζ hζ) (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    MeasurableSet (KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  have hs : KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g =
      ⋃ ε : rootsOfUnity 3 F,
        (fun u => KPCuspGenuineMonodromy.central F ζ hζ ε * g * u) ''
          (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) := by
    ext c
    simp only [KPCuspGenuineMonodromy.finiteOrbit, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨ε, u, rfl⟩
      exact ⟨ε, u, u.property, rfl⟩
    · rintro ⟨ε, u, hu, rfl⟩
      exact ⟨ε, ⟨u, hu⟩, rfl⟩
  rw [hs]
  exact MeasurableSet.iUnion fun ε =>
    ((Homeomorph.mulLeft (KPCuspGenuineMonodromy.central F ζ hζ ε * g)).isOpenMap _
      U.toOpenSubgroup.isOpen).measurableSet

private theorem tiling_normalize_ae
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount)
    (D : Set (KPSmoothActualFlowData.GInfinity F))
    (a : KPSmoothActualFlowData.GInfinity F)
    (ha : ∃ γ : Ga F ζ hζ hF U A i, γ.val * a ∈ D)
    (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) (hb : b ∈ B F ζ hζ hF U A i) :
    ∃ δ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ,
      δ.val * m F ζ hζ (a,b) ∈ m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i) := by
  obtain ⟨γ,hγ⟩ := ha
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

private theorem ae_domain_no_overlap {H X : Type*} [Group H] [Countable H]
    [MulAction H X] [MeasurableSpace X] (μ : Measure X) (D : Set X)
    (hD : IsFundamentalDomain H D μ) :
    ∀ᵐ x ∂μ, ∀ α : H, x ∈ D → α • x ∈ D → α = 1 := by
  apply ae_all_iff.mpr
  intro α
  by_cases hα : α = 1
  · exact Filter.Eventually.of_forall fun _ _ _ => hα
  have hd := hD.aedisjoint (show α⁻¹ ≠ 1 by simpa using hα)
  have hn : ∀ᵐ x ∂μ, x ∉ α⁻¹ • D ∩ D := measure_eq_zero_iff_ae_notMem.mp (by simpa only [one_smul] using hd.eq)
  filter_upwards [hn] with x hx hxD hαx
  exact False.elim (hx ⟨Set.mem_smul_set.mpr ⟨α • x, hαx, by simp⟩, hxD⟩)

theorem product_domain_partial_fundamental
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (i : Fin A.componentCount)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure]
    (hproduct : Measure.map (m F ζ hζ) (R.archHaar.prod ν) = R.adelicHaar)
    (D : Set (KPSmoothActualFlowData.GInfinity F))
    (hDm : MeasurableSet D)
    (hD : IsFundamentalDomain (Ga F ζ hζ hF U A i) D R.archHaar) :
    MeasurableSet (P.projection U ⁻¹' C F ζ hζ hF U A i) ∧
    MeasurableSet (m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)) ∧
    m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i) ⊆
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹'
        (P.projection U ⁻¹' C F ζ hζ hF U A i) ∧
    IsFundamentalDomain (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
      (m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i))
      (R.adelicHaar.restrict (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹'
        (P.projection U ⁻¹' C F ζ hζ hF U A i))) := by
  letI := R.arch_isHaar
  letI := R.adelic_isHaar
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  obtain ⟨e, he⟩ := actual_product_splitting F ζ hζ
  letI : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := e.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isOpenQuotientMap_snd (X := KPSmoothActualFlowData.GInfinity F)).locallyCompactSpace
  letI : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := e.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
  letI : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
  letI : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) := by
    have hΓ := ActualQuotient.actual_rational_closed_discrete F ζ hζ
    exact (IsLindelof.countable_of_isDiscrete hΓ.1.isLindelof hΓ.2).to_subtype
  letI : Countable (Ga F ζ hζ hF U A i) := by
    obtain ⟨hc, hd, _⟩ := actual_component_arch_group_selector F ζ hζ hF U A i
    exact (hc.isLindelof.countable_of_isDiscrete
      (SetLike.isDiscrete_iff_discreteTopology.mpr hd)).to_subtype
  have hem : MeasurableEmbedding (m F ζ hζ) := by
    have heq : m F ζ hζ = e := by
      funext p
      exact (he p.1 p.2).symm
    rw [heq]
    exact e.toHomeomorph.measurableEmbedding
  have hTm : MeasurableSet (P.projection U ⁻¹' C F ζ hζ hF U A i) :=
    (component_measurable F ζ hζ hF U A i).preimage (P.continuous U).measurable
  have hT : MeasurableSet (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹'
      (P.projection U ⁻¹' C F ζ hζ hF U A i)) :=
    hTm.preimage (show Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
      from continuous_quot_mk).measurable
  have hSm : MeasurableSet (m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)) :=
    hem.measurableSet_image.mpr
      (hDm.prod (finiteOrbit_measurable F ζ hζ U (A.representative i)))
  let good := fun a : KPSmoothActualFlowData.GInfinity F =>
    (∃ α : Ga F ζ hζ hF U A i, α.val * a ∈ D) ∧
      ∀ α : Ga F ζ hζ hF U A i, a ∈ D → α.val * a ∈ D → α = 1
  have hgood : ∀ᵐ a ∂ R.archHaar, good a :=
    hD.ae_covers.and (ae_domain_no_overlap R.archHaar D hD)
  have hgoodAdelic : ∀ᵐ x ∂ R.adelicHaar,
      good (KPSmoothLocalQuotientCharts.archProjection F ζ hζ x) := by
    rw [← hproduct, hem.ae_map_iff]
    have hp := (Measure.quasiMeasurePreserving_fst (μ := R.archHaar) (ν := ν)).ae hgood
    filter_upwards [hp] with x hx
    rcases x with ⟨a, b⟩
    simpa only [tiling_arch_m] using hx
  have hgoodTrans : ∀ᵐ x ∂ R.adelicHaar,
      ∀ δ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ,
        good (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (δ.val * x)) := by
    apply ae_all_iff.mpr
    intro δ
    exact (measurePreserving_mul_left R.adelicHaar δ.val).quasiMeasurePreserving.ae hgoodAdelic
  refine ⟨hTm, hSm, ?_, hSm.nullMeasurableSet, ?_, ?_⟩
  · rintro x ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
    exact tiling_projection_mem F ζ hζ U P (A.representative i) b a hb
  · apply (ae_restrict_iff' hT).mpr
    filter_upwards [hgoodTrans] with x hx hxT
    obtain ⟨⟨a,c⟩, hc⟩ := e.surjective x
    have he' : m F ζ hζ (a,c) = x := (he a c).symm.trans hc
    rw [← he'] at hxT ⊢
    obtain ⟨δ,u,hδ⟩ := tiling_projection_cover F ζ hζ U P (A.representative i) c a hxT
    obtain ⟨⟨v,b⟩,hb⟩ := e.surjective
      (tilingLift F ζ hζ δ * m F ζ hζ (a,c))
    have hb' : m F ζ hζ (v,b) = tilingLift F ζ hζ δ * m F ζ hζ (a,c) :=
      (he v b).symm.trans hb
    have hbase := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hb'
    rw [tiling_finite_m,map_mul,tilingLift_finite,tiling_finite_m] at hbase
    have hbB : b ∈ B F ζ hζ hF U A i :=
      (tiling_orbit_base F ζ hζ U (A.representative i) b).mpr ⟨u,hbase.trans hδ⟩
    have hv : good v := by
      have hg := hx (tilingRational F ζ hζ δ)
      change good (KPSmoothLocalQuotientCharts.archProjection F ζ hζ
        (tilingLift F ζ hζ δ * x)) at hg
      rw [← he', ← hb', tiling_arch_m] at hg
      exact hg
    obtain ⟨ρ,hρ⟩ := tiling_normalize_ae F ζ hζ hF U A i D v hv.1 b hbB
    rw [hb'] at hρ
    refine ⟨ρ * tilingRational F ζ hζ δ, ?_⟩
    change (ρ.val * tilingLift F ζ hζ δ) * m F ζ hζ (a,c) ∈ _
    simpa only [mul_assoc] using hρ
  · intro γ η hne
    apply measure_eq_zero_iff_ae_notMem.mpr
    have hg := ae_restrict_of_ae (s := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹'
      (P.projection U ⁻¹' C F ζ hζ hF U A i)) hgoodTrans
    filter_upwards [hg] with x hx hxBoth
    obtain ⟨y,hyS,hye⟩ := Set.mem_smul_set.mp hxBoth.1
    obtain ⟨z,hzS,hze⟩ := Set.mem_smul_set.mp hxBoth.2
    have heq := hze.trans hye.symm
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hyS
    obtain ⟨⟨v,c⟩,⟨hv,hc⟩,rfl⟩ := hzS
    have hga : good a := by
      have hg := hx γ⁻¹
      change good (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (γ.val⁻¹ * x)) at hg
      change γ.val * m F ζ hζ (a,b) = x at hye
      rw [← hye, inv_mul_cancel_left, tiling_arch_m] at hg
      exact hg
    obtain ⟨δ,rfl⟩ := tilingRational_surjective F ζ hζ γ
    obtain ⟨θ,rfl⟩ := tilingRational_surjective F ζ hζ η
    have hh : tilingLift F ζ hζ (θ⁻¹ * δ) * m F ζ hζ (a,b) =
        m F ζ hζ (v,c) := by
      change tilingLift F ζ hζ θ * m F ζ hζ (v,c) =
        tilingLift F ζ hζ δ * m F ζ hζ (a,b) at heq
      rw [map_mul,map_inv,mul_assoc, ← heq]
      group
    have hhf := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hh
    rw [map_mul,tilingLift_finite,tiling_finite_m,tiling_finite_m] at hhf
    have hδ : θ⁻¹ * δ ∈ Gi F ζ hζ hF U A i :=
      tiling_overlap_primitive F ζ hζ U (A.representative i) b c _ hb hc hhf
    let α : Ga F ζ hζ hF U A i :=
      ⟨tilingArch F ζ hζ (θ⁻¹ * δ), ⟨θ⁻¹ * δ,hδ,rfl⟩⟩
    have hha := congrArg (KPSmoothLocalQuotientCharts.archProjection F ζ hζ) hh
    rw [map_mul,tiling_arch_m,tiling_arch_m] at hha
    have hα : α.val * a ∈ D := by
      change KPSmoothLocalQuotientCharts.archProjection F ζ hζ
        (tilingLift F ζ hζ (θ⁻¹ * δ)) * a ∈ D
      rw [hha]
      exact hv
    have hα1 : α = 1 := hga.2 α ha hα
    have harch : tilingArch F ζ hζ (θ⁻¹ * δ) = tilingArch F ζ hζ 1 := by
      simpa [α] using congrArg Subtype.val hα1
    have hr : θ⁻¹ * δ = 1 := tilingArch_injective F ζ hζ harch
    have hδθ : δ = θ := by
      have hh' := congrArg (fun k => θ * k) hr
      simpa [mul_assoc] using hh'
    exact hne (congrArg (tilingRational F ζ hζ) hδθ)

end DedekindZetaZeroFree.KPActualComponentHaarSources.ProductDisintegration

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ArchimedeanFundamentalDomain
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPActualComponentHaarSources.ProductDisintegration
open KPMsFixedHaar

theorem primitive_arch_group_domain
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (i : Fin A.componentCount)
    (μ : Measure (KPSmoothActualFlowData.GInfinity F)) [μ.IsHaarMeasure] :
    ∃ D : Set (KPSmoothActualFlowData.GInfinity F),
      MeasurableSet D ∧ IsFundamentalDomain (Ga F ζ hζ hF U A i) D μ := by
  obtain ⟨-, -, D, hDm, huniq⟩ :=
    actual_component_arch_group_selector F ζ hζ hF U A i
  refine ⟨D, hDm, IsFundamentalDomain.mk' hDm.nullMeasurableSet fun x => ?_⟩
  obtain ⟨γ, hγ, hu⟩ := huniq x
  refine ⟨γ, ?_, ?_⟩
  · show γ • x ∈ D
    rw [Subgroup.smul_def]; exact hγ
  · intro a ha
    exact hu a (by rw [Subgroup.smul_def] at ha; exact ha)

end DedekindZetaZeroFree.KPActualComponentHaarSources.ProductDisintegration

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicComponents.ProductDisintegration
section








noncomputable section
open scoped Classical NumberField ENNReal NNReal Pointwise
open MeasureTheory Function

namespace DedekindZetaZeroFree.KPActualComponentHaarSources

open KPMsFixedHaar

set_option backward.isDefEq.respectTransparency false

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

 theorem archFiniteEquiv_for_productHaar :
    ∃ e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ*
      KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ,
      ∀ a c, e (a, c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e, he, hrest⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hf := actual_finiteSubgroup_eq F ζ hζ
  change ∃ e : (PGLComplex.AdelicSlicesRaw.ArchGroup F ×
    KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* _, _
  rw [← hf]
  exact ⟨e, he⟩

private theorem actual_product_haar
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) :
    ∃ ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ), ν.IsHaarMeasure ∧
      Measure.map (m F ζ hζ) (R.archHaar.prod ν) = R.adelicHaar := by
  letI := R.adelic_isHaar
  letI := R.arch_isHaar
  have hf := actual_finiteSubgroup_eq F ζ hζ
  change ∃ ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ), ν.IsHaarMeasure ∧
    Measure.map (fun p : KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2.val)
        (R.archHaar.prod ν) = R.adelicHaar
  rw [← hf]
  exact PGLComplex.AdelicSlicesRaw.productHaarTransport F ζ hζ R.adelicHaar R.archHaar

private theorem actual_finiteOrbit_compact_open
    (U : Level F ζ hζ) (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    IsCompact (KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g) ∧
      IsOpen (KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  have hs : KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g =
      ⋃ ε : rootsOfUnity 3 F,
        (fun u => KPCuspGenuineMonodromy.central F ζ hζ ε * g * u) ''
          (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) := by
    ext c
    simp only [KPCuspGenuineMonodromy.finiteOrbit, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨ε, u, rfl⟩
      exact ⟨ε, u, u.property, rfl⟩
    · rintro ⟨ε, u, hu, rfl⟩
      exact ⟨ε, ⟨u, hu⟩, rfl⟩
  rw [hs]
  constructor
  · exact isCompact_iUnion fun ε => U.isCompact.image (continuous_const.mul continuous_id)
  · exact isOpen_iUnion fun ε => (Homeomorph.mulLeft _).isOpenMap _ U.toOpenSubgroup.isOpen

 theorem actual_finiteOrbit_positive_finite
    (U : Level F ζ hζ) (g : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure] :
    MeasurableSet (KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g) ∧
      0 < ν (KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g) ∧
      ν (KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g) < ⊤ := by
  obtain ⟨hcompact, hopen⟩ := actual_finiteOrbit_compact_open F ζ hζ U g
  have hnonempty : (KPCuspGenuineMonodromy.finiteOrbit F ζ hζ U g).Nonempty := by
    refine ⟨KPCuspGenuineMonodromy.central F ζ hζ 1 * g * 1, 1, 1, rfl⟩
  exact ⟨hopen.measurableSet, hopen.measure_pos ν hnonempty, hcompact.measure_lt_top⟩

theorem actual_component_product_disintegration
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : Level F ζ hζ) (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : SphericalTransport F ζ hζ) (i : Fin A.componentCount) :
    ∃ ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ), ν.IsHaarMeasure ∧
      Measure.map (m F ζ hζ) (R.archHaar.prod ν) = R.adelicHaar ∧
      ∃ D : Set (KPSmoothActualFlowData.GInfinity F),
        MeasurableSet D ∧
        IsFundamentalDomain (Ga F ζ hζ hF U A i) D R.archHaar ∧
        MeasurableSet (B F ζ hζ hF U A i) ∧
        0 < ν (B F ζ hζ hF U A i) ∧ ν (B F ζ hζ hF U A i) < ⊤ ∧
        R.quotientHaar.restrict (P.projection U ⁻¹' C F ζ hζ hF U A i) =
          Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘ m F ζ hζ)
            ((R.archHaar.restrict D).prod (ν.restrict (B F ζ hζ hF U A i))) := by
  obtain ⟨ν, hν, hproduct⟩ := actual_product_haar F ζ hζ R
  letI := hν
  obtain ⟨hBm, hBpositive, hBfinite⟩ :=
    actual_finiteOrbit_positive_finite F ζ hζ U (A.representative i) ν
  letI := R.arch_isHaar
  letI := R.adelic_isHaar
  obtain ⟨D, hDm, hD⟩ :=
    ProductDisintegration.primitive_arch_group_domain F ζ hζ hF U A i R.archHaar
  obtain ⟨hT, hSm, hSsub, hS⟩ :=
    ProductDisintegration.product_domain_partial_fundamental
      F ζ hζ hF U A R P i ν hproduct D hDm hD
  refine ⟨ν, hν, hproduct, D, hDm, hD, hBm, hBpositive, hBfinite, ?_⟩
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) := by
    have hΓ := ActualQuotient.actual_rational_closed_discrete F ζ hζ
    exact (IsLindelof.countable_of_isDiscrete hΓ.1.isLindelof hΓ.2).to_subtype
  have hq : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    (show Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) from
      continuous_quot_mk).measurable
  have hqi : ∀ (γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) y,
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (γ • y) =
        KPSmoothLocalQuotientCharts.quotientMap F ζ hζ y := by
    intro γ y
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simpa [Subgroup.smul_def, mul_assoc] using γ.property
  have hcompare := ProductDisintegration.quotient_restrict_of_partial_domain
    R.adelicHaar R.domain R.domain_measurable R.domain_fundamental
    (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) hq hqi
    (P.projection U ⁻¹' C F ζ hζ hF U A i) hT
    (m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)) hSm hSsub hS
  rw [R.quotient_normalization] at hcompare
  rw [hcompare]
  obtain ⟨e, he⟩ := archFiniteEquiv_for_productHaar F ζ hζ
  letI : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := e.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
  letI : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
  letI : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  letI : BorelSpace (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := inferInstance
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isOpenQuotientMap_snd (X := KPSmoothActualFlowData.GInfinity F)).locallyCompactSpace
  letI : SFinite ν := inferInstance
  have hem : MeasurableEmbedding (m F ζ hζ) := by
    have heq : m F ζ hζ = e := by
      funext p
      exact (he p.1 p.2).symm
    rw [heq]
    exact e.toHomeomorph.measurableEmbedding
  have hrestrict : R.adelicHaar.restrict (m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)) =
      Measure.map (m F ζ hζ)
        ((R.archHaar.restrict D).prod (ν.restrict (B F ζ hζ hF U A i))) := by
    rw [← hproduct, hem.restrict_map, hem.injective.preimage_image, Measure.prod_restrict]
  rw [hrestrict, Measure.map_map hq hem.measurable]

end DedekindZetaZeroFree.KPActualComponentHaarSources

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.MultiplicativeBalancedTilingAndIntegration
section










open MeasureTheory
open scoped nonZeroDivisors ENNReal

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

local instance : MeasurableSpace A.G1 := borel _
local instance : BorelSpace A.G1 := ⟨rfl⟩

theorem exists_multiplicative_quotient_balanced_tiling :
    ∃ (K_bal D : Set A.G1), IsCompact K_bal ∧
      (∀ y : A.G1, ∃ γ : A.Gamma1, (γ : A.G1) * y ∈ K_bal) ∧
      MeasurableSet D ∧ IsCompact (closure D) ∧ D ⊆ K_bal ∧
      (∀ y : A.G1, ∃! γ : A.Gamma1, (γ : A.G1) * y ∈ D) := by
  obtain ⟨n, V, hV, hcover⟩ :=
    exists_finite_relativelyCompact_quotient_slices (G := A.G1) A.Gamma1
  obtain ⟨D, hDmeas, hDcomp, htiling⟩ :=
    exists_measurable_relativelyCompact_exact_transversal_of_finite_slices
      A.G1 A.Gamma1 n V (fun i => (hV i).1) (fun i => (hV i).2.1)
      (fun i => (hV i).2.2) hcover
  refine ⟨closure D, D, hDcomp, ?_, hDmeas, hDcomp, subset_closure, htiling⟩
  intro y
  obtain ⟨γ, hγ, _⟩ := htiling y
  exact ⟨γ, subset_closure hγ⟩

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ComplexRadialCoordinates
section







noncomputable section
namespace DedekindZetaZeroFree.SArithmeticData

open NumberField

variable {F : Type} [Field F] [NumberField F]

lemma radialSection_complex (A : SArithmeticData F) (w : InfinitePlace F) (t : ℝ) :
    InfinitePlace.Completion.extensionEmbedding w
      ((A.radialSection (Real.exp t) (Real.exp_pos t)).1 w : w.Completion) =
    (Real.exp (t / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℂ) := by
  change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w))
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
      ((Real.exp t ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℝ) : ℂ)) = _
  rw [RingEquiv.apply_symm_apply, ← Real.exp_mul]
  congr 2
  ring

lemma radialSection_complex_flow (A : SArithmeticData F) (w : InfinitePlace F)
    (t : ℝ) (z : w.Completionˣ) :
    Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom
      (z * (A.radialSection (Real.exp t) (Real.exp_pos t)).1 w) =
    KPCplxRotatedRapidDecay.logarithmicRadialFlow
      (t / (InfinitePlace.nrComplexPlaces F : ℝ))
      (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom z) := by
  apply Units.ext
  simp only [Units.coe_map, Units.val_mul, map_mul,
    KPCplxRotatedRapidDecay.logarithmicRadialFlow, Units.val_mk0]
  change InfinitePlace.Completion.extensionEmbedding w (z : w.Completion) *
    InfinitePlace.Completion.extensionEmbedding w
      ((A.radialSection (Real.exp t) (Real.exp_pos t)).1 w : w.Completion) =
    (Real.exp (t / (InfinitePlace.nrComplexPlaces F : ℝ) / 2) : ℂ) *
      InfinitePlace.Completion.extensionEmbedding w (z : w.Completion)
  rw [radialSection_complex]
  have ht : t / (2 * (InfinitePlace.nrComplexPlaces F : ℝ)) =
      t / (InfinitePlace.nrComplexPlaces F : ℝ) / 2 := by ring
  rw [ht, mul_comm]

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.StandardAdditiveCharacter
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.PrincipalOfKP

def standardCharacter (F : Type) [Field F] [NumberField F] :
    ContinuousAddChar (KPAdditiveQuotient F) where
  toFun x := (adelicTraceQuotientCharacter F x : ℂ)
  map_zero_eq_one' := by
    change ((adelicTraceQuotientCharacter F 0 : Circle) : ℂ) = 1
    rw [AddChar.map_zero_eq_one (adelicTraceQuotientCharacter F), Circle.coe_one]
  map_add_eq_mul' := by
    intro a b
    change ((adelicTraceQuotientCharacter F (a + b) : Circle) : ℂ) =
      (adelicTraceQuotientCharacter F a : ℂ) * (adelicTraceQuotientCharacter F b : ℂ)
    rw [AddChar.map_add_eq_mul (adelicTraceQuotientCharacter F) a b, Circle.coe_mul]
  continuous_toFun :=
    continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)
  unitary := fun a => Circle.norm_coe _

theorem standardCharacter_nontrivial (F : Type) [Field F] [NumberField F] :
    KPReflectionSpec.NontrivialCharacter (standardCharacter F) := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 (adelicTraceQuotientCharacter_ne_one F)
  refine ⟨x, ?_⟩
  intro h
  change ((adelicTraceQuotientCharacter F x : Circle) : ℂ) = 1 at h
  apply hx
  apply Subtype.ext
  rw [h, Circle.coe_one]

end DedekindZetaZeroFree.PrincipalOfKP

end

end
