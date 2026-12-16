-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0250
public import DZ436.P0241
public import DZ436.P0246
public import DZ436.P0253

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.LocalCompactHolomorphicModel
section









namespace DedekindZetaZeroFree.KPLocalPrincipalSeries

open scoped Valued
open ValuativeRel KPLocalStoneVonNeumann

noncomputable section

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

def residueCardinality : ℕ := Nat.card 𝓀[K]

def localAbs (y : Kˣ) : ℝ :=
  (residueCardinality K : ℝ) ^
    ((WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (y : K))) : ℤ) : ℝ)

private theorem residueCardinality_pos : 0 < (residueCardinality K : ℝ) := by
  exact_mod_cast Nat.card_pos

theorem localAbs_pos (y : Kˣ) : 0 < localAbs K y := by
  exact Real.rpow_pos_of_pos (residueCardinality_pos K) _

theorem localAbs_mul (x y : Kˣ) : localAbs K (x * y) = localAbs K x * localAbs K y := by
  unfold localAbs
  rw [Units.val_mul, map_mul, map_mul, WithZero.log_mul, Int.cast_add,
    Real.rpow_add (residueCardinality_pos K)]
  all_goals simp

theorem localAbs_one : localAbs K 1 = 1 := by
  simp [localAbs]

def normPower (y : Kˣ) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log (localAbs K y) : ℂ))

theorem normPower_entire (y : Kˣ) : Differentiable ℂ (normPower K y) := by
  exact (differentiable_id.mul_const _).cexp

 theorem normPower_one (s : ℂ) : normPower K 1 s = 1 := by
  simp [normPower, localAbs_one]

 theorem normPower_mul (x y : Kˣ) (s : ℂ) :
    normPower K (x * y) s = normPower K x s * normPower K y s := by
  simp [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos K x))
    (ne_of_gt (localAbs_pos K y)), mul_add, Complex.exp_add]

variable {K}
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]

structure LocalBorelData (T : LocalHeisenbergData H D) where
  B : Subgroup G
  projection : G →* Matrix.ProjGenLinGroup (Fin 2) K
  torus : H →* B
  torus_injective : Function.Injective torus
  torus_continuous : Continuous torus
  retract : B →* H
  retract_continuous : Continuous retract
  retract_torus : ∀ h : H, retract (torus h) = h
  upperRoot : Multiplicative K →* B
  upperRoot_continuous : Continuous upperRoot
  upperRoot_injective : Function.Injective upperRoot
  upperRoot_projection : ∀ t : Multiplicative K,
    projection (upperRoot t : G) = Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.n K (Multiplicative.toAdd t))
  retract_upperRoot : ∀ t : Multiplicative K, retract (upperRoot t) = 1
  borel_decomposition : ∀ b : B, ∃ t : Multiplicative K,
    b = torus (retract b) * upperRoot t
  coordinate : H →* Kˣ
  coordinate_continuous : Continuous coordinate
  torus_projection : ∀ h : H, projection (torus h : G) =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K (coordinate h) 1)
  cubeLift : Kˣ →* T.C
  cube_coordinate : ∀ y : Kˣ, coordinate (cubeLift y : H) = y ^ 3
  exceptional_cube : ∀ y : Kˣ,
    (T.ω (cubeLift y) : ℂ) = normPower K (y ^ 3) (1 / 6)
  liftedW : G
  liftedW_projection : projection liftedW =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w K)
  weyl : H ≃ₜ* H
  weyl_from_lift : ∀ h : H,
    (torus (weyl h) : G) = liftedW⁻¹ * (torus h : G) * liftedW
  weylCenter : T.C ≃* T.C
  weylCenter_coe : ∀ c : T.C, (weylCenter c : H) = weyl (c : H)
  weyl_cube : ∀ y : Kˣ, weylCenter (cubeLift y) = cubeLift y⁻¹

variable {T : LocalHeisenbergData H D}

def deltaHalf (A : LocalBorelData (K := K) (G := G) T) (b : A.B) : ℂ :=
  normPower K (A.coordinate (A.retract b)) (1 / 2)

def inducingScalar (A : LocalBorelData (K := K) (G := G) T)
    (s : ℂ) (b : A.B) : ℂ :=
  deltaHalf A b * normPower K (A.coordinate (A.retract b)) s

inductive Sign where
  | plus
  | minus
  deriving DecidableEq

def borelAction (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) : Representation ℂ A.B (InducedModule P) :=
  match ε with
  | .plus => (tau P).comp A.retract
  | .minus => (weylConjugate P A.weyl).comp A.retract

def inducingAction (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) (s : ℂ) :
    Representation ℂ A.B (InducedModule P) where
  toFun b := inducingScalar A s b • borelAction A P ε b
  map_one' := by simp [inducingScalar, deltaHalf, normPower_one]
  map_mul' x y := by
    ext v
    simp only [map_mul, inducingScalar, deltaHalf, normPower_mul,
      LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    congr 1
    ring

theorem upperRoot_trivial (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) (s : ℂ) (t : Multiplicative K)
    (v : InducedModule P) : inducingAction A P ε s (A.upperRoot t) v = v := by
  cases ε <;>
    simp [inducingAction, inducingScalar, deltaHalf, A.retract_upperRoot,
      normPower_one, borelAction]

def vectorRightTranslation {V : Type*} [AddCommGroup V] [Module ℂ V] :
    Representation ℂ G (G → V) where
  toFun g :=
    { toFun := fun f x => f (x * g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

def sectionSpace (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) (s : ℂ) :
    Submodule ℂ (G → InducedModule P) where
  carrier := {f | (∀ (b : A.B) (g : G),
    f ((b : G) * g) = inducingAction A P ε s b (f g)) ∧
    SmoothVector vectorRightTranslation f}
  zero_mem' := by
    exact ⟨by intro b g; simp, ⟨⊤, by simp⟩⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_⟩
    · intro b x
      simpa using congrArg₂ (· + ·) (hf.1 b x) (hg.1 b x)
    · exact (mem_smoothSubmodule _ _).mp ((smoothSubmodule _).add_mem
        ((mem_smoothSubmodule _ _).mpr hf.2) ((mem_smoothSubmodule _ _).mpr hg.2))
  smul_mem' := by
    intro c f hf
    refine ⟨?_, ?_⟩
    · intro b x
      simpa using congrArg (c • ·) (hf.1 b x)
    · exact (mem_smoothSubmodule _ _).mp ((smoothSubmodule _).smul_mem c
        ((mem_smoothSubmodule _ _).mpr hf.2))

theorem sectionSpace_stable (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) (s : ℂ) (g : G) :
    sectionSpace A P ε s ≤ Submodule.comap (vectorRightTranslation g)
      (sectionSpace A P ε s) := by
  intro f hf
  refine ⟨?_, ?_⟩
  · intro b x
    change f (((b : G) * x) * g) = inducingAction A P ε s b (f (x * g))
    rw [mul_assoc, hf.1 b (x * g)]
  · exact (mem_smoothSubmodule _ _).mp (smoothSubmodule_stable _ g
      ((mem_smoothSubmodule _ _).mpr hf.2))

def principalSeries (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) (s : ℂ) :
    Representation ℂ G (sectionSpace A P ε s) :=
  vectorRightTranslation.subrepresentation (sectionSpace A P ε s)
    (sectionSpace_stable A P ε s)

abbrev IPlus (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T) :=
  principalSeries A P .plus 0

abbrev IMinus (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T) :=
  principalSeries A P .minus 0

theorem principalSeries_smooth (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) (s : ℂ) :
    SmoothRepresentation (V := sectionSpace A P ε s) (principalSeries A P ε s) := by
  intro f
  obtain ⟨J, hJ⟩ := f.property.2
  exact ⟨J, fun j hj => Subtype.ext (hJ j hj)⟩

theorem uniformizer_weights (A : LocalBorelData (K := K) (G := G) T)
    (π : Kˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ)) :
    (T.ω (A.cubeLift π) : ℂ) = (((residueCardinality K : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) ∧
    deltaHalf A (A.torus (A.cubeLift π : H)) =
      (((residueCardinality K : ℝ) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) ∧
    (T.ω (A.weylCenter (A.cubeLift π)) : ℂ) =
      (((residueCardinality K : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hp : localAbs K π = (residueCardinality K : ℝ) ^ (-1 : ℝ) := by
    simp [localAbs, hπ]
  have hinv (y : Kˣ) : localAbs K y⁻¹ = (localAbs K y)⁻¹ := by
    have hm := localAbs_mul K y y⁻¹
    simp only [mul_inv_cancel, localAbs_one] at hm
    exact eq_inv_of_mul_eq_one_right hm.symm
  have hpow := KPLocalPrincipalSeriesNormWeights.absolute_pow (localAbs K)
    (localAbs_one K) (localAbs_mul K)
  have weights := KPLocalPrincipalSeriesNormWeights.cube_weights (residueCardinality_pos K)
  constructor
  · rw [A.exceptional_cube]
    simpa [normPower, hpow, hp] using weights.1
  constructor
  · simpa [deltaHalf, A.retract_torus, A.cube_coordinate, normPower, hpow, hp]
      using weights.2.1
  · rw [A.weyl_cube, A.exceptional_cube]
    simpa [normPower, hpow, hinv, hp] using weights.2.2

structure IwasawaData (A : LocalBorelData (K := K) (G := G) T) where
  compact : CompactOpenLevel G
  borelPart : G → A.B
  compactPart : G → compact.toOpenSubgroup
  decomposition : ∀ g : G, g = (borelPart g : G) * (compactPart g : G)
  borelPart_compact : ∀ k : compact.toOpenSubgroup, borelPart (k : G) = 1
  compactPart_compact : ∀ k : compact.toOpenSubgroup, compactPart (k : G) = k
  intersection_norm : ∀ b : A.B, (b : G) ∈ compact.toOpenSubgroup →
    localAbs K (A.coordinate (A.retract b)) = 1

omit [IsTopologicalGroup G] in
 theorem intersection_action (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign) (s : ℂ)
    (b : A.B) (hb : (b : G) ∈ I.compact.toOpenSubgroup) :
    inducingAction A P ε s b = inducingAction A P ε 0 b := by
  ext v
  simp [inducingAction, inducingScalar, deltaHalf, normPower,
    I.intersection_norm b hb]

 def compactLaws (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign) (s : ℂ) :=
  KPLocalPrincipalSeriesRaw.fixed_iwasawa_laws A.B I.compact.toOpenSubgroup
    (inducingAction A P ε 0) (inducingAction A P ε s) I.borelPart I.compactPart
    I.decomposition I.borelPart_compact I.compactPart_compact
    (intersection_action A P I ε s)

def compactPicture (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign) :
    Submodule ℂ (I.compact.toOpenSubgroup → InducedModule P) where
  carrier := {φ | (∀ (b : A.B) (k k' : I.compact.toOpenSubgroup),
    (k' : G) = (b : G) * (k : G) →
    φ k' = inducingAction A P ε 0 b (φ k)) ∧
    SmoothVector (vectorRightTranslation (G := I.compact.toOpenSubgroup)) φ}
  zero_mem' := by
    exact ⟨by intro b k k' h; simp, ⟨⊤, by simp⟩⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_⟩
    · intro b k k' h
      simpa using congrArg₂ (· + ·) (hf.1 b k k' h) (hg.1 b k k' h)
    · exact (mem_smoothSubmodule _ _).mp ((smoothSubmodule _).add_mem
        ((mem_smoothSubmodule _ _).mpr hf.2) ((mem_smoothSubmodule _ _).mpr hg.2))
  smul_mem' := by
    intro c f hf
    refine ⟨?_, ?_⟩
    · intro b k k' h
      simpa using congrArg (c • ·) (hf.1 b k k' h)
    · exact (mem_smoothSubmodule _ _).mp ((smoothSubmodule _).smul_mem c
        ((mem_smoothSubmodule _ _).mpr hf.2))

def extendCompact (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign) (s : ℂ) :
    compactPicture A P I ε →ₗ[ℂ] sectionSpace A P ε s where
  toFun φ := ⟨fun g => inducingAction A P ε s (I.borelPart g) (φ.val (I.compactPart g)),
    (compactLaws A P I ε s).2.2.2.1 φ.val φ.property⟩
  map_add' := by intros; apply Subtype.ext; funext g; simp
  map_smul' := by intros; apply Subtype.ext; funext g; simp

def restrictCompact (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign) (s : ℂ) :
    sectionSpace A P ε s →ₗ[ℂ] compactPicture A P I ε where
  toFun f := ⟨fun k => f.val (k : G),
    (compactLaws A P I ε s).2.2.2.2.1 f.val f.property⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def compactTrivialization (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign) (s : ℂ) :
    compactPicture A P I ε ≃ₗ[ℂ] sectionSpace A P ε s where
  toLinearMap := extendCompact A P I ε s
  invFun := restrictCompact A P I ε s
  left_inv := by
    intro φ
    apply Subtype.ext
    exact (compactLaws A P I ε s).2.2.2.2.2.1 φ.val
  right_inv := by
    intro f
    apply Subtype.ext
    exact (compactLaws A P I ε s).2.2.2.2.2.2.1 f.val f.property

def compactLevel (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel G) : Submodule ℂ (compactPicture A P I ε) where
  carrier := {φ | ∀ (j : J.toOpenSubgroup) (k k' : I.compact.toOpenSubgroup),
    (k' : G) = (k : G) * (j : G) → φ.val k' = φ.val k}
  zero_mem' := by intro j k k' h; rfl
  add_mem' := by
    intro f g hf hg j k k' h
    exact congrArg₂ (· + ·) (hf j k k' h) (hg j k k' h)
  smul_mem' := by
    intro c f hf j k k' h
    exact congrArg (c • ·) (hf j k k' h)

theorem compact_level_identification (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup)
    (s : ℂ) (φ : compactPicture A P I ε) :
    φ ∈ compactLevel A P I ε J ↔
      compactTrivialization A P I ε s φ ∈
        fixedSubmodule (principalSeries A P ε s) J.toOpenSubgroup := by
  change KPLocalPrincipalSeriesRaw.CompactFixed I.compact.toOpenSubgroup J.toOpenSubgroup φ.val ↔ _
  rw [(compactLaws A P I ε s).2.2.2.2.2.2.2 J.toOpenSubgroup hJ φ.val φ.property]
  constructor
  · intro hh j
    apply Subtype.ext
    exact hh j
  · intro hh j
    exact congrArg Subtype.val (hh j)

 def coordinateEvaluation (P : Polarization T) (h : H) :
    InducedModule P →ₗ[ℂ] ℂ where
  toFun v := v.val h
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

 theorem inducing_coordinate_entire
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (ε : Sign) (h : H) (b : A.B) (v : InducedModule P) :
    Differentiable ℂ (fun s => coordinateEvaluation P h (inducingAction A P ε s b v)) := by
  have hh := ((normPower_entire K (A.coordinate (A.retract b))).const_mul
    (deltaHalf A b)).mul_const ((borelAction A P ε b v).val h)
  change Differentiable ℂ (fun s =>
    (deltaHalf A b * normPower K (A.coordinate (A.retract b)) s) *
      (borelAction A P ε b v).val h)
  exact hh

 def compactFiniteLaws (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup) (h : H) :=
  letI := tau_moduleFinite T P
  KPLocalPrincipalSeriesRaw.finite_level_and_holomorphic A.B
    I.compact.toOpenSubgroup J.toOpenSubgroup (inducingAction A P ε 0)
    I.compact.isCompact hJ (inducingAction A P ε) I.borelPart I.compactPart
    (coordinateEvaluation P h) (inducing_coordinate_entire A P ε h)

theorem compact_level_finite (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup) :
    Module.Finite ℂ (compactLevel A P I ε J) := by
  let ev : compactLevel A P I ε J →ₗ[ℂ]
      KPLocalPrincipalSeriesRaw.compactFixedSpace A.B I.compact.toOpenSubgroup
        J.toOpenSubgroup (inducingAction A P ε 0) :=
    { toFun := fun φ => ⟨φ.val.val, φ.val.property, φ.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hev : Function.Injective ev := by
    intro φ ψ hh
    change (⟨φ.val.val, φ.val.property, φ.property⟩ :
      KPLocalPrincipalSeriesRaw.compactFixedSpace A.B I.compact.toOpenSubgroup
        J.toOpenSubgroup (inducingAction A P ε 0)) =
      ⟨ψ.val.val, ψ.val.property, ψ.property⟩ at hh
    have he := congrArg (fun f : KPLocalPrincipalSeriesRaw.compactFixedSpace A.B
      I.compact.toOpenSubgroup J.toOpenSubgroup (inducingAction A P ε 0) => f.val) hh
    exact Subtype.ext (Subtype.ext he)
  exact (compactFiniteLaws A P I ε J hJ 1).1 ev hev

theorem compact_level_holomorphic (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup)
    (φ : compactLevel A P I ε J) (g x : G) (h : H) :
    Differentiable ℂ (fun s : ℂ =>
      (principalSeries A P ε s g
        (compactTrivialization A P I ε s (φ : compactPicture A P I ε))).val x |>.val h) := by
  exact (compactFiniteLaws A P I ε J hJ h).2
    ⟨φ.val.val, φ.val.property, φ.property⟩ g x

end

end DedekindZetaZeroFree.KPLocalPrincipalSeries

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CovariantFunctionsWithCompactRepresentatives
section






open scoped Pointwise Topology
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport.OpenCellSmoothnessSteps
open KPLocalPrincipalSeries
noncomputable section
set_option autoImplicit false

theorem covariant_smooth_of_compact_representatives
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V]
    (B : Subgroup G) (ρ : Representation ℂ B V) (f : G → V)
    (hcov : ∀ (b : B) (g : G), f ((b : G) * g) = ρ b (f g))
    (hlc : IsLocallyConstant f)
    (C : Set G) (hC : IsCompact C)
    (hrep : ∀ g : G, f g ≠ 0 →
      ∃ (b : B) (c : G), c ∈ C ∧ g = (b : G) * c) :
    SmoothVector vectorRightTranslation f := by

  have hA : IsOpen {p : G × G | f p.1 = f p.2} := by
    have heq : {p : G × G | f p.1 = f p.2}
        = ⋃ v : V, (f ⁻¹' {v}) ×ˢ (f ⁻¹' {v}) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨f p.1, rfl, h.symm⟩
      · rintro ⟨v, h1, h2⟩; rw [h1, h2]
    rw [heq]
    exact isOpen_iUnion fun v => (hlc {v}).prod (hlc {v})

  have hφcont : Continuous fun p : G × G => (p.1 * p.2, p.1) :=
    (continuous_fst.mul continuous_snd).prodMk continuous_fst
  have hU : IsOpen {p : G × G | f (p.1 * p.2) = f p.1} :=
    hA.preimage hφcont

  obtain ⟨V, W, hVopen, hWopen, hCV, h1W, hVW⟩ :=
    generalized_tube_lemma hC (isCompact_singleton (x := (1 : G))) hU
      (by
        rintro p ⟨hc, hy⟩
        simp only [Set.mem_singleton_iff] at hy
        simp only [Set.mem_setOf_eq]
        rw [hy, mul_one])
  have hWc : ∀ c ∈ C, ∀ w ∈ W, f (c * w) = f c := by
    intro c hc w hw
    exact hVW (show (c, w) ∈ V ×ˢ W from ⟨hCV hc, hw⟩)

  have hstab : W ∩ W⁻¹ ⊆ (Representation.stabilizer vectorRightTranslation f : Set G) := by
    intro j hj
    change j ∈ Representation.stabilizer vectorRightTranslation f
    rw [Representation.mem_stabilizer]
    ext x
    change f (x * j) = f x
    have hj1 : j ∈ W := hj.1
    have hj2 : j⁻¹ ∈ W := hj.2
    by_cases hx : f x = 0
    ·
      rw [hx]
      by_contra hne
      obtain ⟨b, c, hcC, hxj⟩ := hrep (x * j) hne
      have hx1 : x = (b : G) * (c * j⁻¹) := by
        calc x = x * j * j⁻¹ := by group
          _ = ((b : G) * c) * j⁻¹ := by rw [hxj]
          _ = (b : G) * (c * j⁻¹) := by group
      have hcw : f (c * j⁻¹) = f c := hWc c hcC (j⁻¹) hj2
      have hthis : f x = f (x * j) := by
        calc f x = f ((b : G) * (c * j⁻¹)) := by rw [hx1]
          _ = ρ b (f (c * j⁻¹)) := hcov b (c * j⁻¹)
          _ = ρ b (f c) := by rw [hcw]
          _ = f ((b : G) * c) := (hcov b c).symm
          _ = f (x * j) := by rw [hxj]
      rw [hx] at hthis
      exact hne hthis.symm
    ·
      obtain ⟨b, c, hcC, hxc⟩ := hrep x hx
      calc f (x * j) = f ((b : G) * (c * j)) := by rw [hxc, mul_assoc]
        _ = ρ b (f (c * j)) := hcov b (c * j)
        _ = ρ b (f c) := by rw [hWc c hcC j hj1]
        _ = f ((b : G) * c) := (hcov b c).symm
        _ = f x := by rw [hxc]

  have h1W' : (1 : G) ∈ W := h1W (Set.mem_singleton 1)
  have hJmem : (Representation.stabilizer vectorRightTranslation f : Set G) ∈ 𝓝 (1 : G) :=
    Filter.mem_of_superset
      ((hWopen.inter hWopen.inv).mem_nhds ⟨h1W', by simpa using h1W'⟩) hstab
  have hJopen : IsOpen (Representation.stabilizer vectorRightTranslation f : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ hJmem
  exact ⟨⟨Representation.stabilizer vectorRightTranslation f, hJopen⟩,
    fun j hj => Representation.mem_stabilizer.mp hj⟩

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport.OpenCellSmoothnessSteps

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ExceptionalFactorSeparation
section






namespace DedekindZetaZeroFree.KPJacquetExceptionalFactorSeparation

open scoped Valued MonoidAlgebra
open ValuativeRel KPLocalStoneVonNeumann KPLocalPrincipalSeries

noncomputable section

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

abbrev factorPlus (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T) :
    Representation ℂ H (InducedModule P) :=
  (inducingAction A P .plus 0).comp A.torus

abbrev factorMinus (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T) :
    Representation ℂ H (InducedModule P) :=
  (inducingAction A P .minus 0).comp A.torus

theorem residue_cardinality_gt_one : 1 < residueCardinality K := by
  exact Finite.one_lt_card

 def scalarSubrepresentationOrderIso
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ σ : Representation ℂ H V) (c : H → ℂ)
    (hc : ∀ h, c h ≠ 0) (he : ∀ h v, σ h v = c h • ρ h v) :
    Subrepresentation σ ≃o Subrepresentation ρ where
  toFun S := ⟨S.toSubmodule, fun h v hv => by
    have hm := S.toSubmodule.smul_mem (c h)⁻¹ (S.apply_mem_toSubmodule h hv)
    simpa [he, smul_smul, hc] using hm⟩
  invFun S := ⟨S.toSubmodule, fun h v hv => by
    rw [he]
    exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule h hv)⟩
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := by rfl

private theorem factor_action (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (ε : Sign) (h : H) (v : InducedModule P) :
    ((inducingAction A P ε 0).comp A.torus) h v =
      deltaHalf A (A.torus h) •
        (match ε with | .plus => tau P h v | .minus => weylConjugate P A.weyl h v) := by
  cases ε
  · change inducingScalar A 0 (A.torus h) • tau P (A.retract (A.torus h)) v = _
    simp [inducingScalar, normPower, A.retract_torus]
  · change inducingScalar A 0 (A.torus h) •
      weylConjugate P A.weyl (A.retract (A.torus h)) v = _
    simp [inducingScalar, normPower, A.retract_torus]

theorem exceptional_factors_simple
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T) :
    Nontrivial (InducedModule P) ∧
      (factorPlus A P).IsIrreducible ∧ (factorMinus A P).IsIrreducible := by
  have hirr := tau_irreducible T P
  letI : (tau P).IsIrreducible := hirr
  have hn : Nontrivial (InducedModule P) := by
    haveI : IsSimpleModule ℂ[H] (tau P).asModule := inferInstance
    exact IsSimpleModule.nontrivial ℂ[H] (tau P).asModule
  have hc : ∀ h : H, deltaHalf A (A.torus h) ≠ 0 := by
    intro h
    exact Complex.exp_ne_zero _
  have hw := (weyl_conjugate_properties T P A.weyl A.weylCenter
    A.weylCenter_coe).2.2.1
  exact ⟨hn,
    (scalarSubrepresentationOrderIso (tau P) (factorPlus A P)
      (fun h => deltaHalf A (A.torus h)) hc (factor_action A P .plus)).isSimpleOrder_iff.mpr hirr,
    (scalarSubrepresentationOrderIso (weylConjugate P A.weyl) (factorMinus A P)
      (fun h => deltaHalf A (A.torus h)) hc (factor_action A P .minus)).isSimpleOrder_iff.mpr hw⟩

theorem exceptional_cube_weights
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T) (π : Kˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ)) :
    (∀ v : InducedModule P, factorPlus A P (A.cubeLift π : H) v =
      ((residueCardinality K : ℂ) ^ (-2 : ℤ)) • v) ∧
    (∀ v : InducedModule P, factorMinus A P (A.cubeLift π : H) v =
      ((residueCardinality K : ℂ) ^ (-1 : ℤ)) • v) := by
  obtain ⟨hp, hd, hm⟩ := uniformizer_weights A π hπ
  have hq : 0 < (residueCardinality K : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (residue_cardinality_gt_one (K := K)))
  have hw := (weyl_conjugate_properties T P A.weyl A.weylCenter
    A.weylCenter_coe).2.2.2.1
  constructor
  · intro v
    rw [factor_action A P .plus]
    change deltaHalf A (A.torus (A.cubeLift π : H)) • tau P (A.cubeLift π : H) v = _
    rw [tau_hasCentralCharacter T P]
    change deltaHalf A (A.torus (A.cubeLift π : H)) • ((T.ω (A.cubeLift π) : ℂ) • v) = _
    rw [hp, hd, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq]
    norm_num
  · intro v
    rw [factor_action A P .minus]
    change deltaHalf A (A.torus (A.cubeLift π : H)) •
      weylConjugate P A.weyl (A.cubeLift π : H) v = _
    rw [hw]
    change deltaHalf A (A.torus (A.cubeLift π : H)) •
      ((T.ω (A.weylCenter (A.cubeLift π)) : ℂ) • v) = _
    rw [hm, hd, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq]
    norm_num
    simp [Real.rpow_neg_one]

end

end DedekindZetaZeroFree.KPJacquetExceptionalFactorSeparation

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.UnramifiedSphericalImage
section






namespace DedekindZetaZeroFree.KPLocalGoodSphericalImage

open KPLocalStoneVonNeumann KPLocalPrincipalSeries
open scoped commutatorElement Valued
open ValuativeRel

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

def compactTorus (A : LocalBorelData (K := K) (G := G) T) (I : IwasawaData A) :
    Subgroup H :=
  (I.compact.toOpenSubgroup : Subgroup G).comap
    ((Subgroup.subtype A.B).comp A.torus)

structure UnramifiedCompactInducingData
    (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) : Prop where
  tame : (3 : 𝒪[K]) ∉ 𝓂[K]
  polarization_image : (compactTorus A I).map T.π = P.L
  character_trivial : ∀ u : compactTorus A I,
    ∀ hu : T.π (u : H) ∈ P.L, P.ωL ⟨(u : H), hu⟩ = 1
  compact_borel_retract : ∀ b : A.B,
    (b : G) ∈ I.compact.toOpenSubgroup → A.retract b ∈ compactTorus A I

private lemma orth_mem (P : Polarization T) (d : D)
    (hd : ∀ l ∈ P.L, T.pairing d l = 1) : d ∈ P.L := by
  have hsym (l : D) (hl : l ∈ P.L) : T.pairing l d = 1 := by
    have hh := T.alternating (d * l)
    simpa [map_mul, T.alternating, hd l hl] using hh
  let S : Set D := insert d (P.L : Set D)
  have hs (x : D) (hx : x ∈ S) (y : D) (hy : y ∈ S) : T.pairing x y = 1 := by
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact T.alternating _
    · exact hd y hy
    · exact hsym x hx
    · exact P.maximal.1 x hx y hy
  have hc : FinitePolarization.IsIsotropic T.pairing (Subgroup.closure S) := by
    intro x hx y hy
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      induction hy using Subgroup.closure_induction with
      | mem y hy => exact hs x hx y hy
      | one => simp
      | mul y z hy hz ihy ihz => simp [map_mul, ihy, ihz]
      | inv y hy ih => simp [map_inv, ih]
    | one => simp
    | mul x z hx hz ihx ihz => simp [map_mul, ihx, ihz]
    | inv x hx ih => simp [map_inv, ih]
  have he : Subgroup.closure S = P.L := P.maximal.2 _
    (fun l hl => Subgroup.subset_closure (Set.mem_insert_of_mem d hl)) hc
  rw [← he]
  exact Subgroup.subset_closure (Set.mem_insert d _)
private lemma fixed_support (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (h : UnramifiedCompactInducingData A P I)
    (v : InducedModule P) (hv : v ∈ fixedSubmodule (tau P) (compactTorus A I))
    (x : H) (hx : v.val x ≠ 0) : T.π x ∈ P.L := by
  apply orth_mem P
  intro l hl
  rw [← h.polarization_image] at hl
  obtain ⟨j, hj, rfl⟩ := Subgroup.mem_map.mp hl
  have hjL : T.π j ∈ P.L := by
    rw [← h.polarization_image]
    exact Subgroup.mem_map.mpr ⟨j, hj, rfl⟩
  have hr : v.val (x * j) = v.val x := congrArg (fun w : InducedModule P => w.val x) (hv ⟨j, hj⟩)
  have hl' : v.val (j * x) = v.val x := by
    rw [v.property ⟨j, hjL⟩ x]
    simp [h.character_trivial ⟨j, hj⟩ hjL]
  have hc := T.commutator_mem x j
  have hcL : T.π ⁅x, j⁆ ∈ P.L := by
    have : T.π ⁅x, j⁆ = 1 := by
      change ⁅x, j⁆ ∈ T.π.ker
      rw [T.quotient_kernel]
      exact hc
    rw [this]; exact P.L.one_mem
  have he : ⁅x, j⁆ * (j * x) = x * j := by
    simp [commutatorElement_def, mul_assoc]
  have heq := v.property ⟨⁅x, j⁆, hcL⟩ (j * x)
  rw [he, hr, hl'] at heq
  change v.val x = (P.ωL ⟨⁅x, j⁆, hcL⟩ : ℂ) * v.val x at heq
  rw [P.extends_center _ hc, T.commutator_pairing] at heq
  have hp : ((T.pairing (T.π x) (T.π j) : ℂˣ) : ℂ) = 1 := by
    apply (mul_right_cancel₀ hx)
    simpa using heq.symm
  apply Subtype.ext
  apply Units.ext
  exact hp

 def baseVector (P : Polarization T) : InducedModule P := by
  classical
  exact ⟨fun x => if hx : T.π x ∈ P.L then (P.ωL ⟨x, hx⟩ : ℂ) else 0, by
    classical
    intro a x
    by_cases hx : T.π x ∈ P.L
    · have hax : T.π ((a : H) * x) ∈ P.L := by
        rw [map_mul]; exact P.L.mul_mem a.property hx
      simp only [dif_pos hx, dif_pos hax]
      exact congrArg (fun u : ℂˣ => (u : ℂ)) (P.ωL.map_mul a ⟨x, hx⟩)
    · have hax : T.π ((a : H) * x) ∉ P.L := by
        rw [map_mul, P.L.mul_mem_cancel_left a.property]; exact hx
      simp only [dif_neg hx, dif_neg hax, mul_zero]⟩

 lemma baseVector_fixed (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (h : UnramifiedCompactInducingData A P I) :
    baseVector P ∈ fixedSubmodule (tau P) (compactTorus A I) := by
  classical
  intro j
  apply Subtype.ext
  funext x
  change (baseVector P).val (x * (j : H)) = (baseVector P).val x
  have hj : T.π (j : H) ∈ P.L := by
    rw [← h.polarization_image]
    exact Subgroup.mem_map.mpr ⟨j, j.property, rfl⟩
  by_cases hx : T.π x ∈ P.L
  · have hxj : T.π (x * (j : H)) ∈ P.L := by
      rw [map_mul]; exact P.L.mul_mem hx hj
    simp only [baseVector, dif_pos hx, dif_pos hxj]
    have hh := P.ωL.map_mul ⟨x, hx⟩ ⟨j, hj⟩
    change P.ωL ⟨x * (j : H), hxj⟩ = P.ωL ⟨x, hx⟩ * P.ωL ⟨j, hj⟩ at hh
    rw [hh, h.character_trivial j hj, mul_one]
  · have hxj : T.π (x * (j : H)) ∉ P.L := by
      rw [map_mul, P.L.mul_mem_cancel_right hj]; exact hx
    simp only [baseVector, dif_neg hx, dif_neg hxj]

 lemma fixed_vector_formula (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (h : UnramifiedCompactInducingData A P I)
    (v : InducedModule P) (hv : v ∈ fixedSubmodule (tau P) (compactTorus A I)) :
    v = v.val 1 • baseVector P := by
  classical
  apply Subtype.ext
  funext x
  by_cases hx : T.π x ∈ P.L
  · have hh := v.property ⟨x, hx⟩ 1
    simpa [baseVector, hx, mul_comm] using hh
  · have hz : v.val x = 0 := by
      by_contra hh
      exact hx (fixed_support A P I h v hv x hh)
    simp [baseVector, hx, hz]
 lemma baseVector_one (P : Polarization T) : (baseVector P).val 1 = 1 := by
  classical
  change (if hx : T.π 1 ∈ P.L then (P.ωL ⟨1, hx⟩ : ℂ) else 0) = 1
  rw [dif_pos (by simp)]
  change (P.ωL 1 : ℂ) = 1
  simp

theorem normalized_inducing_vector
    (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (_h : UnramifiedCompactInducingData A P I) :
    ∃! v : InducedModule P,
      v ∈ fixedSubmodule (tau P) (compactTorus A I) ∧ v.val 1 = 1 := by
  refine ⟨baseVector P, ⟨baseVector_fixed A P I _h, baseVector_one P⟩, ?_⟩
  intro v hv
  rw [fixed_vector_formula A P I _h v hv.1, hv.2, one_smul]

 lemma action_compact (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (b : A.B) (hb : (b : G) ∈ I.compact.toOpenSubgroup) (v : InducedModule P) :
    inducingAction A P .plus 0 b v = tau P (A.retract b) v := by
  change (inducingScalar A 0 b • borelAction A P .plus b) v = _
  have hs : inducingScalar A 0 b = 1 := by
    simp [inducingScalar, deltaHalf, normPower, I.intersection_norm b hb]
  rw [hs, one_smul]
  rfl

 def constantPicture (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (h : UnramifiedCompactInducingData A P I)
    (v : InducedModule P) (hv : v ∈ fixedSubmodule (tau P) (compactTorus A I)) :
    compactPicture A P I .plus :=
  ⟨fun _ => v, by
    constructor
    · intro b k k' he
      have hb : (b : G) ∈ I.compact.toOpenSubgroup := by
        have hb' : (b : G) = (k' : G) * (k : G)⁻¹ := by rw [he]; simp [mul_assoc]
        rw [hb']; exact I.compact.toOpenSubgroup.mul_mem k'.property
          (I.compact.toOpenSubgroup.inv_mem k.property)
      rw [action_compact A P I b hb v]
      exact (hv ⟨A.retract b, h.compact_borel_retract b hb⟩).symm
    · refine ⟨⊤, ?_⟩
      intro j hj
      apply funext
      intro k
      rfl⟩

 lemma constantPicture_level (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (h : UnramifiedCompactInducingData A P I)
    (v : InducedModule P) (hv : v ∈ fixedSubmodule (tau P) (compactTorus A I)) :
    constantPicture A P I h v hv ∈ compactLevel A P I .plus I.compact := by
  intro j k k' he; rfl

 lemma picture_constant (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (φ : compactPicture A P I .plus)
    (hφ : φ ∈ compactLevel A P I .plus I.compact)
    (k : I.compact.toOpenSubgroup) : φ.val k = φ.val 1 := by
  exact hφ k 1 k (by simp)

 lemma picture_fiber_fixed (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (φ : compactPicture A P I .plus)
    (hφ : φ ∈ compactLevel A P I .plus I.compact) :
    φ.val 1 ∈ fixedSubmodule (tau P) (compactTorus A I) := by
  intro j
  have hj : (A.torus (j : H) : G) ∈ I.compact.toOpenSubgroup := j.property
  let k : I.compact.toOpenSubgroup := ⟨A.torus (j : H), hj⟩
  have hc := φ.property.1 (A.torus (j : H)) 1 k (by simp [k])
  rw [picture_constant A P I φ hφ k, action_compact A P I _ hj,
    A.retract_torus] at hc
  exact hc.symm

 def compactSectionEquiv (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) :
    compactLevel A P I .plus I.compact ≃ₗ[ℂ]
      fixedSubmodule (V := sectionSpace A P .plus 0) (IPlus A P)
        (I.compact.toOpenSubgroup : Subgroup G) where
  toFun φ := ⟨compactTrivialization A P I .plus 0 φ.val,
    (compact_level_identification A P I .plus I.compact le_rfl 0 φ.val).mp φ.property⟩
  invFun f := ⟨(compactTrivialization A P I .plus 0).symm f.val,
    (compact_level_identification A P I .plus I.compact le_rfl 0 _).mpr
      (by simpa using f.property)⟩
  left_inv φ := by
    apply Subtype.ext
    exact (compactTrivialization A P I .plus 0).symm_apply_apply φ.val
  right_inv f := by
    apply Subtype.ext
    exact (compactTrivialization A P I .plus 0).apply_symm_apply f.val
  map_add' := by intros; apply Subtype.ext; simp
  map_smul' := by intros; apply Subtype.ext; simp

private lemma section_equiv_one (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (φ : compactLevel A P I .plus I.compact) :
    ((compactSectionEquiv A P I φ).val.val 1) = φ.val.val 1 := by
  change inducingAction A P .plus 0 (I.borelPart 1)
    (φ.val.val (I.compactPart 1)) = φ.val.val 1
  have hb : I.borelPart 1 = 1 := by simpa using I.borelPart_compact 1
  have hk : I.compactPart 1 = 1 := by simpa using I.compactPart_compact 1
  rw [hb, hk]
  simp

theorem normalized_plus_spherical_vector
    (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (_h : UnramifiedCompactInducingData A P I) :
    ∃! f : sectionSpace A P .plus 0,
      f ∈ fixedSubmodule (IPlus A P) I.compact.toOpenSubgroup ∧
        (f.val 1).val 1 = 1 := by
  obtain ⟨v, hv, hu⟩ := normalized_inducing_vector A P I _h
  let c : compactLevel A P I .plus I.compact :=
    ⟨constantPicture A P I _h v hv.1, constantPicture_level A P I _h v hv.1⟩
  let f := compactSectionEquiv A P I c
  refine ⟨f.val, ⟨f.property, ?_⟩, ?_⟩
  · rw [show (f.val.val 1) = c.val.val 1 from section_equiv_one A P I c]
    exact hv.2
  · intro g hg
    let cg := (compactSectionEquiv A P I).symm ⟨g, hg.1⟩
    have hev : cg.val.val 1 = g.val 1 := by
      have he := section_equiv_one A P I cg
      rw [(compactSectionEquiv A P I).apply_symm_apply] at he
      exact he.symm
    have hvg : cg.val.val 1 = v := hu _ ⟨picture_fiber_fixed A P I cg.val cg.property,
      by rw [hev]; exact hg.2⟩
    have hc : cg = c := by
      apply Subtype.ext
      apply Subtype.ext
      funext k
      rw [picture_constant A P I cg.val cg.property k, hvg]
      rfl
    have he := congrArg (compactSectionEquiv A P I) hc
    rw [(compactSectionEquiv A P I).apply_symm_apply] at he
    exact congrArg Subtype.val he

end

end DedekindZetaZeroFree.KPLocalGoodSphericalImage

section

namespace DedekindZetaZeroFree.KPLocalGoodSphericalImage

open KPLocalStoneVonNeumann KPLocalPrincipalSeries
open scoped commutatorElement Valued
open ValuativeRel

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

private def inducingEvaluation (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (h : UnramifiedCompactInducingData A P I) :
    fixedSubmodule (tau P) (compactTorus A I) ≃ₗ[ℂ] ℂ where
  toFun v := v.val.val 1
  invFun c := ⟨c • baseVector P, (fixedSubmodule _ _).smul_mem c (baseVector_fixed A P I h)⟩
  left_inv v := by
    apply Subtype.ext
    exact (fixed_vector_formula A P I h v.val v.property).symm
  right_inv c := by simp [baseVector_one]
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem inducing_fixed_line
    (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (_h : UnramifiedCompactInducingData A P I) :
    Module.Finite ℂ (fixedSubmodule (tau P) (compactTorus A I)) ∧
      Module.finrank ℂ (fixedSubmodule (tau P) (compactTorus A I)) = 1 := by
  let e := inducingEvaluation A P I _h
  exact ⟨Module.Finite.of_injective e.toLinearMap e.injective, by rw [e.finrank_eq]; simp⟩

private def compactFiberEquiv (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (h : UnramifiedCompactInducingData A P I) :
    compactLevel A P I .plus I.compact ≃ₗ[ℂ]
      fixedSubmodule (tau P) (compactTorus A I) where
  toFun φ := ⟨φ.val.val 1, picture_fiber_fixed A P I φ.val φ.property⟩
  invFun v := ⟨constantPicture A P I h v.val v.property,
    constantPicture_level A P I h v.val v.property⟩
  left_inv φ := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact (picture_constant A P I φ.val φ.property k).symm
  right_inv v := rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem plus_compact_fixed_line
    (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A)
    (_h : UnramifiedCompactInducingData A P I) :
    Module.Finite ℂ (fixedSubmodule (V := sectionSpace A P .plus 0)
        (IPlus A P) (I.compact.toOpenSubgroup : Subgroup G)) ∧
      Module.finrank ℂ (fixedSubmodule (V := sectionSpace A P .plus 0)
        (IPlus A P) (I.compact.toOpenSubgroup : Subgroup G)) = 1 := by
  let e := (compactSectionEquiv A P I).symm.trans (compactFiberEquiv A P I _h)
  have hi := inducing_fixed_line A P I _h
  letI : Module.Finite ℂ (fixedSubmodule (tau P) (compactTorus A I)) := hi.1
  exact ⟨(Module.Finite.equiv_iff e).mpr hi.1, by rw [e.finrank_eq]; exact hi.2⟩

end

end DedekindZetaZeroFree.KPLocalGoodSphericalImage

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.TorusEquivariantQuotient
section






namespace DedekindZetaZeroFree.KPLocalJacquetImage

open scoped Valued
open ValuativeRel KPLocalStoneVonNeumann KPLocalPrincipalSeries
noncomputable section

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def root (A : LocalBorelData (K := K) (G := G) T) : Multiplicative K →* G :=
  A.B.subtype.comp A.upperRoot

abbrev Jacquet (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) := Representation.Coinvariants (ρ.comp (root A))

abbrev jacquetRelations (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) := Representation.Coinvariants.ker (ρ.comp (root A))

private theorem conjugate_root (A : LocalBorelData (K := K) (G := G) T)
    (h : H) (x : Multiplicative K) :
    ∃ y : Multiplicative K,
      (A.torus h : G) * root A x * (A.torus h : G)⁻¹ = root A y := by
  let b : A.B := A.torus h * A.upperRoot x * (A.torus h)⁻¹
  obtain ⟨y, hy⟩ := A.borel_decomposition b
  have hb : A.retract b = 1 := by
    simp [b, A.retract_torus, A.retract_upperRoot]
  rw [hb, map_one, one_mul] at hy
  exact ⟨y, congrArg (fun z : A.B => (z : G)) hy⟩

 theorem jacquetRelations_stable (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) (h : H) :
    jacquetRelations A ρ ≤ (jacquetRelations A ρ).comap (ρ (A.torus h : G)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x, v⟩, rfl⟩
  obtain ⟨y, hy⟩ := conjugate_root A h x
  apply Representation.Coinvariants.mem_ker_of_eq y (ρ (A.torus h : G) v)
  change ρ (root A y) (ρ (A.torus h : G) v) - ρ (A.torus h : G) v =
    ρ (A.torus h : G) ((ρ.comp (root A)) x v - v)
  rw [← hy]
  simp [← Module.End.mul_apply, ← map_mul, mul_assoc]

def jacquetRepresentation (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) : Representation ℂ H (Jacquet A ρ) :=
  Representation.quotient (ρ.comp (A.B.subtype.comp A.torus))
    (jacquetRelations A ρ) (jacquetRelations_stable A ρ)

def jacquetLinearMap (A : LocalBorelData (K := K) (G := G) T)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) : Jacquet A ρ →ₗ[ℂ] Jacquet A σ :=
  Representation.Coinvariants.map _ _
    { toLinearMap := f.toLinearMap
      isIntertwining' x := f.isIntertwining' (root A x) }

def jacquetMap (A : LocalBorelData (K := K) (G := G) T)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : ρ.IntertwiningMap σ) :
    (jacquetRepresentation A ρ).IntertwiningMap (jacquetRepresentation A σ) where
  toLinearMap := jacquetLinearMap A f
  isIntertwining' h := by
    apply Representation.Coinvariants.hom_ext
    ext v
    change Representation.Coinvariants.mk (σ.comp (root A)) (f (ρ (A.torus h : G) v)) =
      Representation.Coinvariants.mk (σ.comp (root A)) (σ (A.torus h : G) (f v))
    rw [f.isIntertwining]

end
end DedekindZetaZeroFree.KPLocalJacquetImage

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactOpenFixedSpaces
section






noncomputable section
open scoped Classical Valued
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeLocalFixedFinite
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {G H DD : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup DD] [Finite DD]
variable {T : LocalHeisenbergData H DD}

theorem principal_series_fixed_finite
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (s : ℂ) (J : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup) :
    letI : AddCommGroup (sectionSpace A P ε s) := inferInstance
    Module.Finite ℂ (fixedSubmodule (principalSeries A P ε s) J.toOpenSubgroup.toSubgroup) := by
  letI : AddCommGroup (sectionSpace A P ε s) := inferInstance
  letI : AddCommGroup (compactPicture A P I ε) := inferInstance
  let L := compactLevel A P I ε J
  letI : AddCommGroup L := inferInstance
  letI : Module.Finite ℂ L := compact_level_finite A P I ε J hJ
  let e := compactTrivialization A P I ε s
  let f : (fixedSubmodule (principalSeries A P ε s) J.toOpenSubgroup.toSubgroup) →ₗ[ℂ] L :=
    { toFun := fun x => ⟨e.symm x.val, by
        apply (compact_level_identification A P I ε J hJ s (e.symm x.val)).mpr
        change e (e.symm x.val) ∈ _
        rw [LinearEquiv.apply_symm_apply]
        exact x.property⟩
      map_add' := by intros; apply Subtype.ext; exact map_add e.symm _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul e.symm _ _ }
  apply Module.Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply e.symm.injective
  exact congrArg Subtype.val h

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeLocalFixedFinite

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.RootParameterCompactPicture
section






namespace DedekindZetaZeroFree.KPRankOneRootParameter

open scoped Valued
open ValuativeRel KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPLocalPrincipalSeries KPLocalStoneVonNeumann

noncomputable section

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

def r (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log (residueCardinality K : ℝ) : ℂ))

def rUnit (s : ℂ) : ℂˣ :=
  Units.mk0 (r K s) (Complex.exp_ne_zero _)

def t (s : ℂ) : ℂ :=
  (residueCardinality K : ℂ)⁻¹ * r K s ^ 6

variable {K}
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

def rootCubeLift (A : LocalBorelData (K := K) (G := G) T) (u : Kˣ) : A.B :=
  A.torus (A.cubeLift (u ^ 2) : H)

theorem rootCubeLift_coordinate (A : LocalBorelData (K := K) (G := G) T) (u : Kˣ) :
    A.coordinate (A.retract (rootCubeLift A u)) = u ^ 6 := by
  simp only [rootCubeLift, A.retract_torus, A.cube_coordinate, ← pow_mul]

def rootCharacter (A : LocalBorelData (K := K) (G := G) T)
    (ε : Sign) (s : ℂ) (u : Kˣ) : ℂ :=
  (match ε with
  | .plus => (T.ω (A.cubeLift (u ^ 2)) : ℂ)
  | .minus => (T.ω (A.weylCenter (A.cubeLift (u ^ 2))) : ℂ)) *
    normPower K (u ^ 6) s

theorem rootCharacter_inducingAction
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (ε : Sign) (s : ℂ) (u : Kˣ) (v : InducedModule P) :
    inducingAction A P ε s (rootCubeLift A u) v =
      (deltaHalf A (rootCubeLift A u) * rootCharacter A ε s u) • v := by
  have hc := (finite_heisenberg_induction T P).2.2.2.1
  cases ε with
  | plus =>
    change inducingScalar A s (rootCubeLift A u) •
      (tau P (A.retract (rootCubeLift A u)) v) = _
    rw [show A.retract (rootCubeLift A u) = (A.cubeLift (u ^ 2) : H) from
      A.retract_torus _ , hc]
    simp only [inducingScalar, rootCubeLift_coordinate, rootCharacter, smul_smul]
    congr 1
    change deltaHalf A (rootCubeLift A u) * normPower K (u ^ 6) s * (T.ω _ : ℂ) = _
    ring
  | minus =>
    change inducingScalar A s (rootCubeLift A u) •
      (tau P (A.weyl (A.retract (rootCubeLift A u))) v) = _
    rw [show A.retract (rootCubeLift A u) = (A.cubeLift (u ^ 2) : H) from
      A.retract_torus _, ← A.weylCenter_coe, hc]
    simp only [inducingScalar, rootCubeLift_coordinate, rootCharacter, smul_smul]
    congr 1
    change deltaHalf A (rootCubeLift A u) * normPower K (u ^ 6) s * (T.ω _ : ℂ) = _
    ring

private theorem abs_pow (u : Kˣ) (n : ℕ) : localAbs K (u ^ n) = localAbs K u ^ n := by
  induction n with
  | zero => simp [localAbs_one]
  | succ n ih => simp only [pow_succ, localAbs_mul, ih]

theorem rootCharacter_uniformizer
    (A : LocalBorelData (K := K) (G := G) T) (s : ℂ) (π : Kˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ)) :
    rootCharacter A .plus s π = t K s := by
  have hq : 0 < (residueCardinality K : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := 𝓀[K]))
  have ha : localAbs K π = (residueCardinality K : ℝ)⁻¹ := by
    simp only [localAbs, hπ, WithZero.log_exp]
    norm_cast
    simp
  have hl : Real.log (localAbs K (π ^ 6)) = -6 * Real.log (residueCardinality K : ℝ) := by
    rw [abs_pow, ha, Real.log_pow, Real.log_inv]
    ring
  rw [rootCharacter, A.exceptional_cube, ← pow_mul]
  norm_num only [show (2 : ℕ) * 3 = 6 from rfl]
  simp only [normPower, hl, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  have hex : Complex.exp ((1 / 6 : ℂ) * (-6 * (Real.log (residueCardinality K : ℝ) : ℂ))) =
      (residueCardinality K : ℂ)⁻¹ := by
    rw [show (1 / 6 : ℂ) * (-6 * (Real.log (residueCardinality K : ℝ) : ℂ)) =
      -(Real.log (residueCardinality K : ℝ) : ℂ) by ring, Complex.exp_neg,
      ← Complex.ofReal_exp, Real.exp_log hq]
    simp
  rw [hex]
  unfold t r
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem rootCharacter_weyl_inversion
    (A : LocalBorelData (K := K) (G := G) T) (s : ℂ) (u : Kˣ) :
    rootCharacter A .minus (-s) u = (rootCharacter A .plus s u)⁻¹ := by
  simp only [rootCharacter, A.weyl_cube, map_inv, Units.val_inv_eq_inv_val,
    neg_mul, normPower, Complex.exp_neg, mul_inv_rev]
  rw [mul_comm]

end
end DedekindZetaZeroFree.KPRankOneRootParameter

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.TameSphericalFactor
section







namespace DedekindZetaZeroFree.KPRankOneTameSphericalFactor

open scoped Valued
open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPRankOneRootParameter
open KPLocalStoneVonNeumann KPLocalGoodSphericalImage

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

def haarMass (μ : Measure K) : ℝ :=
  (μ ((valuation K).integer : Set K)).toReal

def forwardFactorInRoot (μ : Measure K) (z : ℂ) : ℂ :=
  (haarMass K μ : ℂ) *
    (1 - (residueCardinality K : ℂ)⁻¹ *
      ((residueCardinality K : ℂ)⁻¹ * z ^ 6)) /
    (1 - (residueCardinality K : ℂ)⁻¹ * z ^ 6)

def forwardFactor (μ : Measure K) (s : ℂ) : ℂ :=
  forwardFactorInRoot K μ (r K s)

def IsSphericalVector
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign)
    (φ : compactPicture A P I ε) : Prop :=
  (∀ s : ℂ,
    ((compactTrivialization A P I ε s φ).val 1).val 1 = 1) ∧
  ∀ (s : ℂ) (k : I.compact.toOpenSubgroup),
    principalSeries A P ε s (k : G)
      (compactTrivialization A P I ε s φ) =
        compactTrivialization A P I ε s φ

end
end DedekindZetaZeroFree.KPRankOneTameSphericalFactor

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.StandardIntegralAndLevelContinuation
section






namespace DedekindZetaZeroFree.KPRankOneShellContinuation

open scoped Valued
open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPRankOneRootParameter
open KPLocalPrincipalSeries KPRankOneRootParameter KPLocalStoneVonNeumann

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

def sourceSign : Sign → Sign := id

def targetSign : Sign → Sign
  | .plus => .minus
  | .minus => .plus

def sourceParameter (ε : Sign) (s : ℂ) : ℂ :=
  if ε = .plus then s else -s

def targetParameter (ε : Sign) (s : ℂ) : ℂ := -(sourceParameter ε s)

def convergenceHalfPlane (ε : Sign) (s : ℂ) : Prop :=
  if ε = .plus then -(1 / 6 : ℝ) < s.re else s.re < -(1 / 6 : ℝ)

def evaluationUnit (ε : Sign) (s : ℂ) : ℂˣ :=
  if ε = .plus then rUnit K s else (rUnit K s)⁻¹

def denominator (ε : Sign) (s : ℂ) : ℂ :=
  if ε = .plus then 1 - t K s else
    1 - (residueCardinality K : ℂ) * (r K s)⁻¹ ^ 6

def kernelW (A : LocalBorelData (K := K) (G := G) T) : Sign → G
  | .plus => A.liftedW⁻¹
  | .minus => A.liftedW

def standardIntegralCoordinate
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (μ : Measure K) (ε : Sign) (s : ℂ)
    (φ : compactPicture A P I (sourceSign ε)) (g : G) (h : H) : ℂ :=
  ∫ x : K,
    ((compactTrivialization A P I (sourceSign ε) (sourceParameter ε s) φ).val
      (kernelW K A ε * (A.upperRoot (Multiplicative.ofAdd x) : G) * g)).val h ∂μ

abbrev LevelLaurentOperator
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G) (ε : Sign) :=
  ℤ →₀ (compactLevel A P I (sourceSign ε) J →ₗ[ℂ]
    compactLevel A P I (targetSign ε) J)

def evaluate (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (J : CompactOpenLevel G)
    (ε : Sign) (p : LevelLaurentOperator K A P I J ε) (u : ℂˣ) :
    compactLevel A P I (sourceSign ε) J →ₗ[ℂ]
      compactLevel A P I (targetSign ε) J :=
  p.sum (fun n M => ((u : ℂ) ^ n) • M)

def IsLevelNumerator
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G) (μ : Measure K)
    (ε : Sign) (p : LevelLaurentOperator K A P I J ε) : Prop :=
  ∀ (s : ℂ), convergenceHalfPlane ε s →
    ∀ (φ : compactLevel A P I (sourceSign ε) J)
      (k : I.compact.toOpenSubgroup) (h : H),
      ((evaluate K A P I J ε p (evaluationUnit K ε s) φ :
        compactPicture A P I (targetSign ε)).val k).val h =
        denominator K ε s *
          standardIntegralCoordinate K A P I μ ε s
            (φ : compactPicture A P I (sourceSign ε)) (k : G) h

def continuedLevel
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G) (ε : Sign)
    (p : LevelLaurentOperator K A P I J ε) (s : ℂ) :
    compactLevel A P I (sourceSign ε) J →ₗ[ℂ]
      compactLevel A P I (targetSign ε) J :=
  (denominator K ε s)⁻¹ • evaluate K A P I J ε p (evaluationUnit K ε s)

theorem continuedLevel_eq_integral
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G)
    (μ : Measure K) (ε : Sign)
    (p : LevelLaurentOperator K A P I J ε)
    (hp : IsLevelNumerator K A P I J μ ε p)
    (s : ℂ) (hs : convergenceHalfPlane ε s)
    (hd : denominator K ε s ≠ 0)
    (φ : compactLevel A P I (sourceSign ε) J)
    (k : I.compact.toOpenSubgroup) (h : H) :
    ((continuedLevel K A P I J ε p s φ :
      compactPicture A P I (targetSign ε)).val k).val h =
      standardIntegralCoordinate K A P I μ ε s
        (φ : compactPicture A P I (sourceSign ε)) (k : G) h := by
  change (denominator K ε s)⁻¹ *
    ((evaluate K A P I J ε p (evaluationUnit K ε s) φ :
      compactPicture A P I (targetSign ε)).val k).val h = _
  rw [hp s hs φ k h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

def transportToSections
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (s : ℂ)
    (B : compactPicture A P I (sourceSign ε) →ₗ[ℂ]
      compactPicture A P I (targetSign ε)) :
    sectionSpace A P (sourceSign ε) (sourceParameter ε s) →ₗ[ℂ]
      sectionSpace A P (targetSign ε) (targetParameter ε s) :=
  (compactTrivialization A P I (targetSign ε) (targetParameter ε s)).toLinearMap.comp
    (B.comp (compactTrivialization A P I
      (sourceSign ε) (sourceParameter ε s)).symm.toLinearMap)

theorem convergence_iff_geometric
    (ε : Sign) (s : ℂ) :
    convergenceHalfPlane ε s ↔
      (if ε = .plus then ‖t K s‖ < 1 else ‖(t K s)⁻¹‖ < 1) := by
  have hl : 0 < Real.log (residueCardinality K : ℝ) := by
    apply Real.log_pos
    exact_mod_cast Finite.one_lt_card (α := 𝓀[K])
  have ht : ‖t K s‖ = Real.exp ((-1 - 6 * s.re) * Real.log (residueCardinality K : ℝ)) := by
    have hq : 0 < (residueCardinality K : ℝ) := by exact_mod_cast Nat.card_pos (α := 𝓀[K])
    simp only [t, r, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [← Real.exp_nat_mul, show (residueCardinality K : ℝ)⁻¹ = Real.exp (-Real.log (residueCardinality K : ℝ)) by rw [Real.exp_neg, Real.exp_log hq], ← Real.exp_add]
    congr 1
    ring
  cases ε with
  | plus =>
    simp only [convergenceHalfPlane, if_pos rfl, if_true, ht, Real.exp_lt_one_iff,
      mul_neg_iff, not_lt_of_ge hl.le, and_false, false_or, hl, and_true]
    constructor <;> intro hs <;> linarith
  | minus =>
    simp only [convergenceHalfPlane, reduceCtorEq, if_false, norm_inv, ht,
      ← Real.exp_neg, Real.exp_lt_one_iff, neg_neg_iff_pos, mul_pos_iff_of_pos_right hl]
    constructor <;> intro hs <;> linarith

theorem denominator_ne_zero_at_zero (ε : Sign) :
    denominator K ε 0 ≠ 0 := by
  have hq : (residueCardinality K : ℂ) ≠ 1 := by
    exact_mod_cast (ne_of_gt (Finite.one_lt_card (α := 𝓀[K])))
  cases ε <;> simp [denominator, t, r, sub_ne_zero, hq, Ne.symm hq, inv_eq_one]

private theorem laurent_zero (p : LaurentPolynomial ℂ)
    (U : Set ℂˣ) (hU : U.Infinite)
    (hp : ∀ u ∈ U, LaurentPolynomial.eval₂ (RingHom.id ℂ) u p = 0) : p = 0 := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have hroots : {x : ℂ | f.eval x = (0 : Polynomial ℂ).eval x}.Infinite := by
    apply (hU.image (f := fun u : ℂˣ => (u : ℂ)) Units.val_injective.injOn).mono
    rintro x ⟨u, hu, rfl⟩
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) u) hf
    simp only [map_mul, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      hp u hu, zero_mul, Polynomial.eval_zero] at he ⊢
    exact he
  have hz := Polynomial.eq_of_infinite_eval_eq f 0 hroots
  rw [hz, map_zero] at hf
  exact (IsUnit.mul_left_inj (LaurentPolynomial.isUnit_T (R := ℂ) (n : ℤ))).mp (by simpa using hf.symm)

 def scalarLaurent {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : ℤ →₀ V) (l : V →ₗ[ℂ] ℂ) : LaurentPolynomial ℂ :=
  p.sum (fun n v => LaurentPolynomial.C (l v) * LaurentPolynomial.T n)

private theorem scalarLaurent_coeff {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : ℤ →₀ V) (l : V →ₗ[ℂ] ℂ) (n : ℤ) :
    (scalarLaurent p l).coeff n = l (p n) := by
  classical
  simp only [scalarLaurent, ← LaurentPolynomial.single_eq_C_mul_T,
    Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b hb hbn
    simp [hbn]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

private theorem scalarLaurent_eval {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : ℤ →₀ V) (l : V →ₗ[ℂ] ℂ) (u : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) u (scalarLaurent p l) =
      l (p.sum (fun n v => (u : ℂ) ^ n • v)) := by
  classical
  simp only [scalarLaurent, Finsupp.sum, map_sum,
    LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val,
    map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n hn
  exact mul_comm _ _
private theorem evaluation_norm (ε : Sign) (x : ℝ) :
    ‖(evaluationUnit K ε (x : ℂ) : ℂ)‖ =
      Real.exp ((if ε = .plus then -x else x) * Real.log (residueCardinality K : ℝ)) := by
  cases ε with
  | plus =>
    change ‖r K (x : ℂ)‖ = _
    simp only [r, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero,
      evaluationUnit, if_true]
  | minus =>
    change ‖(r K (x : ℂ))⁻¹‖ = _
    simp only [r, norm_inv, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero,
      ← Real.exp_neg, neg_mul, neg_neg, reduceCtorEq, if_false]

private theorem evaluation_infinite (ε : Sign) :
    {u : ℂˣ | ∃ s : ℂ, convergenceHalfPlane ε s ∧ evaluationUnit K ε s = u}.Infinite := by
  let a : ℕ → ℝ := fun n => if ε = .plus then (n : ℝ) else -(n : ℝ) - 1
  have ha : Function.Injective a := by
    intro m n h
    dsimp [a] at h
    cases ε <;> simp only [if_true, if_false, reduceCtorEq] at h
    · exact_mod_cast h
    · have : (m : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast this
  have hl : Real.log (residueCardinality K : ℝ) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast Finite.one_lt_card (α := 𝓀[K])
  have hinj : Function.Injective (fun n => evaluationUnit K ε (a n : ℂ)) := by
    intro m n h
    apply ha
    have he := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h
    rw [evaluation_norm, evaluation_norm] at he
    have he := Real.exp_injective he
    have he' := (mul_left_inj' hl).mp he
    cases ε <;> simpa using he'
  apply (Set.infinite_range_of_injective hinj).mono
  rintro u ⟨n, rfl⟩
  refine ⟨(a n : ℂ), ?_, rfl⟩
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  cases ε <;> simp only [a, convergenceHalfPlane, if_true, if_false,
    reduceCtorEq, Complex.ofReal_re] <;> linarith

 def scalarCoordinate
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G) (ε : Sign)
    (φ : compactLevel A P I (sourceSign ε) J)
    (k : I.compact.toOpenSubgroup) (h : H) :
    (compactLevel A P I (sourceSign ε) J →ₗ[ℂ]
      compactLevel A P I (targetSign ε) J) →ₗ[ℂ] ℂ where
  toFun M := ((M φ : compactPicture A P I (targetSign ε)).val k).val h
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem level_numerator_compatible
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J J' : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup)
    (hJ' : (J'.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup)
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation K).integer : Set K) = 1)
    (ζ : (valuation K).integer) (hζ : IsPrimitiveRoot ζ 3)
    (ε : Sign)
    (p : LevelLaurentOperator K A P I J ε)
    (p' : LevelLaurentOperator K A P I J' ε)
    (hp : IsLevelNumerator K A P I J μ ε p)
    (hp' : IsLevelNumerator K A P I J' μ ε p')
    (φ : compactLevel A P I (sourceSign ε) J)
    (φ' : compactLevel A P I (sourceSign ε) J')
    (hφ : (φ : compactPicture A P I (sourceSign ε)) =
      (φ' : compactPicture A P I (sourceSign ε))) (n : ℤ) :
    ((p n) φ : compactPicture A P I (targetSign ε)) =
      ((p' n) φ' : compactPicture A P I (targetSign ε)) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext h
  let l := scalarCoordinate K A P I J ε φ k h
  let l' := scalarCoordinate K A P I J' ε φ' k h
  have hz : scalarLaurent p l - scalarLaurent p' l' = 0 := by
    apply laurent_zero _ _ (evaluation_infinite K ε)
    rintro u ⟨s, hs, rfl⟩
    rw [map_sub, scalarLaurent_eval, scalarLaurent_eval, sub_eq_zero]
    change ((evaluate K A P I J ε p (evaluationUnit K ε s) φ :
      compactPicture A P I (targetSign ε)).val k).val h =
        ((evaluate K A P I J' ε p' (evaluationUnit K ε s) φ' :
          compactPicture A P I (targetSign ε)).val k).val h
    rw [hp s hs φ k h, hp' s hs φ' k h, hφ]
  have he := congrArg (fun q : LaurentPolynomial ℂ => q.coeff n) (sub_eq_zero.mp hz)
  rw [scalarLaurent_coeff, scalarLaurent_coeff] at he
  exact he

theorem level_numerator_unique
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G)
    (μ : Measure K) (ε : Sign)
    (p p' : LevelLaurentOperator K A P I J ε)
    (hp : IsLevelNumerator K A P I J μ ε p)
    (hp' : IsLevelNumerator K A P I J μ ε p') : p = p' := by
  apply Finsupp.ext
  intro n
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext h
  let l := scalarCoordinate K A P I J ε φ k h
  have hz : scalarLaurent p l - scalarLaurent p' l = 0 := by
    apply laurent_zero _ _ (evaluation_infinite K ε)
    rintro u ⟨s, hs, rfl⟩
    rw [map_sub, scalarLaurent_eval, scalarLaurent_eval, sub_eq_zero]
    change ((evaluate K A P I J ε p (evaluationUnit K ε s) φ :
      compactPicture A P I (targetSign ε)).val k).val h =
        ((evaluate K A P I J ε p' (evaluationUnit K ε s) φ :
          compactPicture A P I (targetSign ε)).val k).val h
    rw [hp s hs φ k h, hp' s hs φ k h]
  have he := congrArg (fun q : LaurentPolynomial ℂ => q.coeff n) (sub_eq_zero.mp hz)
  rw [scalarLaurent_coeff, scalarLaurent_coeff] at he
  exact he

def lowerRootCoordinate (A : LocalBorelData (K := K) (G := G) T) (x : K) : G :=
  A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G) * A.liftedW

theorem lowerRootCoordinate_uniform_cutoff
    (A : LocalBorelData (K := K) (G := G) T)
    (I : IwasawaData A) (J : CompactOpenLevel G) :
    ∀ᶠ x : K in nhds 0, ∀ k : I.compact.toOpenSubgroup,
      (k : G)⁻¹ * lowerRootCoordinate K A x * (k : G) ∈ J.toOpenSubgroup := by
  have hc : Continuous (lowerRootCoordinate K A) := by
    unfold lowerRootCoordinate
    exact ((continuous_const.mul (continuous_subtype_val.comp
      (A.upperRoot_continuous.comp continuous_ofAdd))).mul continuous_const)
  have hK : IsCompact (Set.univ : Set I.compact.toOpenSubgroup) := by
    exact isCompact_iff_isCompact_univ.mp I.compact.isCompact
  suffices he : ∀ᶠ x : K in nhds 0, ∀ k ∈ (Set.univ : Set I.compact.toOpenSubgroup),
      (k : G)⁻¹ * lowerRootCoordinate K A x * (k : G) ∈ J.toOpenSubgroup by
    simpa only [Set.mem_univ, forall_const] using he
  apply hK.eventually_forall_of_forall_eventually
  intro k hk
  have hh : Continuous (fun z : K × I.compact.toOpenSubgroup =>
      (z.2 : G)⁻¹ * lowerRootCoordinate K A z.1 * (z.2 : G)) := by
    fun_prop
  have hval : (fun z : K × I.compact.toOpenSubgroup =>
      (z.2 : G)⁻¹ * lowerRootCoordinate K A z.1 * (z.2 : G)) (0, k) = 1 := by
    simp [lowerRootCoordinate]
  filter_upwards [(hh.continuousAt.preimage_mem_nhds (by
    simpa [hval] using
      J.toOpenSubgroup.isOpen.mem_nhds J.toOpenSubgroup.one_mem))] with z hz
  exact hz

theorem denominator_ne_zero_of_convergence (ε : Sign) (s : ℂ)
    (hs : convergenceHalfPlane ε s) : denominator K ε s ≠ 0 := by
  have ht := (convergence_iff_geometric K ε s).mp hs
  cases ε with
  | plus =>
    change 1 - t K s ≠ 0
    simp only [if_pos rfl] at ht
    intro he
    have he : t K s = 1 := (sub_eq_zero.mp he).symm
    simpa [he] using ht
  | minus =>
    have he : (residueCardinality K : ℂ) * (r K s)⁻¹ ^ 6 = (t K s)⁻¹ := by
      simp [t, mul_inv_rev, inv_pow, mul_comm]
    change 1 - (residueCardinality K : ℂ) * (r K s)⁻¹ ^ 6 ≠ 0
    rw [he]
    simp only [reduceCtorEq, if_false] at ht
    intro hz
    have hz : (t K s)⁻¹ = 1 := (sub_eq_zero.mp hz).symm
    simpa [hz] using ht

theorem continuedLevel_eq_integral_of_convergence
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G)
    (μ : Measure K) (ε : Sign)
    (p : LevelLaurentOperator K A P I J ε)
    (hp : IsLevelNumerator K A P I J μ ε p)
    (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactLevel A P I (sourceSign ε) J)
    (k : I.compact.toOpenSubgroup) (h : H) :
    ((continuedLevel K A P I J ε p s φ :
      compactPicture A P I (targetSign ε)).val k).val h =
      standardIntegralCoordinate K A P I μ ε s
        (φ : compactPicture A P I (sourceSign ε)) (k : G) h :=
  continuedLevel_eq_integral K A P I J μ ε p hp s hs
    (denominator_ne_zero_of_convergence K ε s hs) φ k h

theorem continuedLevel_compatible
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J J' : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup)
    (hJ' : (J'.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup)
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation K).integer : Set K) = 1)
    (ζ : (valuation K).integer) (hζ : IsPrimitiveRoot ζ 3)
    (ε : Sign)
    (p : LevelLaurentOperator K A P I J ε)
    (p' : LevelLaurentOperator K A P I J' ε)
    (hp : IsLevelNumerator K A P I J μ ε p)
    (hp' : IsLevelNumerator K A P I J' μ ε p')
    (φ : compactLevel A P I (sourceSign ε) J)
    (φ' : compactLevel A P I (sourceSign ε) J')
    (hφ : (φ : compactPicture A P I (sourceSign ε)) =
      (φ' : compactPicture A P I (sourceSign ε))) (s : ℂ) :
    (continuedLevel K A P I J ε p s φ : compactPicture A P I (targetSign ε)) =
      (continuedLevel K A P I J' ε p' s φ' : compactPicture A P I (targetSign ε)) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext h
  let l := scalarCoordinate K A P I J ε φ k h
  let l' := scalarCoordinate K A P I J' ε φ' k h
  have he : scalarLaurent p l = scalarLaurent p' l' := by
    apply LaurentPolynomial.ext
    intro n
    rw [scalarLaurent_coeff, scalarLaurent_coeff]
    exact congrArg (fun v : compactPicture A P I (targetSign ε) => (v.val k).val h)
      (level_numerator_compatible K A P I J J' hJ hJ' μ hμ ζ hζ ε p p' hp hp' φ φ' hφ n)
  have hv := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (evaluationUnit K ε s)) he
  rw [scalarLaurent_eval, scalarLaurent_eval] at hv
  change (denominator K ε s)⁻¹ *
    ((evaluate K A P I J ε p (evaluationUnit K ε s) φ :
      compactPicture A P I (targetSign ε)).val k).val h =
    (denominator K ε s)⁻¹ *
      ((evaluate K A P I J' ε p' (evaluationUnit K ε s) φ' :
        compactPicture A P I (targetSign ε)).val k).val h
  exact congrArg ((denominator K ε s)⁻¹ * ·) hv

private theorem section_locallyConstant
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (ε : Sign) (s : ℂ) (f : sectionSpace A P ε s) : IsLocallyConstant f.val := by
  obtain ⟨J, hJ⟩ := f.property.2
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous (fun y : G => g⁻¹ * y) := continuous_const.mul continuous_id
  have hmem : ∀ᶠ y : G in nhds g, g⁻¹ * y ∈ J :=
    hc.continuousAt.preimage_mem_nhds (by simpa using J.isOpen.mem_nhds J.one_mem)
  filter_upwards [hmem] with y hy
  have he := congrFun (hJ (g⁻¹ * y) hy) g
  simpa [vectorRightTranslation] using he

theorem standardIntegral_integrand_locallyConstant
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (s : ℂ)
    (φ : compactPicture A P I (sourceSign ε)) (g : G) (h : H) :
    IsLocallyConstant (fun x : K =>
      ((compactTrivialization A P I (sourceSign ε) (sourceParameter ε s) φ).val
        (kernelW K A ε * (A.upperRoot (Multiplicative.ofAdd x) : G) * g)).val h) := by
  let f := compactTrivialization A P I (sourceSign ε) (sourceParameter ε s) φ
  have hl := (section_locallyConstant K A P _ _ f).comp (fun v : InducedModule P => v.val h)
  apply hl.comp_continuous
  exact (continuous_const.mul (continuous_subtype_val.comp
    (A.upperRoot_continuous.comp continuous_ofAdd))).mul continuous_const

theorem standardIntegral_integrableOn_compact
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (μ : Measure K) [μ.IsAddHaarMeasure]
    (ε : Sign) (s : ℂ) (φ : compactPicture A P I (sourceSign ε))
    (g : G) (h : H) (C : Set K) (hC : IsCompact C) (hmC : MeasurableSet C) :
    IntegrableOn (fun x : K =>
      ((compactTrivialization A P I (sourceSign ε) (sourceParameter ε s) φ).val
        (kernelW K A ε * (A.upperRoot (Multiplicative.ofAdd x) : G) * g)).val h) C μ := by
  exact (standardIntegral_integrand_locallyConstant K A P I ε s φ g h).continuous.continuousOn.integrableOn_compact' hC hmC

end
end DedekindZetaZeroFree.KPRankOneShellContinuation

section

namespace DedekindZetaZeroFree.KPRankOneShellContinuation

open scoped Valued
open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPRankOneRootParameter
open KPLocalPrincipalSeries KPRankOneRootParameter KPLocalStoneVonNeumann

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

private theorem r_diff : Differentiable ℂ (r K) := by
  unfold r
  fun_prop

 theorem eval_diff (ε : Sign) :
    Differentiable ℂ (fun s => (evaluationUnit K ε s : ℂ)) := by
  cases ε with
  | plus =>
    change Differentiable ℂ (r K)
    exact r_diff K
  | minus =>
    change Differentiable ℂ (fun s => (r K s)⁻¹)
    exact (r_diff K).inv (fun s => Complex.exp_ne_zero _)

 theorem denom_diff (ε : Sign) :
    Differentiable ℂ (denominator K ε) := by
  cases ε with
  | plus =>
    unfold denominator t r
    simp only [if_pos rfl, if_true]
    fun_prop
  | minus =>
    unfold denominator
    simp only [reduceCtorEq, if_false]
    apply Differentiable.sub (differentiable_const _)
    apply Differentiable.mul (differentiable_const _)
    apply Differentiable.pow
    exact (r_diff K).inv (fun s => Complex.exp_ne_zero _)

end
end DedekindZetaZeroFree.KPRankOneShellContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.RationalCompositionScalarData
section






namespace DedekindZetaZeroFree.KPRankOneGeneric

open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneRootParameter KPRankOneShellContinuation
open scoped TensorProduct

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

abbrev rationalLevel (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (J : CompactOpenLevel G) (ε : Sign) :=
  RatFunc ℂ ⊗[ℂ] compactLevel A P I ε J

def rationalDenominator (ε : Sign) (v : RatFunc ℂ) : RatFunc ℂ :=
  if ε = .plus then 1 - RatFunc.C (residueCardinality K : ℂ)⁻¹ * v ^ 6
  else 1 - RatFunc.C (residueCardinality K : ℂ) * v⁻¹ ^ 6

def rationalStandard
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G) (ε : Sign)
    (p : LevelLaurentOperator K A P I J ε) (v : RatFunc ℂ) :
    rationalLevel K A P I J (sourceSign ε) →ₗ[RatFunc ℂ]
      rationalLevel K A P I J (targetSign ε) :=
  (rationalDenominator K ε v)⁻¹ •
    p.sum (fun n M =>
      ((if ε = .plus then v else v⁻¹) ^ n) • LinearMap.baseChange (RatFunc ℂ) M)

end
end DedekindZetaZeroFree.KPRankOneGeneric

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.RationalCompactPicture
section






namespace DedekindZetaZeroFree.KPRankOneGenericComposition

open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneRootParameter KPRankOneShellContinuation
open scoped TensorProduct

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

abbrev rationalLevel (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (J : CompactOpenLevel G) (ε : Sign) :=
  RatFunc ℂ ⊗[ℂ] compactLevel A P I ε J

def rationalDenominator (ε : Sign) (v : RatFunc ℂ) : RatFunc ℂ :=
  if ε = .plus then 1 - RatFunc.C (residueCardinality K : ℂ)⁻¹ * v ^ 6
  else 1 - RatFunc.C (residueCardinality K : ℂ) * v⁻¹ ^ 6

def rationalStandard
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (J : CompactOpenLevel G) (ε : Sign)
    (p : LevelLaurentOperator K A P I J ε) (v : RatFunc ℂ) :
    rationalLevel K A P I J (sourceSign ε) →ₗ[RatFunc ℂ]
      rationalLevel K A P I J (targetSign ε) :=
  (rationalDenominator K ε v)⁻¹ •
    p.sum (fun n M =>
      ((if ε = .plus then v else v⁻¹) ^ n) • LinearMap.baseChange (RatFunc ℂ) M)

end
end DedekindZetaZeroFree.KPRankOneGenericComposition

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.WeylCoordinateInversion
section






namespace DedekindZetaZeroFree.KPRankOneReversePairGeneric.GraphTwist
noncomputable section
open KubotaRankTwo Matrix
variable {K : Type*} [Field K]
lemma diagonal_injective (a b : Kˣ)
    (h : ProjGenLinGroup.mk (d K a 1) = ProjGenLinGroup.mk (d K b 1)) : a = b := by
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h1 := congrArg (fun g : GL2 K => (g : Matrix (Fin 2) (Fin 2) K) 1 1) hu
  have h0 := congrArg (fun g : GL2 K => (g : Matrix (Fin 2) (Fin 2) K) 0 0) hu
  simp [d, GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_succ] at h1 h0
  exact Units.ext (by simpa [h1] using h0)

lemma weyl_diagonal (a : Kˣ) :
    ProjGenLinGroup.mk (w K)⁻¹ * ProjGenLinGroup.mk (d K a 1) *
      ProjGenLinGroup.mk (w K) = ProjGenLinGroup.mk (d K a⁻¹ 1) := by
  change ProjGenLinGroup.mk ((w K)⁻¹) * ProjGenLinGroup.mk (d K a 1) *
    ProjGenLinGroup.mk (w K) = _
  rw [← map_mul, ← map_mul]
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  use a⁻¹
  apply Units.ext
  have hinv : (((w K)⁻¹ : GL2 K) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; -1, 0] := by
    have h : (w K) * (-w K) = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w, Matrix.mul_apply, Fin.sum_univ_succ]
    simpa [w] using congrArg (fun g : GL2 K => (g : Matrix (Fin 2) (Fin 2) K)) (inv_eq_of_mul_eq_one_right h)
  change (((w K)⁻¹ : GL2 K) : Matrix (Fin 2) (Fin 2) K) * (d K a 1 : Matrix (Fin 2) (Fin 2) K) *
    (w K : Matrix (Fin 2) (Fin 2) K) * (GeneralLinearGroup.scalar (Fin 2) a⁻¹ : Matrix (Fin 2) (Fin 2) K) = _
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d, w, hinv, GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_succ]
variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : KPLocalStoneVonNeumann.LocalHeisenbergData H D}
open KPLocalPrincipalSeries
lemma coordinate_weyl_inverse (A : LocalBorelData (K := K) (G := G) T) (h : H) :
    A.coordinate (A.weyl h) = (A.coordinate h)⁻¹ := by
  apply diagonal_injective
  rw [← A.torus_projection, A.weyl_from_lift, map_mul, map_mul, map_inv,
    A.liftedW_projection, A.torus_projection]
  exact weyl_diagonal _
end
end DedekindZetaZeroFree.KPRankOneReversePairGeneric.GraphTwist

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.Integration.CubicShellSummation
section






open scoped Valued
open MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector
open KPLocalPrincipalSeries
noncomputable section
set_option autoImplicit false

def negativeValuationShell
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) : Set K :=
  {x | IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x) =
    WithZero.exp ((n + 1 : ℕ) : ℤ)}

theorem integral_eq_integer_ball_of_cubic_shells
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) (H : K → ℂ) (a : ℂ)
    (hInt : Integrable H μ)
    (hBall : (∫ x in ((valuation K).integer : Set K), H x ∂μ) = a)
    (hShell : ∀ n : ℕ,
      (∫ x in negativeValuationShell K n, H x ∂μ) =
        if 3 ∣ n + 1 then
          (1 - (residueCardinality K : ℂ)⁻¹) *
            ((residueCardinality K : ℂ)⁻¹) ^ ((n + 1) / 3) * a
        else 0) :
    (∫ x, H x ∂μ) = (1 + (residueCardinality K : ℂ)⁻¹) * a := by
  classical
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hm (n : ℕ) : MeasurableSet (negativeValuationShell K n) := by
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx0 : valuation K x ≠ 0 := by
      intro h
      have hh := hx
      change e (valuation K x) = WithZero.exp ((n + 1 : ℕ) : ℤ) at hh
      simp [h] at hh
    filter_upwards [(valuation K).locally_const hx0] with y hy
    change e (valuation K y) = WithZero.exp ((n + 1 : ℕ) : ℤ)
    change e (valuation K x) = WithZero.exp ((n + 1 : ℕ) : ℤ) at hx
    simpa only [hy] using hx
  have hd : Pairwise (fun n m => Disjoint (negativeValuationShell K n) (negativeValuationShell K m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro x hxn hxm
    have hh : WithZero.exp ((n + 1 : ℕ) : ℤ) =
        WithZero.exp ((m + 1 : ℕ) : ℤ) := hxn.symm.trans hxm
    have hh' := WithZero.exp_injective hh
    omega
  have hc : (⋃ n : ℕ, negativeValuationShell K n) =
      ((valuation K).integer : Set K)ᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    change (∃ n, x ∈ negativeValuationShell K n) ↔ ¬ valuation K x ≤ 1
    rw [not_le]
    constructor
    · rintro ⟨n, hn⟩
      have he : 1 < e (valuation K x) := by
        change e (valuation K x) = WithZero.exp ((n + 1 : ℕ) : ℤ) at hn
        rw [hn, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      apply (map_lt_map_iff e).mp
      simpa only [map_one] using he
    · intro hx
      have he : 1 < e (valuation K x) := by
        simpa only [map_one] using (e.strictMono hx)
      have hne : e (valuation K x) ≠ 0 := ne_of_gt (lt_trans zero_lt_one he)
      let z := WithZero.log (e (valuation K x))
      have hz : 0 < z := by
        have hh := WithZero.exp_log hne
        rw [← hh, ← WithZero.exp_zero, WithZero.exp_lt_exp] at he
        exact he
      refine ⟨z.toNat - 1, ?_⟩
      change e (valuation K x) = WithZero.exp (((z.toNat - 1) + 1 : ℕ) : ℤ)
      have hzn : (((z.toNat - 1) + 1 : ℕ) : ℤ) = z := by
        have := Int.toNat_of_nonneg (le_of_lt hz)
        omega
      rw [hzn]
      exact (WithZero.exp_log hne).symm
  let r : ℂ := (residueCardinality K : ℂ)⁻¹
  have hq : (1 : ℝ) < residueCardinality K := by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq
  have hr1 : 1 - r ≠ 0 := by
    intro h
    have he : r = 1 := by linear_combination -h
    simpa [he] using hr
  let f : ℕ → ℂ := fun n => if 3 ∣ n + 1 then (1 - r) * r ^ ((n + 1) / 3) * a else 0
  let j : ℕ → ℕ := fun k => 3 * (k + 1) - 1
  have hj : Function.Injective j := by
    intro k l h
    dsimp [j] at h
    omega
  have hf0 : ∀ n ∉ Set.range j, f n = 0 := by
    intro n hn
    dsimp [f]
    apply if_neg
    intro hdvd
    apply hn
    refine ⟨(n + 1) / 3 - 1, ?_⟩
    have hh := Nat.div_mul_cancel hdvd
    dsimp [j]
    omega
  have hfj (k : ℕ) : f (j k) = (1 - r) * r ^ (k + 1) * a := by
    have h1 : j k + 1 = 3 * (k + 1) := by dsimp [j]; omega
    have h2 : 3 ∣ j k + 1 := by rw [h1]; exact dvd_mul_right 3 (k + 1)
    simp only [f, if_pos h2, h1, Nat.mul_div_right _ (by decide : 0 < 3)]
  have hg : HasSum (fun k : ℕ => (1 - r) * r ^ (k + 1) * a) (r * a) := by
    have hh := ((hasSum_geometric_of_norm_lt_one hr).mul_left ((1 - r) * r)).mul_right a
    have hv : ((1 - r) * r * (1 - r)⁻¹) * a = r * a := by
      rw [mul_right_comm (1 - r) r, mul_inv_cancel₀ hr1, one_mul]
    rw [hv] at hh
    exact hh.congr (fun k => by simp only [pow_succ]; ring)
  have hf : HasSum f (r * a) := by
    apply (hj.hasSum_iff hf0).mp
    simpa only [Function.comp_def, hfj] using hg
  have hsum := hasSum_integral_iUnion hm hd (hInt.integrableOn)
  have hsum' : HasSum f (∫ x in ((valuation K).integer : Set K)ᶜ, H x ∂μ) := by
    simpa only [hc, hShell, f, r] using hsum
  have ht : (∫ x in ((valuation K).integer : Set K)ᶜ, H x ∂μ) = r * a :=
    hsum'.unique hf
  rw [← integral_add_compl ((valuation K).isOpen_integer.measurableSet) hInt, hBall, ht]
  change a + r * a = (1 + r) * a
  ring

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FiniteExponentialParameterSections
section






noncomputable section
open scoped Classical BigOperators
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.FiniteSourceTransport
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}
variable (A : LocalBorelData (K := K) (G := G) T) (I J : IwasawaData A)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def localLogNorm (g : G) : ℝ :=
  Real.log (localAbs K (A.coordinate (A.retract (J.borelPart g))))

private theorem decomposition_norm_unique
    (b c : A.B) (k l : J.compact.toOpenSubgroup)
    (h : (b : G) * (k : G) = (c : G) * (l : G)) :
    localAbs K (A.coordinate (A.retract b)) =
      localAbs K (A.coordinate (A.retract c)) := by
  have he : ((c⁻¹ * b : A.B) : G) = (l : G) * (k : G)⁻¹ := by
    have h' := congrArg (fun g : G => (c : G)⁻¹ * g * (k : G)⁻¹) h
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc,
      mul_inv_cancel, mul_one, inv_mul_cancel_left] using h'
  have hm : ((c⁻¹ * b : A.B) : G) ∈ J.compact.toOpenSubgroup := by
    rw [he]
    exact J.compact.toOpenSubgroup.mul_mem l.property
      (J.compact.toOpenSubgroup.inv_mem k.property)
  have hn := J.intersection_norm (c⁻¹ * b) hm
  have hmul : localAbs K (A.coordinate (A.retract c)) *
      localAbs K (A.coordinate (A.retract (c⁻¹ * b))) =
      localAbs K (A.coordinate (A.retract b)) := by
    rw [← localAbs_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  rw [hn,mul_one] at hmul
  exact hmul.symm

theorem localLogNorm_borel_mul (b : A.B) (g : G) :
    localLogNorm A J ((b : G) * g) =
      Real.log (localAbs K (A.coordinate (A.retract b))) + localLogNorm A J g := by
  have hn := decomposition_norm_unique A J (J.borelPart ((b : G) * g))
    (b * J.borelPart g) (J.compactPart ((b : G) * g)) (J.compactPart g) (by
      rw [← J.decomposition, Subgroup.coe_mul, mul_assoc, ← J.decomposition])
  unfold localLogNorm
  rw [hn,map_mul,map_mul,localAbs_mul,Real.log_mul
    (localAbs_pos K _).ne' (localAbs_pos K _).ne']

theorem localLogNorm_mul_compact (g : G) (k : J.compact.toOpenSubgroup) :
    localLogNorm A J (g * (k : G)) = localLogNorm A J g := by
  have hn := decomposition_norm_unique A J (J.borelPart (g * (k : G)))
    (J.borelPart g) (J.compactPart (g * (k : G))) (J.compactPart g * k) (by
      rw [← J.decomposition, Subgroup.coe_mul, ← mul_assoc, ← J.decomposition])
  exact congrArg Real.log hn

theorem localLogNorm_locallyConstant : IsLocallyConstant (localLogNorm A J) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let U : Set G := {h | g⁻¹ * h ∈ J.compact.toOpenSubgroup}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact J.compact.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
  · change g⁻¹ * g ∈ J.compact.toOpenSubgroup
    simp
  · intro h hh
    let k : J.compact.toOpenSubgroup := ⟨g⁻¹ * h, hh⟩
    have he : h = g * (k : G) := by dsimp [k]; group
    rw [he]
    exact localLogNorm_mul_compact A J g k

def normValues : Finset ℝ := by
  letI : CompactSpace I.compact.toOpenSubgroup :=
    isCompact_iff_compactSpace.mp I.compact.isCompact
  have h : IsLocallyConstant (fun k : I.compact.toOpenSubgroup => localLogNorm A J (k : G)) :=
    (localLogNorm_locallyConstant A J).comp_continuous continuous_subtype_val
  exact h.range_finite.toFinset

private theorem mem_normValues (k : I.compact.toOpenSubgroup) :
    localLogNorm A J (k : G) ∈ normValues A I J := by
  unfold normValues
  simp only [Set.Finite.mem_toFinset]
  exact ⟨k,rfl⟩

 theorem norm_fiber_compact_covariance (b : A.B)
    (k k' : I.compact.toOpenSubgroup) (h : (k' : G) = (b : G) * (k : G)) :
    localLogNorm A J (k' : G) = localLogNorm A J (k : G) := by
  have hb : (b : G) ∈ I.compact.toOpenSubgroup := by
    have he : (b : G) = (k' : G) * (k : G)⁻¹ := by rw [h]; group
    rw [he]
    exact I.compact.toOpenSubgroup.mul_mem k'.property
      (I.compact.toOpenSubgroup.inv_mem k.property)
  rw [h,localLogNorm_borel_mul, I.intersection_norm b hb, Real.log_one, zero_add]

def normPiece (P : Polarization T) (ε : Sign)
    (φ : compactPicture A P I ε) (r : ℝ) : compactPicture A P I ε := by
  refine ⟨fun k => if localLogNorm A J (k : G) = r then φ.val k else 0, ?_, ?_⟩
  · intro b k k' h
    dsimp only
    rw [norm_fiber_compact_covariance A I J b k k' h]
    split_ifs
    · exact φ.property.1 b k k' h
    · exact (map_zero _).symm
  · obtain ⟨L,hL⟩ := φ.property.2
    let U : OpenSubgroup I.compact.toOpenSubgroup :=
      J.compact.toOpenSubgroup.comap I.compact.toOpenSubgroup.subtype continuous_subtype_val
    refine ⟨L ⊓ U, ?_⟩
    intro j hj
    funext k
    change (if localLogNorm A J (((k*j : I.compact.toOpenSubgroup) : G)) = r
      then φ.val (k*j) else 0) = _
    have hn := localLogNorm_mul_compact A J (k : G) ⟨(j : G),hj.2⟩
    have hp := congrFun (hL j hj.1) k
    change φ.val (k*j) = φ.val k at hp
    rw [show (((k*j : I.compact.toOpenSubgroup) : G)) = (k:G)*(j:G) from rfl,
      hn,hp]

def parameterSource (P : Polarization T) (ε : Sign)
    (φ : compactPicture A P I ε) (s : ℂ) : compactPicture A P I ε :=
  (compactTrivialization A P I ε s).symm
    (compactTrivialization A P J ε s
      ((compactTrivialization A P J ε 0).symm
        (compactTrivialization A P I ε 0 φ)))

theorem parameterSource_zero (P : Polarization T) (ε : Sign)
    (φ : compactPicture A P I ε) : parameterSource A I J P ε φ 0 = φ := by
  unfold parameterSource
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]

theorem parameterSource_extension (P : Polarization T) (ε : Sign)
    (φ : compactPicture A P I ε) (s : ℂ) (g : G) :
    (compactTrivialization A P I ε s (parameterSource A I J P ε φ s)).val g =
      Complex.exp (s * (localLogNorm A J g : ℂ)) •
        (compactTrivialization A P I ε 0 φ).val g := by
  unfold parameterSource
  rw [LinearEquiv.apply_symm_apply]
  let σ := (compactTrivialization A P J ε 0).symm
    (compactTrivialization A P I ε 0 φ)
  have hz : compactTrivialization A P J ε 0 σ = compactTrivialization A P I ε 0 φ :=
    LinearEquiv.apply_symm_apply _ _
  rw [← hz, LinearEquiv.symm_apply_apply]
  change (inducingScalar A s (J.borelPart g)) •
    (borelAction A P ε (J.borelPart g)) (σ.val (J.compactPart g)) = _
  change _ = Complex.exp (s * (localLogNorm A J g : ℂ)) •
    ((inducingScalar A 0 (J.borelPart g)) •
      (borelAction A P ε (J.borelPart g)) (σ.val (J.compactPart g)))
  simp only [inducingScalar, normPower, zero_mul, Complex.exp_zero, mul_one, smul_smul]
  rw [mul_comm]
  rfl

theorem parameterSource_finite_expansion (P : Polarization T) (ε : Sign)
    (φ : compactPicture A P I ε) (s : ℂ) :
    parameterSource A I J P ε φ s =
      ∑ r ∈ normValues A I J, Complex.exp (s * (r : ℂ)) • normPiece A I J P ε φ r := by
  apply Subtype.ext
  funext k
  have he := parameterSource_extension A I J P ε φ s (k : G)
  have hv : ∀ (t : ℂ) (ψ : compactPicture A P I ε),
      (compactTrivialization A P I ε t ψ).val (k : G) = ψ.val k := by
    intro t ψ
    change inducingAction A P ε t (I.borelPart (k:G)) (ψ.val (I.compactPart (k:G))) = _
    rw [I.borelPart_compact, I.compactPart_compact,map_one]
    rfl
  rw [hv,hv] at he
  rw [he]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, normPiece]
  rw [Finset.sum_eq_single (localLogNorm A J (k:G))]
  · simp
  · intro r hr hne
    simp [Ne.symm hne]
  · exact fun h => (h (mem_normValues A I J k)).elim

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.FiniteSourceTransport

end

end
