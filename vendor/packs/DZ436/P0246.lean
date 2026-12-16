-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib
public import DZ436.P0245

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RepresentationsAndFixedLevels
section






namespace DedekindZetaZeroFree

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

def SmoothVector (ρ : Representation ℂ G V) (v : V) : Prop :=
  ∃ J : OpenSubgroup G, ∀ j ∈ J, ρ j v = v

def SmoothRepresentation (ρ : Representation ℂ G V) : Prop :=
  ∀ v, SmoothVector ρ v

def fixedSubmodule (ρ : Representation ℂ G V) (J : Subgroup G) : Submodule ℂ V where
  carrier := {v | ∀ j : J, ρ (j : G) v = v}
  zero_mem' := by intro j; simp
  add_mem' := by intro x y hx hy j; simp [hx j, hy j]
  smul_mem' := by intro a x hx j; simp [hx j]

structure CompactOpenLevel (G : Type*) [Group G] [TopologicalSpace G] where
  toOpenSubgroup : OpenSubgroup G
  isCompact : IsCompact (toOpenSubgroup : Set G)

instance : CoeTC (CompactOpenLevel G) (OpenSubgroup G) where
  coe := CompactOpenLevel.toOpenSubgroup

def Admissible (ρ : Representation ℂ G V) : Prop :=
  ∀ J : CompactOpenLevel G, Module.Finite ℂ (fixedSubmodule ρ (J.toOpenSubgroup : Subgroup G))

def rightTranslate (g : G) (f : G → ℂ) : G → ℂ := fun x => f (x * g)

@[simp] theorem mem_fixedSubmodule (ρ : Representation ℂ G V) (J : Subgroup G) (v : V) :
    v ∈ fixedSubmodule ρ J ↔ ∀ j ∈ J, ρ j v = v := by
  constructor
  · intro h j hj; exact h ⟨j, hj⟩
  · intro h j; exact h j j.property

def rightTranslationRepresentation : Representation ℂ G (G → ℂ) where
  toFun g :=
    { toFun := rightTranslate g
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    ext f x
    change f (x * 1) = f x
    simp
  map_mul' g h := by
    ext f x
    change f (x * (g * h)) = f ((x * g) * h)
    rw [mul_assoc]

@[simp] theorem rightTranslationRepresentation_apply (g : G) (f : G → ℂ) (x : G) :
    rightTranslationRepresentation g f x = f (x * g) := rfl

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.SubmodulesAndQuotients
section






namespace DedekindZetaZeroFree

open scoped Topology

def smoothSubmodule {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Submodule ℂ V :=
  Submodule.span ℂ {v : V | SmoothVector ρ v}

@[simp] theorem mem_smoothSubmodule {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (v : V) :
    v ∈ smoothSubmodule ρ ↔ SmoothVector ρ v := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hv
    | zero => exact ⟨⊤, by simp⟩
    | add x y hx hy hxsm hysm =>
      rcases hxsm with ⟨J, hJ⟩
      rcases hysm with ⟨K, hK⟩
      exact ⟨J ⊓ K, fun j hj => by simp [hJ j hj.1, hK j hj.2]⟩
    | smul a x hx hxsm =>
      rcases hxsm with ⟨J, hJ⟩
      exact ⟨J, fun j hj => by simp [hJ j hj]⟩
  · intro hv
    exact Submodule.subset_span hv

theorem smoothSubmodule_stable {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    smoothSubmodule ρ ≤ (smoothSubmodule ρ).comap (ρ g) := by
  intro v hv
  rw [Submodule.mem_comap, mem_smoothSubmodule]
  rcases (mem_smoothSubmodule ρ v).mp hv with ⟨J, hJ⟩
  refine ⟨J.comap (MulAut.conj g⁻¹).toMonoidHom
    (IsTopologicalGroup.continuous_conj g⁻¹), ?_⟩
  intro j hj
  have hfix := hJ (g⁻¹ * j * g) (by simpa [MulAut.conj_apply] using hj)
  have heq : j * g = g * (g⁻¹ * j * g) := by group
  calc
    ρ j (ρ g v) = ρ (j * g) v := by simp [map_mul, Module.End.mul_apply]
    _ = ρ g (ρ (g⁻¹ * j * g) v) := by rw [heq]; simp [map_mul, Module.End.mul_apply]
    _ = ρ g v := by rw [hfix]

def smoothPart {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    Representation ℂ G (smoothSubmodule ρ) :=
  ρ.subrepresentation (smoothSubmodule ρ) (smoothSubmodule_stable ρ)

theorem smoothPart_smooth {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : SmoothRepresentation (smoothPart ρ) := by
  intro v
  rcases (mem_smoothSubmodule ρ v.val).mp v.property with ⟨J, hJ⟩
  exact ⟨J, fun j hj => Subtype.ext (hJ j hj)⟩

theorem smoothVector_iff_compactOpen_fixed {G V : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (hcompactOpen : ∀ U ∈ 𝓝 (1 : G),
      ∃ J : CompactOpenLevel G, (J.toOpenSubgroup : Set G) ⊆ U)
    (ρ : Representation ℂ G V) (v : V) :
    SmoothVector ρ v ↔ ∃ J : CompactOpenLevel G,
      v ∈ fixedSubmodule ρ (J.toOpenSubgroup : Subgroup G) := by
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨J, hJ⟩ := hcompactOpen (U : Set G) U.mem_nhds_one
    exact ⟨J, fun j => hU j (hJ j.property)⟩
  · rintro ⟨J, hJ⟩
    exact ⟨J.toOpenSubgroup, fun j hj => hJ ⟨j, hj⟩⟩

theorem smoothRepresentation_subrepresentation {G V : Type*} [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ)
    (W : Submodule ℂ V) (hW : ∀ g : G, W ≤ W.comap (ρ g)) :
    SmoothRepresentation (ρ.subrepresentation W hW) := by
  intro v
  rcases hρ v.val with ⟨J, hJ⟩
  exact ⟨J, fun j hj => Subtype.ext (hJ j hj)⟩

theorem smoothRepresentation_quotient {G V : Type*} [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ)
    (W : Submodule ℂ V) (hW : ∀ g : G, W ≤ W.comap (ρ g)) :
    SmoothRepresentation (ρ.quotient W hW) := by
  intro v
  obtain ⟨w, rfl⟩ := W.mkQ_surjective v
  rcases hρ w with ⟨J, hJ⟩
  refine ⟨J, fun j hj => ?_⟩
  change W.mapQ W (ρ j) (hW j) (Submodule.Quotient.mk w) = Submodule.Quotient.mk w
  rw [Submodule.mapQ_apply, hJ j hj]

theorem intertwiningMap_fixedSubmodule {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : Representation.IntertwiningMap ρ σ) (J : Subgroup G) :
    (fixedSubmodule ρ J).map f.toLinearMap ≤ fixedSubmodule σ J := by
  rintro v ⟨w, hw, rfl⟩
  intro j
  change σ j (f w) = f w
  rw [← f.isIntertwining, hw j]

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ContinuousWhittakerFunctionals
section






noncomputable section

namespace DedekindZetaZeroFree

def Whittaker {K G V : Type*} [AddCommGroup K] [TopologicalSpace K]
    [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (ρ : Representation ℂ G V) (n : ContinuousMonoidHom (Multiplicative K) G)
    (ψ : ContinuousMonoidHom (Multiplicative K) ℂˣ) : Submodule ℂ (V →L[ℂ] ℂ) where
  carrier := {ℓ | ∀ t v, ℓ (ρ (n t) v) = (ψ t : ℂ) * ℓ v}
  zero_mem' := by simp
  add_mem' := by
    intro ℓ m hℓ hm t v
    simp only [ContinuousLinearMap.add_apply, hℓ t v, hm t v, mul_add]
  smul_mem' := by
    intro c ℓ hℓ t v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hℓ t v]
    ring

def CanonicalSmoothModule (V : Type*) [AddCommGroup V] [Module ℂ V] := V
  deriving AddCommGroup, Module ℂ

instance canonicalSmoothModuleTopology (V : Type*) [AddCommGroup V] [Module ℂ V] :
    TopologicalSpace (CanonicalSmoothModule V) := moduleTopology ℂ (CanonicalSmoothModule V)

def canonicalSmoothModuleEquiv (V : Type*) [AddCommGroup V] [Module ℂ V] :
    CanonicalSmoothModule V ≃ₗ[ℂ] V := LinearEquiv.refl ℂ V

instance canonicalSmoothModuleIsModuleTopology (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsModuleTopology ℂ (CanonicalSmoothModule V) := ⟨rfl⟩

instance canonicalSmoothModuleContinuousAdd (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ContinuousAdd (CanonicalSmoothModule V) := ModuleTopology.continuousAdd ℂ _

instance canonicalSmoothModuleContinuousSMul (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ContinuousSMul ℂ (CanonicalSmoothModule V) := ModuleTopology.continuousSMul ℂ _

def canonicalSmoothRepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    Representation ℂ G (CanonicalSmoothModule V) := ρ

theorem canonicalSmoothModule_linear_continuous {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℂ W]
    (f : CanonicalSmoothModule V →ₗ[ℂ] W) : Continuous f := by
  exact IsModuleTopology.continuous_of_linearMap f

theorem smoothRepresentation_orbit_isLocallyConstant {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (v : V) :
    IsLocallyConstant (fun g : G => ρ g v) := by
  obtain ⟨J, hJ⟩ := hρ v
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{x : G | g⁻¹ * x ∈ J},
    J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simpa using J.one_mem
  · intro x hx
    have heq := congrArg (fun w => ρ g w) (hJ (g⁻¹ * x) hx)
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using heq

def algebraicWhittaker {K G V : Type*} [AddCommGroup K] [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (n : Multiplicative K →* G) (ψ : Multiplicative K →* ℂˣ) :
    Submodule ℂ (V →ₗ[ℂ] ℂ) where
  carrier := {ℓ | ∀ t v, ℓ (ρ (n t) v) = (ψ t : ℂ) * ℓ v}
  zero_mem' := by simp
  add_mem' := by
    intro ℓ m hℓ hm t v
    simp only [LinearMap.add_apply, hℓ t v, hm t v, mul_add]
  smul_mem' := by
    intro c ℓ hℓ t v
    simp only [LinearMap.smul_apply, smul_eq_mul, hℓ t v]
    ring

@[simp] theorem mem_algebraicWhittaker {K G V : Type*} [AddCommGroup K] [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (n : Multiplicative K →* G) (ψ : Multiplicative K →* ℂˣ) (ℓ : V →ₗ[ℂ] ℂ) :
    ℓ ∈ algebraicWhittaker ρ n ψ ↔ ∀ t v, ℓ (ρ (n t) v) = (ψ t : ℂ) * ℓ v := Iff.rfl

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.CuspidalUnitarization
section






namespace DedekindZetaZeroFree.CuspidalFiniteCosetForm

variable {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]

def coefficient (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V) (v : V) : G → ℂ :=
  fun g => ℓ (ρ g v)

abbrev LeftCosets (U : CompactOpenLevel G) :=
  Quotient (MulAction.orbitRel (U.toOpenSubgroup : Subgroup G) G)

def cosetMk (U : CompactOpenLevel G) (g : G) : LeftCosets U :=
  Quotient.mk _ g

def FixesFunctional (ρ : Representation ℂ G V) (U : CompactOpenLevel G)
    (ℓ : Module.Dual ℂ V) : Prop :=
  ∀ u ∈ U.toOpenSubgroup, ∀ v : V, ℓ (ρ u v) = ℓ v

noncomputable def descendedCoefficient (ρ : Representation ℂ G V)
    (ℓ : Module.Dual ℂ V) (U : CompactOpenLevel G) (v : V) : LeftCosets U → ℂ :=
  fun q => coefficient ρ ℓ v q.out

noncomputable def form (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (v w : V) : ℂ :=
  ∑ᶠ q : LeftCosets U,
    descendedCoefficient ρ ℓ U v q * star (descendedCoefficient ρ ℓ U w q)

theorem exists_fixing_level [IsTopologicalGroup G]
    (hBasis : ∀ J : OpenSubgroup G, ∃ U : CompactOpenLevel G,
      U.toOpenSubgroup ≤ J)
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (hℓ : SmoothVector ρ.dual ℓ) :
    ∃ U : CompactOpenLevel G, FixesFunctional ρ U ℓ := by
  rcases hℓ with ⟨J, hJ⟩
  rcases hBasis J with ⟨U, hUJ⟩
  refine ⟨U, fun u hu v => ?_⟩
  have h := congrArg (fun f : Module.Dual ℂ V => f v)
    (hJ u⁻¹ (J.inv_mem (hUJ hu)))
  simpa [Representation.dual, Module.Dual.transpose_apply] using h

theorem descendedCoefficient_eq (ρ : Representation ℂ G V)
    (ℓ : Module.Dual ℂ V) (U : CompactOpenLevel G)
    (hU : FixesFunctional ρ U ℓ) (v : V) (q : LeftCosets U)
    (g : G) (hg : cosetMk U g = q) :
    descendedCoefficient ρ ℓ U v q = coefficient ρ ℓ v g := by
  have he : cosetMk U q.out = cosetMk U g := (Quotient.out_eq q).trans hg.symm
  rcases Quotient.exact he with ⟨u, hu⟩
  change (u : G) * g = q.out at hu
  simp only [descendedCoefficient, coefficient, ← hu, map_mul, Module.End.mul_apply]
  exact hU u u.property (ρ g v)

theorem descendedCoefficient_finite_support [IsTopologicalGroup G] [T2Space G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (v : V) (hc : HasCompactSupport (coefficient ρ ℓ v)) :
    (Function.support (descendedCoefficient ρ ℓ U v)).Finite := by
  have hlc : IsLocallyConstant (cosetMk U) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro g
    refine ⟨(fun u : G => u * g) '' (U.toOpenSubgroup : Set G),
      isOpenMap_mul_right g _ U.toOpenSubgroup.isOpen, ⟨1, U.toOpenSubgroup.one_mem, by simp⟩, ?_⟩
    rintro x ⟨u, hu, rfl⟩
    exact Quotient.sound ⟨⟨u, hu⟩, rfl⟩
  letI : CompactSpace (tsupport (coefficient ρ ℓ v)) := isCompact_iff_compactSpace.mp hc.isCompact
  have hf := (hlc.comp_continuous
    (continuous_subtype_val : Continuous (fun x : tsupport (coefficient ρ ℓ v) => (x : G)))).range_finite
  apply hf.subset
  intro q hq
  refine ⟨⟨q.out, ?_⟩, Quotient.out_eq q⟩
  apply subset_closure
  exact hq

private theorem pair_finite [IsTopologicalGroup G] [T2Space G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (hc : ∀ v : V, HasCompactSupport (coefficient ρ ℓ v)) (v w : V) :
    (Function.support (fun q => descendedCoefficient ρ ℓ U v q *
      star (descendedCoefficient ρ ℓ U w q))).Finite := by
  apply (descendedCoefficient_finite_support ρ ℓ U hU v (hc v)).subset
  intro q hq
  exact fun hz => hq (by simp [hz])

private theorem form_add_left [IsTopologicalGroup G] [T2Space G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (hc : ∀ v : V, HasCompactSupport (coefficient ρ ℓ v)) (v₁ v₂ w : V) :
    form ρ ℓ U (v₁ + v₂) w = form ρ ℓ U v₁ w + form ρ ℓ U v₂ w := by
  unfold form
  simp only [descendedCoefficient, coefficient, map_add, add_mul]
  exact finsum_add_distrib (pair_finite ρ ℓ U hU hc v₁ w) (pair_finite ρ ℓ U hU hc v₂ w)

private theorem form_smul_left (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (a : ℂ) (v w : V) :
    form ρ ℓ U (a • v) w = a * form ρ ℓ U v w := by
  unfold form
  simp only [descendedCoefficient, coefficient, map_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum _ _).symm

private theorem form_hermitian (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (v w : V) :
    form ρ ℓ U v w = star (form ρ ℓ U w v) := by
  unfold form
  change _ = (starAddEquiv : ℂ ≃+ ℂ) _
  rw [AddEquiv.map_finsum]
  apply finsum_congr
  intro q
  simp [mul_comm]

def rightCosetEquiv (U : CompactOpenLevel G) (g : G) : LeftCosets U ≃ LeftCosets U where
  toFun := Quotient.map (fun x => x * g) (by
    rintro a b ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (u : G) * (b * g) = a * g
    change (u : G) * b = a at hu
    rw [← mul_assoc, hu])
  invFun := Quotient.map (fun x => x * g⁻¹) (by
    rintro a b ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (u : G) * (b * g⁻¹) = a * g⁻¹
    change (u : G) * b = a at hu
    rw [← mul_assoc, hu])
  left_inv q := by induction q using Quotient.inductionOn; simp [mul_assoc]
  right_inv q := by induction q using Quotient.inductionOn; simp [mul_assoc]

private theorem form_invariant (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ) (g : G) (v w : V) :
    form ρ ℓ U (ρ g v) (ρ g w) = form ρ ℓ U v w := by
  have he (v : V) (q : LeftCosets U) : descendedCoefficient ρ ℓ U (ρ g v) q =
      descendedCoefficient ρ ℓ U v (rightCosetEquiv U g q) := by
    rw [descendedCoefficient_eq ρ ℓ U hU v _ (q.out * g)]
    · simp [descendedCoefficient, coefficient, map_mul, Module.End.mul_apply]
    · exact congrArg (rightCosetEquiv U g) (Quotient.out_eq q)
  unfold form
  simp_rw [he]
  exact finsum_comp_equiv (rightCosetEquiv U g)
    (f := fun q => descendedCoefficient ρ ℓ U v q * star (descendedCoefficient ρ ℓ U w q))

private theorem coefficient_separates (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0) (v : V) (hv : v ≠ 0) :
    ∃ g : G, coefficient ρ ℓ v g ≠ 0 := by
  let K : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {v | ∀ g : G, coefficient ρ ℓ v g = 0}
          zero_mem' := by simp [coefficient]
          add_mem' := by intro x y hx hy g; simp [coefficient] at *; simp [hx g, hy g]
          smul_mem' := by intro a x hx g; simp [coefficient] at *; simp [hx g] }
      apply_mem_toSubmodule := by
        intro g x hx h
        simpa [coefficient, map_mul, Module.End.mul_apply] using hx (h * g) }
  have hK : K = ⊥ := by
    rcases eq_bot_or_eq_top K with h | h
    · exact h
    · exfalso
      apply hℓ
      ext x
      have hx : x ∈ K := by rw [h]; trivial
      simpa [coefficient] using hx 1
  by_contra hn
  have hx : v ∈ K := by
    change ∀ g, coefficient ρ ℓ v g = 0
    simpa using hn
  rw [hK] at hx
  exact hv hx

private theorem diagonal_sum [IsTopologicalGroup G] [T2Space G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (v : V) (hc : HasCompactSupport (coefficient ρ ℓ v)) :
    form ρ ℓ U v v =
      ((∑ q ∈ (descendedCoefficient_finite_support ρ ℓ U hU v hc).toFinset,
        Complex.normSq (descendedCoefficient ρ ℓ U v q)) : ℝ) := by
  classical
  unfold form
  rw [finsum_eq_sum_of_support_subset _ (s :=
    (descendedCoefficient_finite_support ρ ℓ U hU v hc).toFinset)]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact Complex.mul_conj _
  · intro q hq
    apply (descendedCoefficient_finite_support ρ ℓ U hU v hc).mem_toFinset.mpr
    exact fun hz => hq (by simp [hz])

theorem unitarization [IsTopologicalGroup G] [T2Space G]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ)
    (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (hc : ∀ v : V, HasCompactSupport (coefficient ρ ℓ v)) :
    (∀ v : V, (Function.support (descendedCoefficient ρ ℓ U v)).Finite) ∧
    (∀ v₁ v₂ w : V, form ρ ℓ U (v₁ + v₂) w =
      form ρ ℓ U v₁ w + form ρ ℓ U v₂ w) ∧
    (∀ (a : ℂ) (v w : V), form ρ ℓ U (a • v) w = a * form ρ ℓ U v w) ∧
    (∀ v w₁ w₂ : V, form ρ ℓ U v (w₁ + w₂) =
      form ρ ℓ U v w₁ + form ρ ℓ U v w₂) ∧
    (∀ (a : ℂ) (v w : V), form ρ ℓ U v (a • w) =
      star a * form ρ ℓ U v w) ∧
    (∀ v w : V, form ρ ℓ U v w = star (form ρ ℓ U w v)) ∧
    (∀ v : V, (form ρ ℓ U v v).im = 0 ∧ 0 ≤ (form ρ ℓ U v v).re) ∧
    (∀ v : V, v ≠ 0 → 0 < (form ρ ℓ U v v).re) ∧
    (∀ (g : G) (v w : V), form ρ ℓ U (ρ g v) (ρ g w) = form ρ ℓ U v w) ∧
    (∀ w : V, ∃ L : Module.Dual ℂ V,
      (∀ v : V, L v = form ρ ℓ U v w) ∧ SmoothVector ρ.dual L) := by
  classical
  have hadd := form_add_left ρ ℓ U hU hc
  have hsmul := form_smul_left ρ ℓ U
  have hherm := form_hermitian ρ ℓ U
  have hinv := form_invariant ρ ℓ U hU
  have hnonneg (v : V) : (form ρ ℓ U v v).im = 0 ∧ 0 ≤ (form ρ ℓ U v v).re := by
    rw [diagonal_sum ρ ℓ U hU v (hc v)]
    simp only [Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨trivial, Finset.sum_nonneg (fun q hq => Complex.normSq_nonneg _)⟩
  have hpos (v : V) (hv : v ≠ 0) : 0 < (form ρ ℓ U v v).re := by
    rcases coefficient_separates ρ ℓ hℓ v hv with ⟨g, hg⟩
    have hq : descendedCoefficient ρ ℓ U v (cosetMk U g) ≠ 0 := by
      rwa [descendedCoefficient_eq ρ ℓ U hU v _ g rfl]
    rw [diagonal_sum ρ ℓ U hU v (hc v), Complex.ofReal_re]
    apply Finset.sum_pos'
    · intro q hq; exact Complex.normSq_nonneg _
    · exact ⟨cosetMk U g,
        (descendedCoefficient_finite_support ρ ℓ U hU v (hc v)).mem_toFinset.mpr hq,
        Complex.normSq_pos.mpr hq⟩
  refine ⟨fun v => descendedCoefficient_finite_support ρ ℓ U hU v (hc v),
    hadd, hsmul, ?_, ?_, hherm, hnonneg, hpos, hinv, ?_⟩
  · intro v w₁ w₂
    rw [hherm, hadd, star_add]
    rw [← hherm v w₁, ← hherm v w₂]
  · intro a v w
    rw [hherm, hsmul, star_mul, ← hherm v w, mul_comm]
  · intro w
    let L : Module.Dual ℂ V :=
      { toFun := fun v => form ρ ℓ U v w
        map_add' := fun v₁ v₂ => hadd v₁ v₂ w
        map_smul' := fun a v => hsmul a v w }
    refine ⟨L, fun v => rfl, ?_⟩
    rcases hρ w with ⟨J, hJ⟩
    refine ⟨J, fun j hj => ?_⟩
    ext v
    change form ρ ℓ U (ρ j⁻¹ v) w = form ρ ℓ U v w
    have hw := hJ j⁻¹ (J.inv_mem hj)
    calc
      form ρ ℓ U (ρ j⁻¹ v) w = form ρ ℓ U (ρ j⁻¹ v) (ρ j⁻¹ w) := by rw [hw]
      _ = form ρ ℓ U v w := hinv j⁻¹ v w

end DedekindZetaZeroFree.CuspidalFiniteCosetForm

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.EquivariantSmoothSections
section






namespace DedekindZetaZeroFree

open scoped Topology NNReal

section Sections
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℂ E]
    (H : Subgroup G) (τ : Representation ℂ H E) (d : H →* (ℝ≥0)ˣ)

def normalizedSectionRepresentation : Representation ℂ H E where
  toFun h := (((d h : ℝ≥0) : ℝ) : ℂ) • τ h
  map_one' := by ext v; simp
  map_mul' := by
    intro h k
    ext v
    simp only [Module.End.mul_apply, LinearMap.smul_apply, map_mul, Units.val_mul,
      NNReal.coe_mul, Complex.ofReal_mul, map_smul, smul_smul]
    rw [mul_comm]

@[simp] theorem normalizedSectionRepresentation_apply (h : H) (v : E) :
    normalizedSectionRepresentation H τ d h v =
      (((d h : ℝ≥0) : ℝ) : ℂ) • τ h v := rfl

def EqSections : Submodule ℂ (G → E) where
  carrier := {f | ∀ (h : H) (g : G),
    f ((h : G) * g) = normalizedSectionRepresentation H τ d h (f g)}
  zero_mem' := by intro h g; simp
  add_mem' := by intro f k hf hk h g; simp [hf h g, hk h g]
  smul_mem' := by intro a f hf h g; simp [hf h g]

@[simp] theorem mem_EqSections (f : G → E) : f ∈ EqSections H τ d ↔
    ∀ (h : H) (g : G), f ((h : G) * g) =
      (((d h : ℝ≥0) : ℝ) : ℂ) • τ h (f g) := Iff.rfl

def eqSectionsRepresentation : Representation ℂ G (EqSections H τ d) where
  toFun a :=
    { toFun := fun f => ⟨fun g => f.val (g * a), by
        intro h g
        simpa only [mul_assoc] using f.property h (g * a)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f g; simp
  map_mul' := by intros; ext f g; simp [mul_assoc]

@[simp] theorem eqSectionsRepresentation_apply (a g : G) (f : EqSections H τ d) :
    (eqSectionsRepresentation H τ d a f).val g = f.val (g * a) := rfl

def LCSections : Submodule ℂ (EqSections H τ d) where
  carrier := {f | IsLocallyConstant (f : G → E)}
  zero_mem' := IsLocallyConstant.zero
  add_mem' := by intro f k hf hk; exact hf.add hk
  smul_mem' := by
    intro a f hf
    exact hf.comp (fun v => a • v)

@[simp] theorem mem_LCSections (f : EqSections H τ d) :
    f ∈ LCSections H τ d ↔ IsLocallyConstant (f : G → E) := Iff.rfl

def SmoothInd : Submodule ℂ (EqSections H τ d) :=
  smoothSubmodule (eqSectionsRepresentation H τ d)

def smoothIndRepresentation : Representation ℂ G (SmoothInd H τ d) :=
  smoothPart (eqSectionsRepresentation H τ d)

theorem smoothIndRepresentation_smooth :
    SmoothRepresentation (G := G) (V := SmoothInd H τ d) (smoothIndRepresentation H τ d) :=
  smoothPart_smooth (eqSectionsRepresentation H τ d)

theorem SmoothInd_le_LCSections : SmoothInd H τ d ≤ LCSections H τ d := by
  intro f hf
  rw [mem_LCSections]
  rw [SmoothInd, mem_smoothSubmodule] at hf
  rcases hf with ⟨J, hJ⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(x * ·) '' (J : Set G), ?_, ?_, ?_⟩
  · exact (Homeomorph.mulLeft x).isOpenMap _ J.isOpen
  · exact ⟨1, J.one_mem, by simp⟩
  · rintro y ⟨j, hj, rfl⟩
    have h := congrFun (congrArg Subtype.val (hJ j hj)) x
    simpa using h

abbrev SectionCosetSpace := Quotient (QuotientGroup.rightRel H)

def HasCompactSupportModH (f : G → E) : Prop :=
  IsCompact (closure ((Quotient.mk (QuotientGroup.rightRel H)) '' Function.support f))

def cosetRightMap (a : G) :
    Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H) :=
  Quot.map (· * a)
    (fun x y (h : (QuotientGroup.rightRel H).r x y) =>
      (by
        rw [QuotientGroup.rightRel_apply] at h ⊢
        have : (y * a) * (x * a)⁻¹ = y * x⁻¹ := by group
        rwa [this] : (QuotientGroup.rightRel H).r (x * a) (y * a)))

private theorem cosetRightMap_mk (a x : G) :
    cosetRightMap H a (Quotient.mk (QuotientGroup.rightRel H) x) =
      Quotient.mk (QuotientGroup.rightRel H) (x * a) := rfl

theorem continuous_cosetRightMap (a : G) : Continuous (cosetRightMap H a) := by
  unfold cosetRightMap
  exact continuous_quot_map _ (continuous_mul_const a)

theorem cosetRightMap_left_inv (a : G) (q : Quotient (QuotientGroup.rightRel H)) :
    cosetRightMap H a⁻¹ (cosetRightMap H a q) = q := by
  induction q using Quotient.inductionOn with
  | h x =>
    rw [cosetRightMap_mk, cosetRightMap_mk]
    refine Quot.sound ?_
    rw [QuotientGroup.rightRel_apply]
    have : x * ((x * a) * a⁻¹)⁻¹ = 1 := by group
    rw [this]
    exact H.one_mem

def cosetRightHomeomorph (a : G) :
    Quotient (QuotientGroup.rightRel H) ≃ₜ Quotient (QuotientGroup.rightRel H) where
  toFun := cosetRightMap H a
  invFun := cosetRightMap H a⁻¹
  left_inv := cosetRightMap_left_inv H a
  right_inv := fun q => by simpa using cosetRightMap_left_inv H a⁻¹ q
  continuous_toFun := continuous_cosetRightMap H a
  continuous_invFun := continuous_cosetRightMap H a⁻¹

def CompactSmoothInd : Submodule ℂ (SmoothInd H τ d) where
  carrier := {f | HasCompactSupportModH H (f.val : G → E)}
  zero_mem' := by
    change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
      Function.support ((0 : SmoothInd H τ d).val : G → E)))
    simp
  add_mem' := by
    intro f k hf hk
    have hsub : Function.support ((f + k).val : G → E) ⊆
        Function.support (f.val : G → E) ∪ Function.support (k.val : G → E) := by
      intro g hg
      simp only [Set.mem_union, Function.mem_support]
      by_contra h
      simp only [not_or, not_not] at h
      exact hg (by simp [Submodule.coe_add, h.1, h.2])
    have himg : Quotient.mk (QuotientGroup.rightRel H) '' Function.support ((f + k).val : G → E) ⊆
        Quotient.mk (QuotientGroup.rightRel H) '' Function.support (f.val : G → E) ∪
        Quotient.mk (QuotientGroup.rightRel H) '' Function.support (k.val : G → E) :=
      (Set.image_mono hsub).trans (le_of_eq (Set.image_union _ _ _))
    change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
      Function.support ((f + k).val : G → E)))
    change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
      Function.support (f.val : G → E))) at hf
    change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
      Function.support (k.val : G → E))) at hk
    exact (hf.union hk).of_isClosed_subset isClosed_closure
      ((closure_mono himg).trans (le_of_eq closure_union))
  smul_mem' := by
    intro c f hf
    have hsub : Function.support ((c • f).val : G → E) ⊆ Function.support (f.val : G → E) := by
      intro g hg
      simp only [Function.mem_support]
      intro h
      exact hg (by simp [Submodule.coe_smul, h])
    change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
      Function.support ((c • f).val : G → E)))
    change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
      Function.support (f.val : G → E))) at hf
    exact hf.of_isClosed_subset isClosed_closure (closure_mono (Set.image_mono hsub))

private theorem smoothIndRepresentation_val (a : G) (f : SmoothInd H τ d) (g : G) :
    ((smoothIndRepresentation H τ d a f).val : G → E) g = (f.val : G → E) (g * a) := rfl

theorem CompactSmoothInd_stable (a : G) :
    CompactSmoothInd H τ d ≤ (CompactSmoothInd H τ d).comap
      (smoothIndRepresentation H τ d a) := by
  intro f hf
  rw [Submodule.mem_comap]
  change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
    Function.support ((smoothIndRepresentation H τ d a f).val : G → E)))
  change IsCompact (closure (Quotient.mk (QuotientGroup.rightRel H) ''
    Function.support (f.val : G → E))) at hf
  have hsupp : Function.support ((smoothIndRepresentation H τ d a f).val : G → E) =
      (· * a⁻¹) '' Function.support (f.val : G → E) := by
    ext g
    simp only [Function.mem_support, Set.mem_image, smoothIndRepresentation_val]
    constructor
    · intro hg
      exact ⟨g * a, hg, by group⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hsupp]
  have hcomp : (Quotient.mk (QuotientGroup.rightRel H)) ∘ (· * a⁻¹) =
      cosetRightMap H a⁻¹ ∘ (Quotient.mk (QuotientGroup.rightRel H)) := by
    funext x
    exact (cosetRightMap_mk H a⁻¹ x).symm
  have himg : Quotient.mk (QuotientGroup.rightRel H) ''
        ((· * a⁻¹) '' Function.support (f.val : G → E)) =
      cosetRightMap H a⁻¹ '' (Quotient.mk (QuotientGroup.rightRel H) ''
        Function.support (f.val : G → E)) := by
    rw [← Set.image_comp (Quotient.mk (QuotientGroup.rightRel H)) (· * a⁻¹)
        (Function.support (f.val : G → E)),
      ← Set.image_comp (cosetRightMap H a⁻¹) (Quotient.mk (QuotientGroup.rightRel H))
        (Function.support (f.val : G → E)), hcomp]
  rw [himg]
  have hcompact : IsCompact (cosetRightMap H a⁻¹ '' closure
      (Quotient.mk (QuotientGroup.rightRel H) '' Function.support (f.val : G → E))) :=
    hf.image (cosetRightHomeomorph H a⁻¹).continuous
  have hcl : closure (cosetRightMap H a⁻¹ ''
      (Quotient.mk (QuotientGroup.rightRel H) '' Function.support (f.val : G → E))) =
      cosetRightMap H a⁻¹ '' closure
        (Quotient.mk (QuotientGroup.rightRel H) '' Function.support (f.val : G → E)) :=
    (Homeomorph.image_closure (cosetRightHomeomorph H a⁻¹) _).symm
  rw [hcl]
  exact hcompact

def compactSmoothIndRepresentation :
    Representation ℂ G (CompactSmoothInd H τ d) :=
  (smoothIndRepresentation H τ d).subrepresentation
    (CompactSmoothInd H τ d) (CompactSmoothInd_stable H τ d)

end Sections

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompactOpenFixedExactness
section






namespace DedekindZetaZeroFree
open scoped Topology

section Averaging
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup V] [Module ℂ V]

structure FiniteAveragingLevel (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (v : V) where
  subgroup : Subgroup U.toOpenSubgroup
  isOpen : IsOpen (subgroup : Set U.toOpenSubgroup)
  isNormal : subgroup.Normal
  finite : Finite (U.toOpenSubgroup ⧸ subgroup)
  fixes : ∀ h : subgroup, ρ (h.val.val : G) v = v

theorem compactOpen_stabilizer_core (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (v : V) (H : OpenSubgroup U.toOpenSubgroup)
    (hH : ∀ h : H, ρ (h.val.val : G) v = v) :
    IsOpen ((H.toSubgroup.normalCore : Subgroup U.toOpenSubgroup) : Set U.toOpenSubgroup) ∧
    Finite (U.toOpenSubgroup ⧸ H.toSubgroup.normalCore) ∧
    (∀ h : H.toSubgroup.normalCore, ρ (h.val.val : G) v = v) := by
  haveI : IsTopologicalGroup ↥U.toOpenSubgroup := by
    change IsTopologicalGroup ↥U.toOpenSubgroup.toSubgroup
    infer_instance
  haveI : CompactSpace U.toOpenSubgroup :=
    isCompact_iff_compactSpace.mp U.isCompact
  haveI : Finite (U.toOpenSubgroup ⧸ H.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen
  haveI : Subgroup.FiniteIndex H.toSubgroup := Subgroup.finiteIndex_of_finite_quotient
  haveI : Subgroup.FiniteIndex H.toSubgroup.normalCore := inferInstance
  haveI : Finite (U.toOpenSubgroup ⧸ H.toSubgroup.normalCore) := inferInstance
  refine ⟨?_, inferInstance, ?_⟩
  · exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ H.isClosed)
  · intro h
    exact hH ⟨h.val, Subgroup.normalCore_le H.toSubgroup h.property⟩

theorem exists_finiteAveragingLevel (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) (v : V) :
    Nonempty (FiniteAveragingLevel ρ U v) := by
  obtain ⟨J, hJ⟩ := hρ v
  let H : OpenSubgroup U.toOpenSubgroup :=
    J.comap U.toOpenSubgroup.subtype continuous_subtype_val
  have hH : ∀ h : H, ρ (h.val.val : G) v = v := by
    intro h
    exact hJ _ h.property
  obtain ⟨hopen, hfin, hfix⟩ := compactOpen_stabilizer_core ρ U v H hH
  exact ⟨{ subgroup := H.toSubgroup.normalCore
           isOpen := hopen
           isNormal := Subgroup.normalCore_normal H.toSubgroup
           finite := hfin
           fixes := hfix }⟩

noncomputable def finiteQuotientAverage (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (K : Subgroup U.toOpenSubgroup)
    [Finite (U.toOpenSubgroup ⧸ K)]
    (r : (U.toOpenSubgroup ⧸ K) → U.toOpenSubgroup) (v : V) : V := by
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K)
  exact (Nat.card (U.toOpenSubgroup ⧸ K) : ℂ)⁻¹ •
    ∑ x : U.toOpenSubgroup ⧸ K, ρ (r x : G) v

private theorem orbit_eq_of_coset_eq (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (v : V) (K : Subgroup U.toOpenSubgroup)
    (hfix : ∀ h : K, ρ (h.val.val : G) v = v)
    (a b : U.toOpenSubgroup) (hab : (QuotientGroup.mk a : U.toOpenSubgroup ⧸ K) = QuotientGroup.mk b) :
    ρ (a : G) v = ρ (b : G) v := by
  have hm := QuotientGroup.eq.mp hab
  have hf := hfix ⟨a⁻¹ * b, hm⟩
  have he := congrArg (ρ (a : G)) hf
  simpa [map_mul, Module.End.mul_apply] using he.symm

noncomputable def finiteAverageMap (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (K : Subgroup U.toOpenSubgroup)
    [Finite (U.toOpenSubgroup ⧸ K)]
    (r : (U.toOpenSubgroup ⧸ K) → U.toOpenSubgroup) : V →ₗ[ℂ] V := by
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K)
  exact (Nat.card (U.toOpenSubgroup ⧸ K) : ℂ)⁻¹ • ∑ x, ρ (r x : G)

private theorem finiteAverageMap_apply (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (K : Subgroup U.toOpenSubgroup)
    [Finite (U.toOpenSubgroup ⧸ K)]
    (r : (U.toOpenSubgroup ⧸ K) → U.toOpenSubgroup) (v : V) :
    finiteAverageMap ρ U K r v = finiteQuotientAverage ρ U K r v := by
  classical
  simp [finiteAverageMap, finiteQuotientAverage, LinearMap.sum_apply]

 theorem finiteAverage_constant (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (K : Subgroup U.toOpenSubgroup)
    [Finite (U.toOpenSubgroup ⧸ K)]
    (r : (U.toOpenSubgroup ⧸ K) → U.toOpenSubgroup) (v : V)
    (hv : ∀ g : U.toOpenSubgroup, ρ (g : G) v = v) :
    finiteQuotientAverage ρ U K r v = v := by
  classical
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K)
  unfold finiteQuotientAverage
  simp only [hv, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hn : (Nat.card (U.toOpenSubgroup ⧸ K) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  rw [inv_mul_cancel₀ hn, one_smul]

 theorem finiteAverage_left (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (v : V) (K : FiniteAveragingLevel ρ U v)
    (r : (U.toOpenSubgroup ⧸ K.subgroup) → U.toOpenSubgroup)
    (hr : ∀ x, QuotientGroup.mk (r x) = x) (g : U.toOpenSubgroup) :
    letI := K.finite
    ρ (g : G) (finiteQuotientAverage ρ U K.subgroup r v) =
      finiteQuotientAverage ρ U K.subgroup r v := by
  classical
  letI := K.finite
  letI := K.isNormal
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
  unfold finiteQuotientAverage
  simp only [map_smul, map_sum]
  congr 1
  let e := Equiv.mulLeft (QuotientGroup.mk g : U.toOpenSubgroup ⧸ K.subgroup)
  calc
    ∑ x, ρ (g : G) (ρ (r x : G) v) = ∑ x, ρ (r (e x) : G) v := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Module.End.mul_apply, ← map_mul]
      apply orbit_eq_of_coset_eq ρ U v K.subgroup K.fixes (g * r x) (r (e x))
      rw [QuotientGroup.mk_mul, hr, hr]
      rfl
    _ = ∑ x, ρ (r x : G) v := Equiv.sum_comp e (fun x => ρ (r x : G) v)

private theorem finiteAverage_right (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (v : V) (K : FiniteAveragingLevel ρ U v)
    (r : (U.toOpenSubgroup ⧸ K.subgroup) → U.toOpenSubgroup)
    (hr : ∀ x, QuotientGroup.mk (r x) = x) (g : U.toOpenSubgroup) :
    letI := K.finite
    finiteQuotientAverage ρ U K.subgroup r (ρ (g : G) v) =
      finiteQuotientAverage ρ U K.subgroup r v := by
  classical
  letI := K.finite
  letI := K.isNormal
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
  unfold finiteQuotientAverage
  congr 1
  let e := Equiv.mulRight (QuotientGroup.mk g : U.toOpenSubgroup ⧸ K.subgroup)
  calc
    ∑ x, ρ (r x : G) (ρ (g : G) v) = ∑ x, ρ (r (e x) : G) v := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Module.End.mul_apply, ← map_mul]
      apply orbit_eq_of_coset_eq ρ U v K.subgroup K.fixes (r x * g) (r (e x))
      rw [QuotientGroup.mk_mul, hr, hr]
      rfl
    _ = ∑ x, ρ (r x : G) v := Equiv.sum_comp e (fun x => ρ (r x : G) v)

theorem finiteQuotientAverage_independent (ρ : Representation ℂ G V)
    (U : CompactOpenLevel G) (v : V) (K L : FiniteAveragingLevel ρ U v)
    (r : (U.toOpenSubgroup ⧸ K.subgroup) → U.toOpenSubgroup)
    (s : (U.toOpenSubgroup ⧸ L.subgroup) → U.toOpenSubgroup)
    (hr : ∀ x, QuotientGroup.mk (r x) = x)
    (hs : ∀ x, QuotientGroup.mk (s x) = x) :
    letI := K.finite
    letI := L.finite
    finiteQuotientAverage ρ U K.subgroup r v =
      finiteQuotientAverage ρ U L.subgroup s v := by
  classical
  letI := K.finite
  letI := L.finite
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ L.subgroup)
  let f := finiteAverageMap ρ U K.subgroup r
  have hleft : f (finiteQuotientAverage ρ U L.subgroup s v) =
      finiteQuotientAverage ρ U L.subgroup s v := by
    rw [finiteAverageMap_apply]
    exact finiteAverage_constant ρ U K.subgroup r _ (finiteAverage_left ρ U v L s hs)
  have hright : f (finiteQuotientAverage ρ U L.subgroup s v) =
      finiteQuotientAverage ρ U K.subgroup r v := by
    unfold finiteQuotientAverage
    rw [map_smul, map_sum]
    have hh : ∀ x : U.toOpenSubgroup ⧸ L.subgroup,
        f (ρ (s x : G) v) = f v := by
      intro x
      dsimp [f]
      rw [finiteAverageMap_apply, finiteAverageMap_apply]
      exact finiteAverage_right ρ U v K r hr (s x)
    simp only [hh, Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hn : (Nat.card (U.toOpenSubgroup ⧸ L.subgroup) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    rw [inv_mul_cancel₀ hn, one_smul]
    exact finiteAverageMap_apply ρ U K.subgroup r v
  exact hright.symm.trans hleft

noncomputable def compactOpenAverageFun (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) (v : V) : V := by
  let K := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  letI := K.finite
  exact finiteQuotientAverage ρ U K.subgroup Quotient.out v

private theorem averageFun_eq_level (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) (v : V)
    (K : FiniteAveragingLevel ρ U v) :
    letI := K.finite
    compactOpenAverageFun ρ hρ U v = finiteQuotientAverage ρ U K.subgroup Quotient.out v := by
  let L := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  letI := L.finite
  change finiteQuotientAverage ρ U L.subgroup Quotient.out v = _
  exact finiteQuotientAverage_independent ρ U v L K Quotient.out Quotient.out
    (fun x => Quotient.out_eq x) (fun x => Quotient.out_eq x)

noncomputable def commonLevel (ρ : Representation ℂ G V) (U : CompactOpenLevel G)
    (v w : V) (K : FiniteAveragingLevel ρ U v) (L : FiniteAveragingLevel ρ U w) :
    FiniteAveragingLevel ρ U v where
  subgroup := K.subgroup ⊓ L.subgroup
  isOpen := K.isOpen.inter L.isOpen
  isNormal := by
    letI := K.isNormal
    letI := L.isNormal
    infer_instance
  finite := by
    letI : IsTopologicalGroup U.toOpenSubgroup := by
      change IsTopologicalGroup U.toOpenSubgroup.toSubgroup
      infer_instance
    letI : CompactSpace U.toOpenSubgroup := isCompact_iff_compactSpace.mp U.isCompact
    exact Subgroup.quotient_finite_of_isOpen _ (K.isOpen.inter L.isOpen)
  fixes := fun h => K.fixes ⟨h.val, h.property.1⟩

theorem compactOpenAverageFun_add (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) (v w : V) :
    compactOpenAverageFun ρ hρ U (v + w) =
      compactOpenAverageFun ρ hρ U v + compactOpenAverageFun ρ hρ U w := by
  classical
  let K := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  let L := Classical.choice (exists_finiteAveragingLevel ρ hρ U w)
  let M := commonLevel ρ U v w K L
  let N : FiniteAveragingLevel ρ U w :=
    { M with fixes := fun h => L.fixes ⟨h.val, h.property.2⟩ }
  let P : FiniteAveragingLevel ρ U (v + w) :=
    { M with fixes := fun h => by simp only [map_add, M.fixes h, N.fixes h] }
  letI := M.finite
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ M.subgroup)
  rw [averageFun_eq_level ρ hρ U (v + w) P, averageFun_eq_level ρ hρ U v M,
    averageFun_eq_level ρ hρ U w N]
  unfold finiteQuotientAverage
  simp only [map_add, Finset.sum_add_distrib, smul_add]
  rfl

theorem compactOpenAverageFun_smul (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) (a : ℂ) (v : V) :
    compactOpenAverageFun ρ hρ U (a • v) = a • compactOpenAverageFun ρ hρ U v := by
  classical
  let K := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  let L : FiniteAveragingLevel ρ U (a • v) :=
    { K with fixes := fun h => by simp only [map_smul, K.fixes h] }
  letI := K.finite
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
  rw [averageFun_eq_level ρ hρ U (a • v) L, averageFun_eq_level ρ hρ U v K]
  unfold finiteQuotientAverage
  simp only [map_smul, ← Finset.smul_sum]
  exact smul_comm _ a _

noncomputable def compactOpenAverage (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) : V →ₗ[ℂ] V where
  toFun := compactOpenAverageFun ρ hρ U
  map_add' := compactOpenAverageFun_add ρ hρ U
  map_smul' := compactOpenAverageFun_smul ρ hρ U

theorem compactOpenAverage_eq_finite (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) (v : V)
    (K : FiniteAveragingLevel ρ U v)
    (r : (U.toOpenSubgroup ⧸ K.subgroup) → U.toOpenSubgroup)
    (hr : ∀ x, QuotientGroup.mk (r x) = x) :
    letI := K.finite
    compactOpenAverage ρ hρ U v = finiteQuotientAverage ρ U K.subgroup r v := by
  let L := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  letI := L.finite
  change finiteQuotientAverage ρ U L.subgroup Quotient.out v = _
  exact finiteQuotientAverage_independent ρ U v L K Quotient.out r
    (fun x => Quotient.out_eq x) hr

theorem compactOpenAverage_fixed (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) (v : V)
    (hv : v ∈ fixedSubmodule ρ U.toOpenSubgroup.toSubgroup) :
    compactOpenAverage ρ hρ U v = v := by
  classical
  let K := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  letI := K.finite
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
  rw [compactOpenAverage_eq_finite ρ hρ U v K Quotient.out (fun x => Quotient.out_eq x)]
  unfold finiteQuotientAverage
  have hf : ∀ x : U.toOpenSubgroup ⧸ K.subgroup,
      ρ ((Quotient.out x : U.toOpenSubgroup) : G) v = v :=
    fun x => hv (Quotient.out x)
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hn : (Nat.card (U.toOpenSubgroup ⧸ K.subgroup) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  rw [inv_mul_cancel₀ hn, one_smul]

theorem compactOpenAverage_range (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (U : CompactOpenLevel G) :
    (compactOpenAverage ρ hρ U).range = fixedSubmodule ρ U.toOpenSubgroup.toSubgroup := by
  classical
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    let K := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
    letI := K.finite
    letI := K.isNormal
    letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
    rw [compactOpenAverage_eq_finite ρ hρ U v K Quotient.out (fun x => Quotient.out_eq x)]
    intro u
    unfold finiteQuotientAverage
    simp only [map_smul, map_sum]
    congr 1
    let e := Equiv.mulLeft (QuotientGroup.mk u : U.toOpenSubgroup ⧸ K.subgroup)
    calc
      ∑ x : U.toOpenSubgroup ⧸ K.subgroup, ρ (u : G) (ρ ((Quotient.out x : U.toOpenSubgroup) : G) v) =
          ∑ x : U.toOpenSubgroup ⧸ K.subgroup, ρ ((Quotient.out (e x) : U.toOpenSubgroup) : G) v := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Module.End.mul_apply, ← map_mul]
        exact orbit_eq_of_coset_eq ρ U v K.subgroup K.fixes
          (u * Quotient.out x) (Quotient.out (e x)) (by
            rw [QuotientGroup.mk_mul]
            simp only [QuotientGroup.mk, Quotient.out_eq]
            rfl)
      _ = ∑ x : U.toOpenSubgroup ⧸ K.subgroup, ρ ((Quotient.out x : U.toOpenSubgroup) : G) v :=
        Equiv.sum_comp e (fun x => ρ ((Quotient.out x : U.toOpenSubgroup) : G) v)
  · intro v hv
    exact ⟨v, compactOpenAverage_fixed ρ hρ U v hv⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem compactOpenAverage_natural (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) (hρ : SmoothRepresentation ρ)
    (hσ : SmoothRepresentation σ) (U : CompactOpenLevel G)
    (q : Representation.IntertwiningMap ρ σ) :
    q.toLinearMap.comp (compactOpenAverage ρ hρ U) =
      (compactOpenAverage σ hσ U).comp q.toLinearMap := by
  classical
  apply LinearMap.ext
  intro v
  let K := Classical.choice (exists_finiteAveragingLevel ρ hρ U v)
  let L : FiniteAveragingLevel σ U (q v) :=
    { subgroup := K.subgroup
      isOpen := K.isOpen
      isNormal := K.isNormal
      finite := K.finite
      fixes := fun h => by rw [← q.isIntertwining, K.fixes h] }
  letI := K.finite
  letI := Fintype.ofFinite (U.toOpenSubgroup ⧸ K.subgroup)
  change q (compactOpenAverage ρ hρ U v) = compactOpenAverage σ hσ U (q v)
  rw [compactOpenAverage_eq_finite ρ hρ U v K Quotient.out (fun x => Quotient.out_eq x),
    compactOpenAverage_eq_finite σ hσ U (q v) L Quotient.out (fun x => Quotient.out_eq x)]
  unfold finiteQuotientAverage
  simp only [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  exact Representation.IntertwiningMap.isIntertwining ρ σ q
    ((Quotient.out x : U.toOpenSubgroup) : G) v

def fixedSpaceMap (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (q : Representation.IntertwiningMap ρ σ) (U : Subgroup G) :
    fixedSubmodule ρ U →ₗ[ℂ] fixedSubmodule σ U :=
  (q.toLinearMap.comp (fixedSubmodule ρ U).subtype).codRestrict _ (by
    intro v
    exact intertwiningMap_fixedSubmodule ρ σ q U ⟨v.val, v.property, rfl⟩)

theorem fixedSpaceMap_surjective (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) (hρ : SmoothRepresentation ρ)
    (hσ : SmoothRepresentation σ) (U : CompactOpenLevel G)
    (q : Representation.IntertwiningMap ρ σ) (hq : Function.Surjective q) :
    Function.Surjective (fixedSpaceMap ρ σ q U.toOpenSubgroup.toSubgroup) := by
  intro w
  obtain ⟨v, hv⟩ := hq w.val
  have hav : compactOpenAverage ρ hρ U v ∈ fixedSubmodule ρ U.toOpenSubgroup.toSubgroup := by
    rw [← compactOpenAverage_range ρ hρ U]
    exact LinearMap.mem_range_self _ v
  refine ⟨⟨compactOpenAverage ρ hρ U v, hav⟩, ?_⟩
  apply Subtype.ext
  change q (compactOpenAverage ρ hρ U v) = w.val
  have hn := LinearMap.congr_fun (compactOpenAverage_natural ρ σ hρ hσ U q) v
  change q (compactOpenAverage ρ hρ U v) = compactOpenAverage σ hσ U (q v) at hn
  rw [hn, hv]
  exact compactOpenAverage_fixed σ hσ U w.val w.property

end Averaging

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompactInductionProjectivity
section







namespace DedekindZetaZeroFree.CompactInductionProjectivity

open scoped Topology

section CompactInduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (U : CompactOpenLevel G)

abbrev inducingSubgroup : Subgroup G := U.toOpenSubgroup.toSubgroup

abbrev Cosets := SectionCosetSpace (inducingSubgroup U)

abbrev P := CompactSmoothInd (inducingSubgroup U)
  (Representation.trivial ℂ (inducingSubgroup U) ℂ) 1

noncomputable def representation : Representation ℂ G (P U) :=
  compactSmoothIndRepresentation (inducingSubgroup U)
    (Representation.trivial ℂ (inducingSubgroup U) ℂ) 1

def sectionValue (F : P U) (g : G) : ℂ := F.val.val.val g

@[simp] theorem representation_apply (h g : G) (F : P U) :
    sectionValue U (representation U h F) g = sectionValue U F (g * h) := by
  rfl

theorem sectionValue_left_invariant (F : P U) (u : inducingSubgroup U) (g : G) :
    sectionValue U F ((u : G) * g) = sectionValue U F g := by
  have h := F.val.val.property u g
  change sectionValue U F ((u : G) * g) =
    (1 : ℂ) • sectionValue U F g at h
  simpa only [one_smul] using h

omit [IsTopologicalGroup G] [T2Space G] in
theorem coset_left (u : inducingSubgroup U) (g : G) :
    Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) ((u : G) * g) =
      Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g := by
  apply Quotient.sound
  change (QuotientGroup.rightRel (inducingSubgroup U)) ((u : G) * g) g
  rw [QuotientGroup.rightRel_apply]
  simpa using (inducingSubgroup U).inv_mem u.property

theorem sectionValue_out (F : P U) (g : G) :
    sectionValue U F (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g).out =
      sectionValue U F g := by
  have h := Quotient.exact (Quotient.out_eq
    (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g))
  change (QuotientGroup.rightRel (inducingSubgroup U)) (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g).out g at h
  rw [QuotientGroup.rightRel_apply] at h
  have hi := sectionValue_left_invariant U F ⟨g *
    (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g).out⁻¹, h⟩
    (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g).out
  simpa using hi.symm

noncomputable def finiteCosetSection : (Cosets U →₀ ℂ) →ₗ[ℂ]
    EqSections (inducingSubgroup U)
      (Representation.trivial ℂ (inducingSubgroup U) ℂ) 1 where
  toFun f := ⟨fun g => f (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g),
    by
      intro u g
      change f (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) ((u : G) * g)) =
        (1 : ℂ) • f (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g)
      rw [coset_left, one_smul]⟩
  map_add' := by intros; ext g; simp
  map_smul' := by intros; ext g; simp

@[simp] theorem finiteCosetSection_apply (f : Cosets U →₀ ℂ) (g : G) :
    (finiteCosetSection U f).val g =
      f (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g) := rfl

theorem finiteCosetSection_smooth (f : Cosets U →₀ ℂ) :
    finiteCosetSection U f ∈ SmoothInd (inducingSubgroup U)
      (Representation.trivial ℂ (inducingSubgroup U) ℂ) 1 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simpa using (SmoothInd (inducingSubgroup U)
      (Representation.trivial ℂ (inducingSubgroup U) ℂ) 1).zero_mem
  | add f k hf hk => simpa only [map_add] using
      (SmoothInd (inducingSubgroup U)
        (Representation.trivial ℂ (inducingSubgroup U) ℂ) 1).add_mem hf hk
  | single c a =>
    apply (mem_smoothSubmodule _ _).mpr
    refine ⟨U.toOpenSubgroup.comap (MulAut.conj c.out).toMonoidHom
      (IsTopologicalGroup.continuous_conj c.out), ?_⟩
    intro j hj
    apply Subtype.ext
    funext g
    change Finsupp.single c a (Quotient.mk _ (g * j)) =
      Finsupp.single c a (Quotient.mk _ g)
    have hj' : c.out * j * c.out⁻¹ ∈ inducingSubgroup U := hj
    have heq : (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) (g * j) = c) ↔
        (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g = c) := by
      conv_lhs => rw [← Quotient.out_eq c]
      conv_rhs => rw [← Quotient.out_eq c]
      rw [Quotient.eq, Quotient.eq, QuotientGroup.rightRel_apply,
        QuotientGroup.rightRel_apply]
      have hi : c.out * j⁻¹ * c.out⁻¹ ∈ inducingSubgroup U := by
        simpa [mul_assoc] using (inducingSubgroup U).inv_mem hj'
      have he : c.out * (g * j)⁻¹ =
          (c.out * j⁻¹ * c.out⁻¹) * (c.out * g⁻¹) := by group
      rw [he]
      exact mul_mem_cancel_left hi
    simp only [Finsupp.single_apply, eq_comm (a := c), heq]

noncomputable instance cosetsDiscrete : DiscreteTopology (Cosets U) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro c
  rw [isOpen_coinduced]
  have heq : (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U))) ⁻¹' {c} =
      (fun g : G => c.out * g⁻¹) ⁻¹' (inducingSubgroup U : Set G) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    conv_lhs => rw [← Quotient.out_eq c]
    rw [Quotient.eq, QuotientGroup.rightRel_apply]
    rfl
  change IsOpen ((Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U))) ⁻¹' {c})
  rw [heq]
  exact U.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_inv)

theorem finiteCosetSection_compact_support (f : Cosets U →₀ ℂ) :
    HasCompactSupportModH (inducingSubgroup U) (finiteCosetSection U f).val := by
  have heq : (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U))) ''
      Function.support (finiteCosetSection U f).val = Function.support f := by
    ext c
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hc
      refine ⟨c.out, ?_, Quotient.out_eq c⟩
      simpa only [Function.mem_support, finiteCosetSection_apply, Quotient.out_eq] using hc
  unfold HasCompactSupportModH
  have hfinite : (Function.support f).Finite := by
    rw [Finsupp.fun_support_eq]
    exact f.support.finite_toSet
  rw [heq, hfinite.isClosed.closure_eq]
  exact hfinite.isCompact

theorem sectionValue_finite_coset_support (F : P U) :
    (Function.support (fun c : Cosets U => sectionValue U F c.out)).Finite := by
  apply Set.Finite.subset F.property.finite_of_discrete
  intro c hc
  apply subset_closure
  exact ⟨c.out, hc, Quotient.out_eq c⟩

noncomputable def finiteSupportEquiv : P U ≃ₗ[ℂ] (Cosets U →₀ ℂ) where
  toFun F := Finsupp.ofSupportFinite
    (fun c => sectionValue U F c.out) (sectionValue_finite_coset_support U F)
  invFun f := ⟨⟨finiteCosetSection U f, finiteCosetSection_smooth U f⟩,
    finiteCosetSection_compact_support U f⟩
  left_inv := by
    intro F
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact sectionValue_out U F g
  right_inv := by
    intro f
    ext c
    change f (Quotient.mk _ c.out) = f c
    rw [Quotient.out_eq]
  map_add' := by intros; ext c; rfl
  map_smul' := by intros; ext c; rfl

theorem finiteSupportEquiv_apply (F : P U) (g : G) :
    finiteSupportEquiv U F
      (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g) =
        sectionValue U F g := by
  exact sectionValue_out U F g

noncomputable def finiteSupportRepresentation : Representation ℂ G (Cosets U →₀ ℂ) where
  toFun h := (finiteSupportEquiv U).toLinearMap ∘ₗ representation U h ∘ₗ
    (finiteSupportEquiv U).symm.toLinearMap
  map_one' := by
    ext f
    simp
  map_mul' := by
    intro g h
    ext f
    simp [map_mul, Module.End.mul_apply]

noncomputable def delta : P U :=
  (finiteSupportEquiv U).symm
    (Finsupp.single (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) 1) 1)

theorem delta_apply (g : G) :
    sectionValue U (delta U) g =
      Set.indicator (inducingSubgroup U : Set G) (fun _ => (1 : ℂ)) g := by
  classical
  rw [← finiteSupportEquiv_apply]
  simp only [delta, LinearEquiv.apply_symm_apply]
  change Finsupp.single (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) 1) 1
    (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g) = _
  simp [Finsupp.single_apply, Quotient.eq, QuotientGroup.rightRel_apply, Set.indicator]

theorem delta_fixed (u : inducingSubgroup U) :
    representation U (u : G) (delta U) = delta U := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change sectionValue U (representation U (u : G) (delta U)) g = sectionValue U (delta U) g
  rw [representation_apply, delta_apply, delta_apply]
  have he : g * (u : G) ∈ inducingSubgroup U ↔ g ∈ inducingSubgroup U :=
    mul_mem_cancel_right u.property
  simp only [Set.indicator, Set.mem_setOf_eq]
  change (if g * (u : G) ∈ inducingSubgroup U then (1 : ℂ) else 0) =
    (if g ∈ inducingSubgroup U then 1 else 0)
  rw [he]

theorem finiteSupportEquiv_translate_delta (g : G) :
    finiteSupportEquiv U (representation U g⁻¹ (delta U)) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g) 1 := by
  classical
  ext c
  obtain ⟨k, rfl⟩ := Quotient.exists_rep c
  rw [finiteSupportEquiv_apply, representation_apply, delta_apply]
  simp only [Finsupp.single_apply, Quotient.eq, QuotientGroup.rightRel_apply]
  change (if k * g⁻¹ ∈ inducingSubgroup U then (1 : ℂ) else 0) =
    (if k * g⁻¹ ∈ inducingSubgroup U then 1 else 0)
  rfl

section Target
variable {X : Type*} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)

theorem evaluation_fixed (T : Representation.IntertwiningMap (representation U) ρ) :
    T (delta U) ∈ fixedSubmodule ρ (inducingSubgroup U) := by
  intro u
  rw [← Representation.IntertwiningMap.isIntertwining (representation U) ρ T (u : G) (delta U), delta_fixed]

theorem intertwiningMap_ext
    (S T : Representation.IntertwiningMap (representation U) ρ)
    (h : S (delta U) = T (delta U)) : S = T := by
  classical
  ext F
  obtain ⟨f, rfl⟩ := (finiteSupportEquiv U).symm.surjective F
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f k hf hk => simpa only [map_add] using congrArg₂ (· + ·) hf hk
  | single c a =>
    have he : Finsupp.single c a = a • finiteSupportEquiv U
        (representation U c.out⁻¹ (delta U)) := by
      rw [finiteSupportEquiv_translate_delta, Quotient.out_eq]
      ext d
      simp [Finsupp.single_apply]
    rw [he]
    simp only [map_smul, LinearEquiv.symm_apply_apply]
    change a • S (representation U c.out⁻¹ (delta U)) =
      a • T (representation U c.out⁻¹ (delta U))
    rw [Representation.IntertwiningMap.isIntertwining (representation U) ρ S,
      Representation.IntertwiningMap.isIntertwining (representation U) ρ T, h]

theorem inverse_translate_well_defined (x : fixedSubmodule ρ (inducingSubgroup U))
    (g g' : G)
    (hgg' : Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g =
      Quotient.mk (QuotientGroup.rightRel (inducingSubgroup U)) g') :
    ρ g⁻¹ x.val = ρ g'⁻¹ x.val := by
  have h : g' * g⁻¹ ∈ inducingSubgroup U :=
    (QuotientGroup.rightRel_apply).mp (Quotient.eq.mp hgg')
  have hx := x.property (⟨g' * g⁻¹, h⟩ : inducingSubgroup U)
  have he : g⁻¹ = g'⁻¹ * (g' * g⁻¹) := by group
  conv_lhs => rw [he]
  rw [map_mul, Module.End.mul_apply, hx]

noncomputable def sumLinear (x : fixedSubmodule ρ (inducingSubgroup U)) :
    P U →ₗ[ℂ] X :=
  (Finsupp.linearCombination ℂ (fun c : Cosets U => ρ c.out⁻¹ x.val)).comp
    (finiteSupportEquiv U).toLinearMap

private theorem sumLinear_translate (x : fixedSubmodule ρ (inducingSubgroup U)) (g : G) :
    sumLinear U ρ x (representation U g⁻¹ (delta U)) = ρ g⁻¹ x.val := by
  change Finsupp.linearCombination ℂ _ (finiteSupportEquiv U _) = _
  rw [finiteSupportEquiv_translate_delta, Finsupp.linearCombination_single, one_smul]
  exact inverse_translate_well_defined U ρ x _ g (Quotient.out_eq _)

theorem sumLinear_intertwining (x : fixedSubmodule ρ (inducingSubgroup U))
    (h : G) (F : P U) :
    sumLinear U ρ x (representation U h F) = ρ h (sumLinear U ρ x F) := by
  classical
  obtain ⟨f, rfl⟩ := (finiteSupportEquiv U).symm.surjective F
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f k hf hk => simpa only [map_add] using congrArg₂ (· + ·) hf hk
  | single c a =>
    have he : Finsupp.single c a = a • finiteSupportEquiv U
        (representation U c.out⁻¹ (delta U)) := by
      rw [finiteSupportEquiv_translate_delta, Quotient.out_eq]
      ext d
      simp [Finsupp.single_apply]
    rw [he]
    simp only [map_smul, LinearEquiv.symm_apply_apply]
    congr 1
    have hm : representation U h (representation U c.out⁻¹ (delta U)) =
        representation U (c.out * h⁻¹)⁻¹ (delta U) := by
      rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
    rw [hm, sumLinear_translate, sumLinear_translate]
    rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

noncomputable def finiteSumMap (x : fixedSubmodule ρ (inducingSubgroup U)) :
    Representation.IntertwiningMap (representation U) ρ where
  toLinearMap :=
    { toFun := fun F => (finiteSupportEquiv U F).sum
        (fun c a => a • ρ c.out⁻¹ x.val)
      map_add' := by
        intro F K
        exact (sumLinear U ρ x).map_add F K
      map_smul' := by
        intro a F
        exact (sumLinear U ρ x).map_smul a F }
  isIntertwining' := by
    intro h
    ext F
    exact sumLinear_intertwining U ρ x h F

@[simp] theorem finiteSumMap_delta (x : fixedSubmodule ρ (inducingSubgroup U)) :
    finiteSumMap U ρ x (delta U) = x.val := by
  change sumLinear U ρ x (delta U) = x.val
  simpa using sumLinear_translate U ρ x (1 : G)

noncomputable def evaluationEquiv :
    Representation.IntertwiningMap (representation U) ρ ≃ₗ[ℂ]
      fixedSubmodule ρ (inducingSubgroup U) where
  toFun T := ⟨T (delta U), evaluation_fixed U ρ T⟩
  invFun := finiteSumMap U ρ
  left_inv := by
    intro T
    apply intertwiningMap_ext U ρ
    exact finiteSumMap_delta U ρ _
  right_inv := by
    intro x
    apply Subtype.ext
    exact finiteSumMap_delta U ρ x
  map_add' := by intros; apply Subtype.ext; rfl
  map_smul' := by intros; apply Subtype.ext; rfl

@[simp] theorem evaluationEquiv_apply
    (T : Representation.IntertwiningMap (representation U) ρ) :
    (evaluationEquiv U ρ T).val = T (delta U) := rfl

end Target

theorem lift_equivariant_surjection
    (hcompactOpen : ∀ N ∈ 𝓝 (1 : G),
      ∃ J : CompactOpenLevel G, (J.toOpenSubgroup : Set G) ⊆ N)
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ G X) (σ : Representation ℂ G Y)
    (hρ : SmoothRepresentation ρ) (hσ : SmoothRepresentation σ)
    (q : Representation.IntertwiningMap ρ σ) (hq : Function.Surjective q)
    (T : Representation.IntertwiningMap (representation U) σ) :
    ∃ T' : Representation.IntertwiningMap (representation U) ρ, q.comp T' = T := by
  obtain ⟨x, hx⟩ := fixedSpaceMap_surjective ρ σ hρ hσ U q hq
    (evaluationEquiv U σ T)
  refine ⟨finiteSumMap U ρ x, ?_⟩
  apply intertwiningMap_ext U σ
  change q (finiteSumMap U ρ x (delta U)) = T (delta U)
  rw [finiteSumMap_delta]
  exact congrArg Subtype.val hx

end CompactInduction

end DedekindZetaZeroFree.CompactInductionProjectivity

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompactQuotientInductionAdmissibility
section






namespace DedekindZetaZeroFree

open scoped Topology NNReal

section CompactQuotient

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup E] [Module ℂ E]
    (H : Subgroup G) (τ : Representation ℂ H E) (d : H →* (ℝ≥0)ˣ)

theorem section_doubleCoset_finite_of_compact_quotient
    (hH : IsClosed (H : Set G))
    (hquotient : IsCompact (Set.univ : Set (SectionCosetSpace H)))
    (J : OpenSubgroup G) :
    Finite (DoubleCoset.Quotient (H : Set G) (J : Set G)) := by
  classical
  let q : G → SectionCosetSpace H := Quotient.mk (QuotientGroup.rightRel H)
  let O : G → Set (SectionCosetSpace H) := fun g => q '' ((fun u => g * u) '' (J : Set G))
  have hopen : ∀ g, IsOpen (O g) := fun g =>
    isOpenMap_quotient_mk'_mul _ (isOpenMap_mul_left g _ J.isOpen)
  have hcover : (Set.univ : Set (SectionCosetSpace H)) ⊆ ⋃ g, O g := by
    intro x _
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    exact Set.mem_iUnion.mpr ⟨g, ⟨g, ⟨1, J.one_mem, mul_one g⟩, rfl⟩⟩
  obtain ⟨s, hs⟩ := hquotient.elim_finite_subcover O hopen hcover
  apply Finite.of_surjective (fun a : s => DoubleCoset.mk H (J : Subgroup G) a.val)
  intro x
  let g := x.out
  obtain ⟨a, ha, y, ⟨u, hu, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (q g)))
  have hrel : g * (a * u)⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hx)
  refine ⟨⟨a, ha⟩, ?_⟩
  rw [← DoubleCoset.out_eq' x, DoubleCoset.eq]
  exact ⟨g * (a * u)⁻¹, hrel, u, hu, by simp [g, mul_assoc]⟩

theorem section_finite_doubleCoset_representatives
    (hH : IsClosed (H : Set G))
    (hquotient : IsCompact (Set.univ : Set (SectionCosetSpace H)))
    (J : OpenSubgroup G) :
    ∃ (n : ℕ) (r : Fin n → G),
      Function.Bijective (fun i => DoubleCoset.mk H (J : Subgroup G) (r i)) := by
  classical
  letI := section_doubleCoset_finite_of_compact_quotient H hH hquotient J
  letI := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (J : Set G))
  let e := (Fintype.equivFin (DoubleCoset.Quotient (H : Set G) (J : Set G))).symm
  refine ⟨Fintype.card (DoubleCoset.Quotient (H : Set G) (J : Set G)),
    fun i => (e i).out, ?_⟩
  simpa only [DoubleCoset.out_eq'] using e.bijective

end CompactQuotient

section Evaluation

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℂ E]
    (H : Subgroup G) (τ : Representation ℂ H E) (d : H →* (ℝ≥0)ˣ)

def smoothIndFixedEvaluation {ι : Type*} (J : Subgroup G) (r : ι → G) :
    fixedSubmodule (V := SmoothInd H τ d) (smoothIndRepresentation H τ d) J →ₗ[ℂ] (ι → E) where
  toFun f i := f.val.val.val (r i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] theorem smoothIndFixedEvaluation_apply {ι : Type*}
    (J : Subgroup G) (r : ι → G)
    (f : fixedSubmodule (V := SmoothInd H τ d) (smoothIndRepresentation H τ d) J) (i : ι) :
    smoothIndFixedEvaluation H τ d J r f i = f.val.val.val (r i) := rfl

theorem smoothIndFixedEvaluation_injective {ι : Type*}
    (J : Subgroup G) (r : ι → G)
    (hr : Function.Surjective (fun i => DoubleCoset.mk H J (r i))) :
    Function.Injective (smoothIndFixedEvaluation H τ d J r) := by
  intro x y hxy
  have hfix (z : fixedSubmodule (V := SmoothInd H τ d)
      (smoothIndRepresentation H τ d) J) (a j : G) (hj : j ∈ J) :
      z.val.val.val (a * j) = z.val.val.val a := by
    have he := z.property ⟨j, hj⟩
    exact congrArg (fun (t : SmoothInd H τ d) => t.val.val a) he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨i, hi⟩ := hr (DoubleCoset.mk H J g)
  obtain ⟨a, ha, j, hj, hg⟩ := DoubleCoset.eq.mp hi
  let aH : H := ⟨a, ha⟩
  have hg' : g = (aH : G) * r i * j := hg
  rw [hg', mul_assoc, x.val.val.property aH, y.val.val.property aH]
  congr 1
  calc
    x.val.val.val (r i * j) = x.val.val.val (r i) := hfix x (r i) j hj
    _ = y.val.val.val (r i) := congrFun hxy i
    _ = y.val.val.val (r i * j) := (hfix y (r i) j hj).symm

end Evaluation

section Admissibility

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup E] [Module ℂ E]
    (H : Subgroup G) (τ : Representation ℂ H E) (d : H →* (ℝ≥0)ˣ)

theorem smoothInd_open_fixed_finite_of_compact_quotient
    [Module.Finite ℂ E]
    (hH : IsClosed (H : Set G))
    (hquotient : IsCompact (Set.univ : Set (SectionCosetSpace H)))
    (J : OpenSubgroup G) :
    Module.Finite ℂ
      (fixedSubmodule (V := SmoothInd H τ d) (smoothIndRepresentation H τ d) (J : Subgroup G)) := by
  obtain ⟨n, r, hr⟩ := section_finite_doubleCoset_representatives H hH hquotient J
  exact Module.Finite.of_injective (smoothIndFixedEvaluation H τ d (J : Subgroup G) r)
    (smoothIndFixedEvaluation_injective H τ d (J : Subgroup G) r hr.2)

theorem smoothInd_admissible_of_compact_quotient
    [Module.Finite ℂ E]
    (hH : IsClosed (H : Set G))
    (hquotient : IsCompact (Set.univ : Set (SectionCosetSpace H))) :
    Admissible (G := G) (V := SmoothInd H τ d) (smoothIndRepresentation H τ d) := by
  intro J
  exact smoothInd_open_fixed_finite_of_compact_quotient H τ d hH hquotient J.toOpenSubgroup

end Admissibility

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ContinuousTwistedRootCoinvariants
section






noncomputable section

open Topology

namespace DedekindZetaZeroFree

section Algebraic

variable {G N V W X E : Type*} [Group G] [Group N]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E]

def rootTwistedRepresentation (ρ : Representation ℂ G V) (n : N →* G)
    (ψ : N →* ℂˣ) : Representation ℂ N V where
  toFun t := (↑(ψ t)⁻¹ : ℂ) • ρ (n t)
  map_one' := by simp
  map_mul' t u := by ext v; simp [map_mul, mul_smul]

@[simp] theorem rootTwistedRepresentation_apply (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) (t : N) (v : V) :
    rootTwistedRepresentation ρ n ψ t v = (↑(ψ t)⁻¹ : ℂ) • ρ (n t) v := rfl

abbrev RootCoinvariants (ρ : Representation ℂ G V) (n : N →* G)
    (ψ : N →* ℂˣ) := Representation.Coinvariants (rootTwistedRepresentation ρ n ψ)

def rootRelationSpan (ρ : Representation ℂ G V) (n : N →* G) (ψ : N →* ℂˣ) :
    Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun tv : N × V =>
    ρ (n tv.1) tv.2 - (ψ tv.1 : ℂ) • tv.2)

theorem rootTwistedRepresentation_ker (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) :
    Representation.Coinvariants.ker (rootTwistedRepresentation ρ n ψ) =
      rootRelationSpan ρ n ψ := by
  rw [Representation.Coinvariants.ker, rootRelationSpan]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro x ⟨tv, rfl⟩
    show (↑(ψ tv.1)⁻¹ : ℂ) • ρ (n tv.1) tv.2 - tv.2 ∈
      Submodule.span ℂ (Set.range fun tv : N × V =>
        ρ (n tv.1) tv.2 - (ψ tv.1 : ℂ) • tv.2)
    have h1 : (↑(ψ tv.1)⁻¹ : ℂ) * (ψ tv.1 : ℂ) = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _)]
    rw [show (↑(ψ tv.1)⁻¹ : ℂ) • ρ (n tv.1) tv.2 - tv.2 =
        (↑(ψ tv.1)⁻¹ : ℂ) • (ρ (n tv.1) tv.2 - (ψ tv.1 : ℂ) • tv.2) from by
      rw [smul_sub, smul_smul, h1, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨tv, rfl⟩)
  · rintro x ⟨tv, rfl⟩
    show ρ (n tv.1) tv.2 - (ψ tv.1 : ℂ) • tv.2 ∈
      Submodule.span ℂ (Set.range fun gv : N × V =>
        (↑(ψ gv.1)⁻¹ : ℂ) • ρ (n gv.1) gv.2 - gv.2)
    have h1 : (ψ tv.1 : ℂ) * (↑(ψ tv.1)⁻¹ : ℂ) = 1 := by
      rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _)]
    rw [show ρ (n tv.1) tv.2 - (ψ tv.1 : ℂ) • tv.2 =
        (ψ tv.1 : ℂ) • ((↑(ψ tv.1)⁻¹ : ℂ) • ρ (n tv.1) tv.2 - tv.2) from by
      rw [smul_sub, smul_smul, h1, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨tv, rfl⟩)

def rootCoinvariantsMk (ρ : Representation ℂ G V) (n : N →* G) (ψ : N →* ℂˣ) :
    V →ₗ[ℂ] RootCoinvariants ρ n ψ :=
  Representation.Coinvariants.mk (rootTwistedRepresentation ρ n ψ)

theorem rootCoinvariantsMk_equivariant (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) (t : N) (v : V) :
    rootCoinvariantsMk ρ n ψ (ρ (n t) v) =
      (ψ t : ℂ) • rootCoinvariantsMk ρ n ψ v := by
  have h1 : (ψ t : ℂ) * (↑(ψ t)⁻¹ : ℂ) = 1 := by
    rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _)]
  have h : ρ (n t) v = (ψ t : ℂ) • rootTwistedRepresentation ρ n ψ t v := by
    rw [rootTwistedRepresentation_apply, smul_smul, h1, one_smul]
  rw [rootCoinvariantsMk, h, map_smul, Representation.Coinvariants.mk_self_apply]

theorem rootCoinvariantsMk_surjective (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) : Function.Surjective (rootCoinvariantsMk ρ n ψ) :=
  Representation.Coinvariants.mk_surjective _

theorem rootCoinvariantsMk_ker (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) :
    LinearMap.ker (rootCoinvariantsMk ρ n ψ) = rootRelationSpan ρ n ψ := by
  ext v
  rw [LinearMap.mem_ker, rootCoinvariantsMk, Representation.Coinvariants.mk_eq_zero,
    rootTwistedRepresentation_ker]

def RootEquivariantMaps (ρ : Representation ℂ G V) (n : N →* G) (ψ : N →* ℂˣ)
    (E : Type*) [AddCommGroup E] [Module ℂ E] : Submodule ℂ (V →ₗ[ℂ] E) where
  carrier := {L | ∀ t v, L (ρ (n t) v) = (ψ t : ℂ) • L v}
  zero_mem' := by simp
  add_mem' := by
    intro L M hL hM t v
    simp only [LinearMap.add_apply, hL t v, hM t v, smul_add]
  smul_mem' := by
    intro c L hL t v
    simp only [LinearMap.smul_apply, hL t v, smul_comm c (ψ t : ℂ)]

@[simp] theorem mem_RootEquivariantMaps (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) (L : V →ₗ[ℂ] E) :
    L ∈ RootEquivariantMaps ρ n ψ E ↔
      ∀ t v, L (ρ (n t) v) = (ψ t : ℂ) • L v := Iff.rfl

theorem rootRelationSpan_le_ker (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) (L : RootEquivariantMaps ρ n ψ E) :
    rootRelationSpan ρ n ψ ≤ LinearMap.ker L.val := by
  rw [rootRelationSpan]
  apply Submodule.span_le.mpr
  rintro x ⟨tv, rfl⟩
  show L.val (ρ (n tv.1) tv.2 - (ψ tv.1 : ℂ) • tv.2) = 0
  rw [map_sub, map_smul, L.property tv.1 tv.2, sub_self]

def rootCoinvariantsLift (ρ : Representation ℂ G V) (n : N →* G) (ψ : N →* ℂˣ)
    (L : RootEquivariantMaps ρ n ψ E) : RootCoinvariants ρ n ψ →ₗ[ℂ] E :=
  (Representation.Coinvariants.ker (rootTwistedRepresentation ρ n ψ)).liftQ L.val
    (by rw [rootTwistedRepresentation_ker]; exact rootRelationSpan_le_ker ρ n ψ L)

@[simp] theorem rootCoinvariantsLift_mk (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) (L : RootEquivariantMaps ρ n ψ E) (v : V) :
    rootCoinvariantsLift ρ n ψ L (rootCoinvariantsMk ρ n ψ v) = L.val v := rfl

def rootCoinvariantsUniversalEquiv (ρ : Representation ℂ G V) (n : N →* G)
    (ψ : N →* ℂˣ) (E : Type*) [AddCommGroup E] [Module ℂ E] :
    (RootCoinvariants ρ n ψ →ₗ[ℂ] E) ≃ₗ[ℂ] RootEquivariantMaps ρ n ψ E where
  toFun F := ⟨F.comp (rootCoinvariantsMk ρ n ψ), by
    intro t v
    simp only [LinearMap.comp_apply, rootCoinvariantsMk_equivariant, map_smul]⟩
  invFun := rootCoinvariantsLift ρ n ψ
  left_inv := by
    intro F
    apply Representation.Coinvariants.hom_ext
    rfl
  right_inv := by
    intro L
    apply Subtype.ext
    rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] theorem rootCoinvariantsUniversalEquiv_apply (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) (F : RootCoinvariants ρ n ψ →ₗ[ℂ] E) :
    (rootCoinvariantsUniversalEquiv ρ n ψ E F).val =
      F.comp (rootCoinvariantsMk ρ n ψ) := rfl

def rootTwistedIntertwiner (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (n : N →* G) (ψ : N →* ℂˣ) (f : ρ.IntertwiningMap σ) :
    (rootTwistedRepresentation ρ n ψ).IntertwiningMap (rootTwistedRepresentation σ n ψ) where
  toLinearMap := f.toLinearMap
  isIntertwining' t := by
    ext v
    simp [rootTwistedRepresentation, f.isIntertwining]

def rootCoinvariantsMap (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (n : N →* G) (ψ : N →* ℂˣ) (f : ρ.IntertwiningMap σ) :
    RootCoinvariants ρ n ψ →ₗ[ℂ] RootCoinvariants σ n ψ :=
  Representation.Coinvariants.map _ _ (rootTwistedIntertwiner ρ σ n ψ f)

@[simp] theorem rootCoinvariantsMap_comp_mk (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) (n : N →* G) (ψ : N →* ℂˣ)
    (f : ρ.IntertwiningMap σ) :
    (rootCoinvariantsMap ρ σ n ψ f).comp (rootCoinvariantsMk ρ n ψ) =
      (rootCoinvariantsMk σ n ψ).comp f.toLinearMap := rfl

@[simp] theorem rootCoinvariantsMap_id (ρ : Representation ℂ G V)
    (n : N →* G) (ψ : N →* ℂˣ) :
    rootCoinvariantsMap ρ ρ n ψ (Representation.IntertwiningMap.id ρ) = LinearMap.id := by
  have h : rootTwistedIntertwiner ρ ρ n ψ (Representation.IntertwiningMap.id ρ) =
      Representation.IntertwiningMap.id (rootTwistedRepresentation ρ n ψ) :=
    Representation.IntertwiningMap.ext rfl
  rw [rootCoinvariantsMap, h, Representation.Coinvariants.map_id]

@[simp] theorem rootCoinvariantsMap_comp (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) (τ : Representation ℂ G X)
    (n : N →* G) (ψ : N →* ℂˣ) (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) :
    (rootCoinvariantsMap σ τ n ψ g).comp (rootCoinvariantsMap ρ σ n ψ f) =
      rootCoinvariantsMap ρ τ n ψ (g.comp f) := by
  have h : (rootTwistedIntertwiner σ τ n ψ g).comp (rootTwistedIntertwiner ρ σ n ψ f) =
      rootTwistedIntertwiner ρ τ n ψ (g.comp f) :=
    Representation.IntertwiningMap.ext rfl
  simp only [rootCoinvariantsMap, h, Representation.Coinvariants.map_comp]

@[simp] theorem rootTwistedRepresentation_trivial (ρ : Representation ℂ G V) (n : N →* G) :
    rootTwistedRepresentation ρ n 1 = ρ.comp n := by
  ext t v
  simp [rootTwistedRepresentation]

theorem rootCoinvariants_trivial (ρ : Representation ℂ G V) (n : N →* G) :
    RootCoinvariants ρ n 1 = Representation.Coinvariants (ρ.comp n) := by
  rw [RootCoinvariants, rootTwistedRepresentation_trivial]

end Algebraic

section Topological

variable {G N V E : Type*} [Group G] [Group N]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℂ E]

instance rootCoinvariantsTopology (ρ : Representation ℂ G V) (n : N →* G)
    (ψ : N →* ℂˣ) : TopologicalSpace (RootCoinvariants ρ n ψ) :=
  inferInstanceAs (TopologicalSpace
    (V ⧸ Representation.Coinvariants.ker (rootTwistedRepresentation ρ n ψ)))

end Topological

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.VanishingAndCompactCoefficients
section








open scoped NumberField Classical
open NumberField IsDedekindDomain Topology Filter

namespace DedekindZetaZeroFree.KPRankOneJacquetZeroCompactCoefficients

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (w : HeightOneSpectrum (𝓞 F))

def upperRoot : Multiplicative (KPHilbert.Completion F (Sum.inr w)) →*
    KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w) :=
  (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr w)).comp
    (KPStandardLocalRootLifts.N_hom F ζ hζ (Sum.inr w))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)) V)

abbrev UpperJacquet := RootCoinvariants ρ (upperRoot F ζ hζ w) 1

def coefficient (ℓ : Module.Dual ℂ V) (v : V) :
    KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w) → ℂ :=
  fun g => ℓ (ρ g v)

private theorem mat_eq (t : KPHilbert.Completion F (Sum.inr w)) :
    KPStandardLocalRootLifts.weylSwap _ * KubotaRankTwo.n _ t =
    KPStandardLocalRootLifts.lowerN _ t * KPStandardLocalRootLifts.weylSwap _ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPStandardLocalRootLifts.weylSwap, KPStandardLocalRootLifts.lowerN,
      KubotaRankTwo.n, Matrix.mul_apply, Fin.sum_univ_two]
private theorem sig_right (t : KPHilbert.Completion F (Sum.inr w)) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr w)
      (KPStandardLocalRootLifts.lowerN _ t) (KPStandardLocalRootLifts.weylSwap _) = 1 := by
  let K := KPHilbert.Completion F (Sum.inr w)
  have hX : KubotaRankTwo.X K (KPStandardLocalRootLifts.lowerN K t * KPStandardLocalRootLifts.weylSwap K) = 1 := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.lowerN,
      KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply, Fin.sum_univ_two]
  have hW : KubotaRankTwo.X K (KPStandardLocalRootLifts.weylSwap K) = 1 := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap]
  have hdet : KubotaRankTwo.det K (KPStandardLocalRootLifts.lowerN K t) = 1 := by
    apply Units.ext
    simp [KPStandardLocalRootLifts.lowerN, Matrix.det_fin_two]
  unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
  rw [hX, hW, hdet]
  simp only [one_mul, div_one]
  rw [KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr w)).2.1,
    KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr w)).1]
  simp
set_option maxRecDepth 2048 in
private theorem sig_left (t : KPHilbert.Completion F (Sum.inr w)) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr w)
      (KPStandardLocalRootLifts.weylSwap _) (KubotaRankTwo.n _ t) = 1 := by
  have h := KubotaCocycleAlgebra.sigmaTwo_n_mul_mul_n
    (KPHilbert.Completion F (Sum.inr w)) (rootsOfUnity 3 F) (KPHilbert.B3 F ζ hζ (Sum.inr w))
    (KPStandardLocalRootLifts.weylSwap _) 1 0 t
  have hn : KubotaRankTwo.n (KPHilbert.Completion F (Sum.inr w)) 0 = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.n]
  rw [hn, one_mul, one_mul] at h
  exact h.trans (KPLocalCover.sigmaTwo_one_right F ζ hζ (Sum.inr w) _)
set_option maxRecDepth 2048 in
private theorem raw_eq (t : KPHilbert.Completion F (Sum.inr w)) :
    KPStandardLocalRootLifts.W F ζ hζ (Sum.inr w) * KPStandardLocalRootLifts.N F ζ hζ (Sum.inr w) t =
    KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inr w) t * KPStandardLocalRootLifts.W F ζ hζ (Sum.inr w) := by
  change KPLocalCover.CubicGL2Raw.mk
      (KPStandardLocalRootLifts.weylSwap _ * KubotaRankTwo.n _ t)
      (1 * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inr w) _ _) =
    KPLocalCover.CubicGL2Raw.mk
      (KPStandardLocalRootLifts.lowerN _ t * KPStandardLocalRootLifts.weylSwap _)
      (1 * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inr w) _ _)
  dsimp only [KPStandardLocalRootLifts.W, KPStandardLocalRootLifts.N,
    KPStandardLocalRootLifts.LowerN, KPLocalCover.sectionMap]
  rw [mat_eq, sig_left, sig_right]

theorem weyl_conjugates_upper (t : KPHilbert.Completion F (Sum.inr w)) :
    KPPGLLocalCover.W F ζ hζ (Sum.inr w) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr w) t *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr w))⁻¹ =
      KPPGLLocalCover.LowerN F ζ hζ (Sum.inr w) t := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  exact congrArg (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr w)) (raw_eq F ζ hζ w t) |>.trans (by rw [map_mul]; rfl)

variable (m : ℕ)

theorem coefficient_locally_constant
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothRepresentation ρ) (ℓ : Module.Dual ℂ V)
    (hℓ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothVector ρ.dual ℓ) (v : V) :
    letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
    IsLocallyConstant (coefficient F ζ hζ w ρ ℓ v) := by
  letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
  letI : IsTopologicalGroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)) :=
    (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  obtain ⟨J, hJ⟩ := hρ v
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (J : Set _),
    J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simpa using J.one_mem
  · intro x hx
    have heq : x = g * (g⁻¹ * x) := by simp
    rw [coefficient, heq, map_mul, Module.End.mul_apply, hJ _ hx]
    rfl

private theorem single_tail
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (π : (w.adicCompletion F)ˣ)
    (hπ : Valued.v (π : w.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (hJ : Subsingleton (UpperJacquet F ζ hζ w ρ))
    (ℓ : Module.Dual ℂ V) (hℓ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothVector ρ.dual ℓ) (v : V) :
    ∀ᶠ n : ℕ in atTop, coefficient F ζ hζ w ρ ℓ v (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) = 0 := by
  letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
  obtain ⟨J, hfix⟩ := hℓ
  have hlinear (x : V) : x ∈ rootRelationSpan ρ (upperRoot F ζ hζ w) 1 := by
    rw [← rootCoinvariantsMk_ker, LinearMap.mem_ker]
    exact @Subsingleton.elim _ hJ _ _
  induction hlinear v using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨t, u⟩, rfl⟩ := hx
    have ht : Tendsto (fun n : ℕ => (π : w.adicCompletion F) ^ n * t.toAdd) atTop (𝓝 0) := by
      simpa using (Valued.tendsto_zero_pow_of_le_exp_neg_one hπ.le).mul_const t.toAdd
    have hN0 : KPPGLLocalCover.N F ζ hζ (Sum.inr w) 0 = 1 := by
      simp [KPPGLLocalCover.N]
    have hN := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm).1.tendsto 0 |>.comp ht
    rw [hN0] at hN
    have hev := hN.eventually (J.isOpen.mem_nhds J.one_mem)
    filter_upwards [hev] with n hn
    have hdual := congrArg (fun f : Module.Dual ℂ V => f (ρ (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) u))
      (hfix _ (J.inv_mem hn))
    simp only [Representation.dual_apply, Module.Dual.transpose_apply, inv_inv] at hdual
    change ℓ (ρ (KPPGLLocalCover.N F ζ hζ (Sum.inr w) ((π : w.adicCompletion F) ^ n * t.toAdd))
      (ρ (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) u)) = _ at hdual
    have hcomm : KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n * upperRoot F ζ hζ w t =
      KPPGLLocalCover.N F ζ hζ (Sum.inr w) ((π : w.adicCompletion F) ^ n * t.toAdd) *
      KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n := by
      symm
      simpa [KPRankOneCartanGeometry.diagonalLift, upperRoot, KPStandardLocalRootLifts.N_hom,
        KPPGLLocalCover.N, mul_div_cancel_left₀ _ (pow_ne_zero n π.ne_zero)] using
        KPCorrectedBruhatLifts.quotient_upper_diagonal F ζ hζ (Sum.inr w)
          ((π : w.adicCompletion F) ^ n * t.toAdd) (π ^ n)
    simp only [MonoidHom.one_apply, Units.val_one, one_smul, coefficient]
    rw [map_sub, map_sub, ← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply]
    exact sub_eq_zero.mpr hdual
  | zero => simp [coefficient]
  | add x y hx hy ihx ihy =>
    filter_upwards [ihx, ihy] with n hn hn'
    change ℓ (ρ (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) (x + y)) = 0
    change ℓ (ρ (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) x) = 0 at hn
    change ℓ (ρ (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) y) = 0 at hn'
    rw [map_add, map_add, hn, hn', add_zero]
  | smul c x hx ih =>
    filter_upwards [ih] with n hn
    change ℓ (ρ (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) (c • x)) = 0
    change ℓ (ρ (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) x) = 0 at hn
    rw [map_smul, map_smul, hn, smul_zero]
private theorem orbit_lc {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ G X) (x : X)
    (hx : SmoothVector σ x) : IsLocallyConstant (fun g => σ g x) := by
  obtain ⟨J, hJ⟩ := hx
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun y => g⁻¹ * y) ⁻¹' (J : Set _),
    J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simpa using J.one_mem
  · intro y hy
    have heq : y = g * (g⁻¹ * y) := by simp
    rw [heq, map_mul, Module.End.mul_apply, hJ _ hy]
private theorem smooth_translate {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ G X) (x : X)
    (hx : SmoothVector σ x) (g : G) : SmoothVector σ (σ g x) := by
  obtain ⟨J, hJ⟩ := hx
  refine ⟨J.comap (MulAut.conj g⁻¹).toMonoidHom ?_, ?_⟩
  · exact (continuous_const.mul continuous_id).mul continuous_const
  · intro j hj
    have heq : j * g = g * (g⁻¹ * j * g) := by group
    rw [← Module.End.mul_apply, ← map_mul, heq, map_mul, Module.End.mul_apply]
    have hj' : g⁻¹ * j * g ∈ J := by simpa [MulAut.conj_apply] using hj
    exact congrArg (σ g) (hJ _ hj')

theorem coefficient_covered_cartan_tail_zero
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (π : (w.adicCompletion F)ˣ)
    (hπ : Valued.v (π : w.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (hρ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothRepresentation ρ)
    (hJ : Subsingleton (UpperJacquet F ζ hζ w ρ))
    (ℓ : Module.Dual ℂ V) (hℓ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothVector ρ.dual ℓ) (v : V) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      ∀ k₁ k₂ : KPRankOneCartanGeometry.coveredK0 F ζ hζ w,
        coefficient F ζ hζ w ρ ℓ v
          (k₁.val * KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n * k₂.val) = 0 := by
  letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
  letI : IsTopologicalGroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)) :=
    (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  letI : CompactSpace (KPRankOneCartanGeometry.coveredK0 F ζ hζ w) :=
    isCompact_iff_compactSpace.mp (KPRankOneCartanGeometry.coveredK0_compact_open F ζ hζ w m hm).1
  let r := fun k : KPRankOneCartanGeometry.coveredK0 F ζ hζ w => ρ k.val v
  let l := fun k : KPRankOneCartanGeometry.coveredK0 F ζ hζ w => ρ.dual k.val⁻¹ ℓ
  have hr : (Set.range r).Finite := ((orbit_lc ρ v (hρ v)).comp_continuous continuous_subtype_val).range_finite
  have hl : (Set.range l).Finite := ((orbit_lc ρ.dual ℓ hℓ).comp_continuous continuous_subtype_val.inv).range_finite
  have hev : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Set.range l, ∀ b ∈ Set.range r,
      coefficient F ζ hζ w ρ a b (KPRankOneCartanGeometry.diagonalLift F ζ hζ w π n) = 0 := by
    rw [Filter.eventually_all_finite hl]
    intro a ha
    rw [Filter.eventually_all_finite hr]
    intro b hb
    obtain ⟨k, rfl⟩ := ha
    exact single_tail F ζ hζ w ρ m hm π hπ hJ _ (smooth_translate ρ.dual ℓ hℓ k.val⁻¹) b
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, ?_⟩
  intro n hn k₁ k₂
  have h := hM n hn (l k₁) (Set.mem_range_self k₁) (r k₂) (Set.mem_range_self k₂)
  simpa [l, r, coefficient, Representation.dual_apply, Module.Dual.transpose_apply,
    map_mul, Module.End.mul_apply] using h

theorem coefficient_support_in_cartan_truncation
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (π : (w.adicCompletion F)ˣ)
    (hπ : Valued.v (π : w.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (hρ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothRepresentation ρ)
    (hJ : Subsingleton (UpperJacquet F ζ hζ w ρ))
    (ℓ : Module.Dual ℂ V) (hℓ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothVector ρ.dual ℓ) (v : V) :
    ∃ M : ℕ, Function.support (coefficient F ζ hζ w ρ ℓ v) ⊆
      KPRankOneCartanGeometry.cartanTruncation F ζ hζ w π M := by
  obtain ⟨M, hM⟩ := coefficient_covered_cartan_tail_zero F ζ hζ w ρ m hm π hπ hρ hJ ℓ hℓ v
  refine ⟨M, ?_⟩
  intro g hg
  obtain ⟨n, k₁, k₂, rfl⟩ := KPRankOneCartanGeometry.cartan_decomposition F ζ hζ w π hπ g
  have hn : n ≤ M := by
    by_contra hn
    exact hg (hM n (by omega) k₁ k₂)
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, ⟨k₁, k₂, rfl⟩⟩⟩

theorem coefficient_compact_support
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothRepresentation ρ)
    (hJ : Subsingleton (UpperJacquet F ζ hζ w ρ))
    (ℓ : Module.Dual ℂ V) (hℓ : letI := KPPGLLocalCover.finiteTopology F ζ hζ w m;
      SmoothVector ρ.dual ℓ) (v : V) :
    letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
    IsCompact (Function.support (coefficient F ζ hζ w ρ ℓ v)) ∧
      HasCompactSupport (coefficient F ζ hζ w ρ ℓ v) := by
  letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
  obtain ⟨p, hp⟩ := w.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))
  have hp0 : p ≠ 0 := by
    intro h
    have he := hp
    rw [h, map_zero] at he
    exact WithZero.exp_ne_zero he.symm
  let π : (w.adicCompletion F)ˣ := Units.mk0 p hp0
  obtain ⟨M, hM⟩ := coefficient_support_in_cartan_truncation F ζ hζ w ρ m hm π hp hρ hJ ℓ hℓ v
  have hc := coefficient_locally_constant F ζ hζ w ρ m hm hρ ℓ hℓ v
  have hs : IsClosed (Function.support (coefficient F ζ hζ w ρ ℓ v)) := by
    change IsClosed ({x | coefficient F ζ hζ w ρ ℓ v x = 0}ᶜ)
    exact (hc.isOpen_fiber 0).isClosed_compl
  have hcompact := (KPRankOneCartanGeometry.cartanTruncation_compact F ζ hζ w m hm π M).of_isClosed_subset hs hM
  refine ⟨hcompact, ?_⟩
  simpa [HasCompactSupport, tsupport, hs.closure_eq] using hcompact

end
end DedekindZetaZeroFree.KPRankOneJacquetZeroCompactCoefficients

end
