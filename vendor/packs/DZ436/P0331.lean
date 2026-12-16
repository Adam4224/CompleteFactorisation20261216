-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0323
public import DZ436.P0316
public import DZ436.P0287
public import DZ436.P0254
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralIdealClasses
public import DZ436.P0319
public import DZ436.P0321
public import DZ436.P0313
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0232
public import DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries
public import DZ436.P0327
public import DZ436.P0302

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ProductPolarizationCharacter
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev D := KPGlobalCubicIdelePairing.D F
abbrev E := KPGlobalCenterRationalCharacter.E F ζ hζ
abbrev LocalD := KPGlobalCubicIdelePairing.LocalD F

attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

def localCoverTopology (v : KPHilbert.Place F) :
    TopologicalSpace (KPPGLLocalCover.CubicPGL2 F ζ hζ v) := inferInstance

attribute [local instance] localCoverTopology

def diagonalHom (v : KPHilbert.Place F) :
    (KPHilbert.Completion F v)ˣ →* KPLocalCover.LocalGL2 F v where
  toFun y := KubotaRankTwo.d (KPHilbert.Completion F v) y 1
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

def localOrdinaryTorus (v : KPHilbert.Place F) :
    Subgroup (KPPGLLocalCover.LocalPGL2 F v) :=
  ((KPPGLLocalCover.baseQuotient F v).comp (diagonalHom F v)).range

def localTorus (v : KPHilbert.Place F) :
    Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ v) :=
  (localOrdinaryTorus F v).comap (KPPGLLocalCover.projection F ζ hζ v)

abbrev LocalE (v : KPHilbert.Place F) := localTorus F ζ hζ v

def localRatioValue (v : KPHilbert.Place F) (g : LocalE F ζ hζ v) :
    (KPHilbert.Completion F v)ˣ := Classical.choose g.property

private theorem baseQuotient_diagonalHom_injective (v : KPHilbert.Place F) :
    Function.Injective fun y : (KPHilbert.Completion F v)ˣ =>
      KPPGLLocalCover.baseQuotient F v (diagonalHom F v y) := by
  intro y y' h
  simp only [KPPGLLocalCover.baseQuotient] at h
  rw [QuotientGroup.mk'_eq_mk'] at h
  obtain ⟨z, hzN, hz⟩ := h
  obtain ⟨w, hw⟩ := hzN
  have key : diagonalHom F v y * KPScalarSplitCentral.scalarMatrix F v w = diagonalHom F v y' := by
    rw [hw]; exact hz
  have h11 := congrArg (fun g : KPLocalCover.LocalGL2 F v =>
    (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 1 1) key
  have h00 := congrArg (fun g : KPLocalCover.LocalGL2 F v =>
    (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0) key
  rw [Matrix.GeneralLinearGroup.coe_mul,
      show diagonalHom F v y = KubotaRankTwo.d (KPHilbert.Completion F v) y 1 from rfl,
      show diagonalHom F v y' = KubotaRankTwo.d (KPHilbert.Completion F v) y' 1 from rfl,
      KubotaRankTwo.coe_d, Matrix.GeneralLinearGroup.coe_scalar] at h11 h00
  simp [Matrix.scalar, Matrix.mul_apply, Fin.sum_univ_two] at h11 h00
  have hw1 : w = 1 := by
    apply Units.ext
    simpa using h11
  subst hw1
  exact Units.ext (by simpa using h00)

private theorem localRatioValue_spec (v : KPHilbert.Place F) (g : LocalE F ζ hζ v) :
    KPPGLLocalCover.baseQuotient F v (diagonalHom F v (localRatioValue F ζ hζ v g)) =
      KPPGLLocalCover.projection F ζ hζ v g :=
  Classical.choose_spec g.property

theorem localRatioValue_eq (v : KPHilbert.Place F) {g : LocalE F ζ hζ v}
    {y : (KPHilbert.Completion F v)ˣ}
    (hy : KPPGLLocalCover.baseQuotient F v (diagonalHom F v y) =
      KPPGLLocalCover.projection F ζ hζ v g) :
    y = localRatioValue F ζ hζ v g :=
  (baseQuotient_diagonalHom_injective F v
    ((localRatioValue_spec F ζ hζ v g).trans hy.symm).symm)

theorem localRatioValue_one (v : KPHilbert.Place F) :
    localRatioValue F ζ hζ v 1 = 1 := by
  symm
  apply localRatioValue_eq F ζ hζ v
  simp

theorem localRatioValue_mul (v : KPHilbert.Place F) (g h : LocalE F ζ hζ v) :
    localRatioValue F ζ hζ v (g * h) =
      localRatioValue F ζ hζ v g * localRatioValue F ζ hζ v h := by
  symm
  apply localRatioValue_eq F ζ hζ v (g := g * h)
  have hgh : KPPGLLocalCover.projection F ζ hζ v (↑(g * h) : KPPGLLocalCover.CubicPGL2 F ζ hζ v) =
      KPPGLLocalCover.projection F ζ hζ v ↑g * KPPGLLocalCover.projection F ζ hζ v ↑h := by
    rw [show (↑(g * h) : KPPGLLocalCover.CubicPGL2 F ζ hζ v) = ↑g * ↑h from rfl, map_mul]
  rw [hgh, ← localRatioValue_spec F ζ hζ v g, ← localRatioValue_spec F ζ hζ v h]
  rw [map_mul, map_mul]

def localRatio (v : KPHilbert.Place F) :
    LocalE F ζ hζ v →* (KPHilbert.Completion F v)ˣ where
  toFun := localRatioValue F ζ hζ v
  map_one' := localRatioValue_one F ζ hζ v
  map_mul' := localRatioValue_mul F ζ hζ v

def localProjection (v : KPHilbert.Place F) : LocalE F ζ hζ v →* LocalD F v :=
  (KPGlobalCubicIdelePairing.localClass F v).comp (localRatio F ζ hζ v)

def localCenter (v : KPHilbert.Place F) : Subgroup (LocalE F ζ hζ v) :=
  (localProjection F ζ hζ v).ker

theorem exists_local_omega (v : KPHilbert.Place F) :
    ∃ ω : localCenter F ζ hζ v →ₜ* ℂˣ,
      ∀ (z : localCenter F ζ hζ v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v),
        KPPGLLocalCover.coverQuotient F ζ hζ v g = z.val.val →
        ω z = KPGlobalCenterRationalCharacter.localValue F ζ hζ v g := by
  exact (ProductPolarization.local_center_character F ζ hζ v).2

def localOmega (v : KPHilbert.Place F) : localCenter F ζ hζ v →ₜ* ℂˣ :=
  Classical.choose (exists_local_omega F ζ hζ v)

theorem localOmega_raw_formula (v : KPHilbert.Place F)
    (z : localCenter F ζ hζ v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (hg : KPPGLLocalCover.coverQuotient F ζ hζ v g = z.val.val) :
    localOmega F ζ hζ v z = KPGlobalCenterRationalCharacter.localValue F ζ hζ v g :=
  Classical.choose_spec (exists_local_omega F ζ hζ v) z g hg

def IsMaximalIsotropic {G : Type*} [CommGroup G]
    (b : G → G → rootsOfUnity 3 F) (L : Subgroup G) : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, b x y = 1) ∧
    ∀ N : Subgroup G, L ≤ N → (∀ x ∈ N, ∀ y ∈ N, b x y = 1) → N = L

def localPreimage (v : KPHilbert.Place F) (L : Subgroup (LocalD F v)) :
    Subgroup (LocalE F ζ hζ v) := L.comap (localProjection F ζ hζ v)

structure LocalPolarization (v : KPHilbert.Place F) where
  L : Subgroup (LocalD F v)
  maximal : IsMaximalIsotropic F (KPGlobalCubicIdelePairing.localPairing F ζ hζ v) L
  lambda : localPreimage F ζ hζ v L →ₜ* ℂˣ
  extends_center : ∀ (b : localPreimage F ζ hζ v L) (z : localCenter F ζ hζ v),
    b.val = z.val → lambda b = localOmega F ζ hζ v z
  modulus : ∀ b : localPreimage F ζ hζ v L,
    ‖(lambda b : ℂ)‖ = Real.rpow
      (KPGlobalCenterRationalCharacter.localAbs F v (localRatio F ζ hζ v b.val)) (1 / 6 : ℝ)

def IsUnramified (q : HeightOneSpectrum (𝓞 F))
    (P : LocalPolarization F ζ hζ (Sum.inr q)) : Prop :=
  ¬ KPAdelicCoverRestrictedProduct.Bad F q ∧
  P.L = KPGlobalCubicIdelePairing.U F (Sum.inr q) ∧
  ∀ b : localPreimage F ζ hζ (Sum.inr q) P.L,
    b.val.val ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q) →
    P.lambda b = 1

structure CompatibleLocalData where
  localData : ∀ v : KPHilbert.Place F, LocalPolarization F ζ hζ v
  complex_full : ∀ w : InfinitePlace F, (localData (Sum.inl w)).L = ⊤
  unramified_almost_everywhere : ∀ᶠ q in Filter.cofinite,
    IsUnramified F ζ hζ q (localData (Sum.inr q))

 def toRawLocal (v : KPHilbert.Place F) (P : LocalPolarization F ζ hζ v) :
    ProductPolarization.LocalPolarization F ζ hζ v where
  L := P.L
  maximal := P.maximal
  lambda := P.lambda
  extends_center := P.extends_center
  modulus := P.modulus

def fromRawLocal (v : KPHilbert.Place F)
    (P : ProductPolarization.LocalPolarization F ζ hζ v) :
    LocalPolarization F ζ hζ v where
  L := P.L
  maximal := P.maximal
  lambda := P.lambda
  extends_center := P.extends_center
  modulus := P.modulus

def toRawData (P : CompatibleLocalData F ζ hζ) :
    ProductPolarization.CompatibleLocalData F ζ hζ where
  localData v := toRawLocal F ζ hζ v (P.localData v)
  complex_full := P.complex_full
  unramified_almost_everywhere := P.unramified_almost_everywhere

def restrictedM (P : CompatibleLocalData F ζ hζ) :
    Subgroup (KPGlobalCubicIdelePairing.RestrictedClasses F) where
  carrier := {x | ∀ v, x v ∈ (P.localData v).L}
  one_mem' := by intro v; exact (P.localData v).L.one_mem
  mul_mem' := by intro x y hx hy v; exact (P.localData v).L.mul_mem (hx v) (hy v)
  inv_mem' := by intro x hx v; exact (P.localData v).L.inv_mem (hx v)

def M (P : CompatibleLocalData F ζ hζ) : Subgroup (D F) :=
  (restrictedM F ζ hζ P).comap (KPGlobalCubicIdelePairing.classComparison F)

def pD : E F ζ hζ →* D F :=
  (QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCenterRationalCharacter.Ideles F))).comp
    (KPGlobalTorusFunctionData.p F ζ hζ)

def B (P : CompatibleLocalData F ζ hζ) : Subgroup (E F ζ hζ) :=
  (M F ζ hζ P).comap (pD F ζ hζ)

def J (P : CompatibleLocalData F ζ hζ) : Subgroup (D F) :=
  KPGlobalPrincipalCubicLagrangian.A F ⊓ M F ζ hζ P

private theorem single_cont (v : KPHilbert.Place F) : Continuous (RestrictedProduct.mulSingle (KPGlobalCubicIdelePairing.U F) v) := by
  let S : Set (KPHilbert.Place F) := {v}ᶜ
  let t : LocalD F v → RestrictedProduct (LocalD F) (fun w => (KPGlobalCubicIdelePairing.U F w : Set (LocalD F w))) (Filter.principal S) :=
    fun l => ⟨Pi.mulSingle v l, by intro w hw; simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff] at hw; simp [Pi.mulSingle_eq_of_ne hw, Subgroup.one_mem]⟩
  have ht : Continuous t := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro w
    change Continuous (fun l : LocalD F v => Pi.mulSingle v l w)
    by_cases hw : w = v
    · subst w
      simp only [Pi.mulSingle_eq_same]
      exact continuous_id
    · simpa only [Pi.mulSingle_eq_of_ne hw] using (continuous_const : Continuous (fun _ : LocalD F v => (1 : LocalD F w)))
  have hS : Filter.cofinite ≤ Filter.principal S := by simp [S]
  exact (RestrictedProduct.continuous_inclusion hS).comp ht
private theorem local_finite (v : KPHilbert.Place F) : Finite (LocalD F v) := by
  cases v with
  | inl w => letI := KPGlobalCubicIdelePairing.local_complex_trivial F w; infer_instance
  | inr q =>
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : IsNonarchimedeanLocalField (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
    exact ClassFieldTheory.powerClassGroup_finite _ 3 (by norm_num)
private theorem local_discrete (v : KPHilbert.Place F) : DiscreteTopology (LocalD F v) := by
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI : T2Space (KPGlobalCubicIdelePairing.RestrictedClasses F) := e.toHomeomorph.symm.isEmbedding.t2Space
  letI : T2Space (LocalD F v) := T2Space.of_injective_continuous
    (RestrictedProduct.mulSingle_injective (KPGlobalCubicIdelePairing.U F) v) (single_cont F v)
  letI := local_finite F v
  infer_instance
private theorem eventually_eq (P : CompatibleLocalData F ζ hζ) :
    ∀ᶠ v in Filter.cofinite, (P.localData v).L = KPGlobalCubicIdelePairing.U F v := by
  have hf := Filter.eventually_cofinite.mp P.unramified_almost_everywhere
  filter_upwards [(hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).compl_mem_cofinite] with v hv
  cases v with
  | inl w => exact P.complex_full w
  | inr q =>
    have hu : IsUnramified F ζ hζ q (P.localData (Sum.inr q)) := by
      by_contra h
      exact hv ⟨q, h, rfl⟩
    exact hu.2.1
private theorem restrictedM_compact_open (P : CompatibleLocalData F ζ hζ) :
    IsCompact (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) ∧
    IsOpen (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
  letI : ∀ v, Finite (LocalD F v) := local_finite F
  letI : ∀ v, DiscreteTopology (LocalD F v) := local_discrete F
  let L := fun v => ((P.localData v).L : Set (LocalD F v))
  let U := fun v => (KPGlobalCubicIdelePairing.U F v : Set (LocalD F v))
  have hLU : ∀ᶠ v in Filter.cofinite, L v ⊆ U v := by
    filter_upwards [eventually_eq F ζ hζ P] with v hv
    change ((P.localData v).L : Set (LocalD F v)) ⊆ (KPGlobalCubicIdelePairing.U F v : Set (LocalD F v))
    rw [hv]
  have hUL : ∀ᶠ v in Filter.cofinite, U v ⊆ L v := by
    filter_upwards [eventually_eq F ζ hζ P] with v hv
    change (KPGlobalCubicIdelePairing.U F v : Set (LocalD F v)) ⊆ ((P.localData v).L : Set (LocalD F v))
    rw [hv]
  let f : RestrictedProduct (LocalD F) L Filter.cofinite → KPGlobalCubicIdelePairing.RestrictedClasses F :=
    RestrictedProduct.mapAlong (LocalD F) (LocalD F) id Filter.tendsto_id (fun _ => id) hLU
  let g : KPGlobalCubicIdelePairing.RestrictedClasses F → RestrictedProduct (LocalD F) L Filter.cofinite :=
    RestrictedProduct.mapAlong (LocalD F) (LocalD F) id Filter.tendsto_id (fun _ => id) hUL
  have hf : Continuous f := RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ (fun _ => continuous_id)
  have hg : Continuous g := RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ (fun _ => continuous_id)
  let t : (∀ v, (P.localData v).L) → RestrictedProduct (LocalD F) L Filter.cofinite :=
    RestrictedProduct.structureMap _ L Filter.cofinite
  have ht : Continuous t :=
    (RestrictedProduct.isOpenEmbedding_structureMap (fun v => isOpen_discrete (L v))).continuous
  have hrange : Set.range (f ∘ t) = (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact fun v => (y v).property
    · intro hx
      exact ⟨fun v => ⟨x v, hx v⟩, by ext v; rfl⟩
  have hcomp : IsCompact (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
    rw [← hrange]
    exact isCompact_range (hf.comp ht)
  refine ⟨hcomp, ?_⟩
  exact (RestrictedProduct.isOpen_forall_mem (fun v => isOpen_discrete (L v))).preimage hg

theorem M_compact_open (P : CompatibleLocalData F ζ hζ) :
    IsCompact (M F ζ hζ P : Set (D F)) ∧ IsOpen (M F ζ hζ P : Set (D F)) := by
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  have hset : (M F ζ hζ P : Set (D F)) =
      e ⁻¹' (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
    ext x
    change KPGlobalCubicIdelePairing.classComparison F x ∈ restrictedM F ζ hζ P ↔
      e x ∈ restrictedM F ζ hζ P
    rw [he]
  rw [hset]
  exact ⟨e.toHomeomorph.isCompact_preimage.mpr (restrictedM_compact_open F ζ hζ P).1,
    (restrictedM_compact_open F ζ hζ P).2.preimage e.continuous⟩

 def localPairingHom (v : KPHilbert.Place F) :
    LocalD F v →* (LocalD F v →* rootsOfUnity 3 F) where
  toFun x :=
    { toFun := KPGlobalCubicIdelePairing.localPairing F ζ hζ v x
      map_one' := by
        induction x using QuotientGroup.induction_on with
        | H x =>
          change KPGlobalCubicIdelePairing.localPairing F ζ hζ v
            (KPGlobalCubicIdelePairing.localClass F v x) 1 = 1
          rw [← map_one (KPGlobalCubicIdelePairing.localClass F v),
            KPGlobalCubicIdelePairing.localPairing_representatives]
          simpa only [one_pow] using ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 x 1).2
      map_mul' y z := by
        induction x using QuotientGroup.induction_on with
        | H x =>
          induction y using QuotientGroup.induction_on with
          | H y =>
            induction z using QuotientGroup.induction_on with
            | H z => exact (KPHilbert.B3_laws F ζ hζ v).2.1 x y z }
  map_one' := by
    apply MonoidHom.ext
    intro y
    induction y using QuotientGroup.induction_on with
    | H y =>
      change KPGlobalCubicIdelePairing.localPairing F ζ hζ v 1
        (KPGlobalCubicIdelePairing.localClass F v y) = 1
      rw [← map_one (KPGlobalCubicIdelePairing.localClass F v),
        KPGlobalCubicIdelePairing.localPairing_representatives]
      simpa only [one_pow] using ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 1 y).1
  map_mul' x y := by
    apply MonoidHom.ext
    intro z
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction y using QuotientGroup.induction_on with
      | H y =>
        induction z using QuotientGroup.induction_on with
        | H z => exact (KPHilbert.B3_laws F ζ hζ v).1 x y z

private theorem maximal_mem_of_annihilates {G : Type*} [CommGroup G]
    (b : G →* (G →* rootsOfUnity 3 F)) (halt : ∀ x, b x x = 1)
    (L : Subgroup G) (hL : IsMaximalIsotropic F (fun x y => b x y) L)
    (x : G) (hx : ∀ l ∈ L, b x l = 1) : x ∈ L := by
  have hswap (u v : G) : b v u = (b u v)⁻¹ := by
    have h := halt (v * u)
    simp only [map_mul, MonoidHom.mul_apply, halt, one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hxl (l : G) (hl : l ∈ L) (n : ℤ) : b (x ^ n) l = 1 := by
    simp only [map_zpow, MonoidHom.zpow_apply, hx l hl, one_zpow]
  have hlx (l : G) (hl : l ∈ L) (n : ℤ) : b l (x ^ n) = 1 := by
    rw [hswap, hxl l hl n, inv_one]
  have hxx (n p : ℤ) : b (x ^ n) (x ^ p) = 1 := by
    simp only [map_zpow, MonoidHom.zpow_apply, halt, one_zpow]
  have hiso : ∀ u ∈ L ⊔ Subgroup.zpowers x, ∀ v ∈ L ⊔ Subgroup.zpowers x,
      b u v = 1 := by
    intro u hu v hv
    obtain ⟨l, hl, u', hu', rfl⟩ := Subgroup.mem_sup.mp hu
    obtain ⟨m, hm, v', hv', rfl⟩ := Subgroup.mem_sup.mp hv
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu'
    obtain ⟨p, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv'
    simp only [map_mul, MonoidHom.mul_apply, hL.1 l hl m hm,
      hlx l hl p, hxl m hm n, hxx n p, mul_one, one_mul]
  have heq := hL.2 _ le_sup_left hiso
  rw [← heq]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)

theorem M_maximal_isotropic (P : CompatibleLocalData F ζ hζ) :
    IsMaximalIsotropic F (KPGlobalCubicIdelePairing.beta3 F ζ hζ) (M F ζ hζ P) := by
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    change (∏ᶠ v, KPGlobalCubicIdelePairing.localPairing F ζ hζ v
      (KPGlobalCubicIdelePairing.classComparison F x v)
      (KPGlobalCubicIdelePairing.classComparison F y v)) = 1
    have h : ∀ v, KPGlobalCubicIdelePairing.localPairing F ζ hζ v
        (KPGlobalCubicIdelePairing.classComparison F x v)
        (KPGlobalCubicIdelePairing.classComparison F y v) = 1 := by
      intro v
      exact (P.localData v).maximal.1 _ (hx v) _ (hy v)
    simp only [h, finprod_one]
  · intro N hMN hN
    apply le_antisymm _ hMN
    intro x hx
    change ∀ v, KPGlobalCubicIdelePairing.classComparison F x v ∈ (P.localData v).L
    intro v
    apply maximal_mem_of_annihilates F (localPairingHom F ζ hζ v) ?_
      (P.localData v).L (P.localData v).maximal
    · intro l hl
      let t : KPGlobalCubicIdelePairing.RestrictedClasses F :=
        RestrictedProduct.mulSingle (KPGlobalCubicIdelePairing.U F) v l
      obtain ⟨y, hy⟩ := e.surjective t
      have hy' : KPGlobalCubicIdelePairing.classComparison F y = t := (he y).symm.trans hy
      have hym : y ∈ M F ζ hζ P := by
        change ∀ w, KPGlobalCubicIdelePairing.classComparison F y w ∈ (P.localData w).L
        intro w
        rw [hy']
        by_cases hw : w = v
        · subst w
          simpa only [t, RestrictedProduct.mulSingle_eq_same] using hl
        · simpa only [t, RestrictedProduct.mulSingle_eq_of_ne _ _ hw] using (P.localData w).L.one_mem
      have hxy := hN x hx y (hMN hym)
      change (∏ᶠ w, KPGlobalCubicIdelePairing.localPairing F ζ hζ w
        (KPGlobalCubicIdelePairing.classComparison F x w)
        (KPGlobalCubicIdelePairing.classComparison F y w)) = 1 at hxy
      rw [hy', finprod_eq_single _ v] at hxy
      · change KPGlobalCubicIdelePairing.localPairing F ζ hζ v
          (KPGlobalCubicIdelePairing.classComparison F x v) l = 1
        simpa only [t, RestrictedProduct.mulSingle_eq_same] using hxy
      · intro w hw
        rw [show t w = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
        exact (localPairingHom F ζ hζ w _).map_one
    · intro z
      induction z using QuotientGroup.induction_on with
      | H z => exact ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 z).1

theorem B_maximal_abelian (P : CompatibleLocalData F ζ hζ) :
    KPLocalPolarization.IsMaximalAbelian (B F ζ hζ P) := by
  exact (ProductPolarization.product_polarization F ζ hζ (toRawData F ζ hζ P)).1

theorem B_closed (P : CompatibleLocalData F ζ hζ) :
    IsClosed (B F ζ hζ P : Set (E F ζ hζ)) := by
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hB := B_maximal_abelian F ζ hζ P
  letI : CommGroup (B F ζ hζ P) :=
    { (inferInstance : Group (B F ζ hζ P)) with
      mul_comm := fun x y => Subtype.ext (hB.1 x x.property y y.property).eq }
  letI := (B F ζ hζ P).commGroupTopologicalClosure
    (fun x y => mul_comm x y)
  have hc : (B F ζ hζ P).topologicalClosure = B F ζ hζ P := by
    apply hB.2 _ (B F ζ hζ P).le_topologicalClosure
    intro x hx y hy
    exact show Commute x y from
      (congrArg Subtype.val (mul_comm
        (⟨x, hx⟩ : (B F ζ hζ P).topologicalClosure) ⟨y, hy⟩))
  rw [← hc]
  exact (B F ζ hζ P).isClosed_topologicalClosure

theorem center_le_B (P : CompatibleLocalData F ζ hζ) :
    KPGlobalCenterRationalCharacter.Z F ζ hζ ≤ B F ζ hζ P := by
  have hB := B_maximal_abelian F ζ hζ P
  let C := B F ζ hζ P ⊔ KPGlobalCenterRationalCharacter.Z F ζ hζ
  have hcomm : ∀ x ∈ C, ∀ y ∈ C, Commute x y := by
    intro x hx y hy
    obtain ⟨bx, hbx, zx, hzx, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    obtain ⟨cy, hcy, zy, hzy, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
    have h1 : Commute bx zy := Subgroup.mem_center_iff.mp hzy bx
    have h2 : Commute zx cy := (Subgroup.mem_center_iff.mp hzx cy).symm
    have h3 : Commute zx zy := Subgroup.mem_center_iff.mp hzy zx
    exact ((hB.1 bx hbx cy hcy).mul_right h1).mul_left (h2.mul_right h3)
  have hCB : C = B F ζ hζ P := hB.2 C le_sup_left hcomm
  rw [← hCB]
  exact le_sup_right

theorem J_finite (P : CompatibleLocalData F ζ hζ) : Finite (J F ζ hζ P) := by
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := KPGlobalPrincipalCubicLagrangian.principal_discrete F ζ hζ
  have hA : IsClosed (KPGlobalPrincipalCubicLagrangian.A F : Set (D F)) :=
    Subgroup.isClosed_of_discreteTopology
  have hJ : IsCompact (J F ζ hζ P : Set (D F)) :=
    ((M_compact_open F ζ hζ P).1.inter_left hA)
  have hd : IsDiscrete (J F ζ hζ P : Set (D F)) :=
    (show IsDiscrete (KPGlobalPrincipalCubicLagrangian.A F : Set (D F)) from
      isDiscrete_iff_discreteTopology.mpr inferInstance).mono inf_le_left
  exact (hJ.finite hd).to_subtype

theorem rational_intersection_preimage (P : CompatibleLocalData F ζ hζ) :
    KPGlobalCenterRationalCharacter.R F ζ hζ ⊓ B F ζ hζ P =
      (J F ζ hζ P).comap (pD F ζ hζ) := by
  rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage]
  rfl

structure FiniteAdjustment (P : CompatibleLocalData F ζ hζ) where
  S : Finset (HeightOneSpectrum (𝓞 F))
  chi : ∀ v : KPHilbert.Place F, (P.localData v).L →ₜ* ℂˣ
  unitary : ∀ v (x : (P.localData v).L), ‖(chi v x : ℂ)‖ = 1
  complex_unchanged : ∀ w : InfinitePlace F, chi (Sum.inl w) = 1
  outside_unchanged : ∀ q, q ∉ S → chi (Sum.inr q) = 1

 def toRawAdjustment (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) :
    ProductPolarization.FiniteAdjustment F ζ hζ (toRawData F ζ hζ P) where
  S := T.S
  chi := T.chi
  unitary := T.unitary
  complex_unchanged := T.complex_unchanged
  outside_unchanged := T.outside_unchanged

def fromRawAdjustment (P : CompatibleLocalData F ζ hζ)
    (T : ProductPolarization.FiniteAdjustment F ζ hζ (toRawData F ζ hζ P)) :
    FiniteAdjustment F ζ hζ P where
  S := T.S
  chi := T.chi
  unitary := T.unitary
  complex_unchanged := T.complex_unchanged
  outside_unchanged := T.outside_unchanged

def adjustedLocalValue (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (v : KPHilbert.Place F)
    (b : localPreimage F ζ hζ v (P.localData v).L) : ℂˣ :=
  (P.localData v).lambda b * T.chi v ⟨localProjection F ζ hζ v b.val, b.property⟩

theorem adjustedLocalValue_outside (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ T.S)
    (b : localPreimage F ζ hζ (Sum.inr q) (P.localData (Sum.inr q)).L) :
    adjustedLocalValue F ζ hζ P T (Sum.inr q) b = (P.localData (Sum.inr q)).lambda b := by
  simp [adjustedLocalValue, T.outside_unchanged q hq]

def rawB (P : CompatibleLocalData F ζ hζ) :
    Subgroup (KPGlobalCenterRationalCharacter.Raw F ζ hζ) :=
  ((B F ζ hζ P).map (E F ζ hζ).subtype).comap
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

theorem raw_coordinate_mem (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    ∃ b : localPreimage F ζ hζ v (P.localData v).L,
      b.val.val = KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) := by
  exact (ProductPolarization.product_polarization F ζ hζ (toRawData F ζ hζ P)).2 x v

def rawCoordinate (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    localPreimage F ζ hζ v (P.localData v).L :=
  Classical.choose (raw_coordinate_mem F ζ hζ P x v)

 theorem rawCoordinate_val (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    (rawCoordinate F ζ hζ P x v).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) :=
  Classical.choose_spec (raw_coordinate_mem F ζ hζ P x v)

private theorem rawCoordinate_one (P : CompatibleLocalData F ζ hζ)
    (v : KPHilbert.Place F) : rawCoordinate F ζ hζ P 1 v = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  simpa using rawCoordinate_val F ζ hζ P 1 v

private theorem rawCoordinate_mul (P : CompatibleLocalData F ζ hζ)
    (x y : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    rawCoordinate F ζ hζ P (x * y) v =
      rawCoordinate F ζ hζ P x v * rawCoordinate F ζ hζ P y v := by
  apply Subtype.ext
  apply Subtype.ext
  change (rawCoordinate F ζ hζ P (x * y) v).val.val =
    (rawCoordinate F ζ hζ P x v).val.val * (rawCoordinate F ζ hζ P y v).val.val
  rw [rawCoordinate_val, rawCoordinate_val, rawCoordinate_val]
  exact map_mul _ _ _

private theorem adjustedLocalValue_one (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (v : KPHilbert.Place F) :
    adjustedLocalValue F ζ hζ P T v 1 = 1 := by
  have h : (⟨localProjection F ζ hζ v (1 : localPreimage F ζ hζ v (P.localData v).L).val,
      (1 : localPreimage F ζ hζ v (P.localData v).L).property⟩ : (P.localData v).L) = 1 := by
    apply Subtype.ext
    exact map_one _
  simp only [adjustedLocalValue, map_one, one_mul, h]

private theorem adjustedLocalValue_mul (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (v : KPHilbert.Place F)
    (b c : localPreimage F ζ hζ v (P.localData v).L) :
    adjustedLocalValue F ζ hζ P T v (b * c) =
      adjustedLocalValue F ζ hζ P T v b * adjustedLocalValue F ζ hζ P T v c := by
  unfold adjustedLocalValue
  rw [map_mul]
  have h : (⟨localProjection F ζ hζ v (b * c).val, (b * c).property⟩ :
      (P.localData v).L) =
      ⟨localProjection F ζ hζ v b.val, b.property⟩ *
        ⟨localProjection F ζ hζ v c.val, c.property⟩ := by
    apply Subtype.ext
    exact map_mul _ _ _
  rw [h, map_mul]
  ac_rfl

def rawProduct (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P) : ℂˣ :=
  ∏ᶠ v, adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v)

theorem rawProduct_finiteSupport (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P) :
    Function.HasFiniteMulSupport
      (fun v => adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v)) := by
  have hx : ∀ᶠ q in Filter.cofinite,
      x.val (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inr q) :=
    Filter.eventually_cofinite.mpr
      ((Filter.eventually_cofinite.mp x.val.property).preimage Sum.inr_injective.injOn)
  have hS : ∀ᶠ q in Filter.cofinite, q ∉ T.S := by
    apply Filter.eventually_cofinite.mpr
    simpa using T.S.finite_toSet
  have hg : ∀ᶠ q in Filter.cofinite,
      adjustedLocalValue F ζ hζ P T (Sum.inr q) (rawCoordinate F ζ hζ P x (Sum.inr q)) = 1 := by
    filter_upwards [hx, P.unramified_almost_everywhere, hS] with q hq hu hS
    rw [adjustedLocalValue_outside F ζ hζ P T q hS]
    apply hu.2.2
    rw [rawCoordinate_val]
    exact Subgroup.mem_map.mpr ⟨x.val (Sum.inr q), hq, rfl⟩
  have hf := Filter.eventually_cofinite.mp hg
  apply Set.Finite.subset ((Set.finite_range (Sum.inl : InfinitePlace F → KPHilbert.Place F)).union
    (hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)))
  intro v hv
  cases v with
  | inl w => exact Or.inl ⟨w, rfl⟩
  | inr q => exact Or.inr ⟨q, hv, rfl⟩

 theorem rawProduct_one (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : rawProduct F ζ hζ P T 1 = 1 := by
  simp only [rawProduct, rawCoordinate_one, adjustedLocalValue_one, finprod_one]

 theorem rawProduct_mul (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x y : rawB F ζ hζ P) :
    rawProduct F ζ hζ P T (x * y) =
      rawProduct F ζ hζ P T x * rawProduct F ζ hζ P T y := by
  unfold rawProduct
  simp only [rawCoordinate_mul, adjustedLocalValue_mul]
  exact finprod_mul_distrib (rawProduct_finiteSupport F ζ hζ P T x)
    (rawProduct_finiteSupport F ζ hζ P T y)

 def rawProductHom (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : rawB F ζ hζ P →* ℂˣ where
  toFun := rawProduct F ζ hζ P T
  map_one' := rawProduct_one F ζ hζ P T
  map_mul' := rawProduct_mul F ζ hζ P T

theorem rawProduct_continuous (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : Continuous (rawProduct F ζ hζ P T) := by
  exact (ProductPolarization.product_topology F ζ hζ (toRawData F ζ hζ P)
    (toRawAdjustment F ζ hζ P T)).1

private theorem localValue_central (v : KPHilbert.Place F) (e : rootsOfUnity 3 F) :
    KPGlobalCenterRationalCharacter.localValue F ζ hζ v
      (KPLocalCover.centralInjection F ζ hζ v e) =
        KPGlobalTorusFunctionData.iota F ζ hζ e := by
  have hu : IsUnit ((KPLocalCover.centralInjection F ζ hζ v e).g 0 0) ∧
      IsUnit ((KPLocalCover.centralInjection F ζ hζ v e).g 1 1) := by
    constructor <;> exact isUnit_one
  rw [KPGlobalCenterRationalCharacter.localValue, dif_pos hu]
  have h1 : hu.1.unit = 1 := Units.ext hu.1.unit_spec
  have h2 : hu.2.unit = 1 := Units.ext hu.2.unit_spec
  simp only [h1, h2, inv_one, mul_one]
  have ha : KPGlobalCenterRationalCharacter.localAbs F v 1 = 1 := by
    cases v <;> simp [KPGlobalCenterRationalCharacter.localAbs]
  have hm : Units.mk0 (KPGlobalCenterRationalCharacter.localAbs F v 1)
    (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F v 1)) = 1 := Units.ext ha
  simp only [hm, map_one, mul_one]
  rfl

private theorem rawCoordinate_central_projection (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) (e : rootsOfUnity 3 F)
    (hx : x.val v = KPLocalCover.centralInjection F ζ hζ v e) :
    localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val = 1 := by
  have hq : KPPGLLocalCover.projection F ζ hζ v
      (rawCoordinate F ζ hζ P x v).val.val = 1 := by
    rw [rawCoordinate_val, hx, KPPGLLocalCover.projection_coverQuotient]
    simp
  have hr : localRatioValue F ζ hζ v (rawCoordinate F ζ hζ P x v).val = 1 := by
    symm
    apply localRatioValue_eq F ζ hζ v
    simpa using hq.symm
  change KPGlobalCubicIdelePairing.localClass F v
    (localRatioValue F ζ hζ v (rawCoordinate F ζ hζ P x v).val) = 1
  rw [hr, map_one]

theorem rawProduct_productOne (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P)
    (hx : x.val ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ) :
    rawProduct F ζ hζ P T x = 1 := by
  obtain ⟨e, he, hex⟩ := Subgroup.mem_map.mp hx
  have he1 : KPAdelicCoverRestrictedProduct.centralProduct F e = 1 := he
  have hval : ∀ v, adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v) =
      KPGlobalTorusFunctionData.iota F ζ hζ (e v) := by
    intro v
    have hxv : x.val v = KPLocalCover.centralInjection F ζ hζ v (e v) :=
      congrArg (fun a : KPGlobalCenterRationalCharacter.Raw F ζ hζ => a v) hex.symm
    have hp := rawCoordinate_central_projection F ζ hζ P x v (e v) hxv
    let z : localCenter F ζ hζ v := ⟨(rawCoordinate F ζ hζ P x v).val, hp⟩
    have hz : (rawCoordinate F ζ hζ P x v).val = z.val := rfl
    have hchi : (⟨localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val,
        (rawCoordinate F ζ hζ P x v).property⟩ : (P.localData v).L) = 1 :=
      Subtype.ext hp
    unfold adjustedLocalValue
    rw [hchi, map_one, mul_one, (P.localData v).extends_center _ z hz]
    rw [localOmega_raw_formula F ζ hζ v z
      (KPLocalCover.centralInjection F ζ hζ v (e v))
      (by exact hxv ▸ (rawCoordinate_val F ζ hζ P x v).symm)]
    exact localValue_central F ζ hζ v (e v)
  unfold rawProduct
  simp only [hval]
  rw [← (KPGlobalTorusFunctionData.iota F ζ hζ).map_finprod
    (KPAdelicCoverRestrictedProduct.centralTuples_finiteSupport F e)]
  change KPGlobalTorusFunctionData.iota F ζ hζ
    (KPAdelicCoverRestrictedProduct.centralProduct F e) = 1
  rw [he1, map_one]

theorem rawProduct_splitScalar (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (u : KPGlobalCenterRationalCharacter.Ideles F)
    (x : rawB F ζ hζ P) (hx : x.val = KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u) :
    rawProduct F ζ hζ P T x = 1 := by
  unfold rawProduct
  have hval : ∀ v, adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v) = 1 := by
    intro v
    have hq : KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) = 1 := by
      rw [hx]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v) u, rfl⟩
    have hc : rawCoordinate F ζ hζ P x v = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact (rawCoordinate_val F ζ hζ P x v).trans hq
    rw [hc]
    exact adjustedLocalValue_one F ζ hζ P T v
  simp only [hval, finprod_one]

private theorem scalarTuple_mem_rawB (P : CompatibleLocalData F ζ hζ)
    (u : KPGlobalCenterRationalCharacter.Ideles F) :
    KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u ∈ rawB F ζ hζ P := by
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ u) ∈
      (B F ζ hζ P).map (E F ζ hζ).subtype
  have h : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ u) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨u, rfl⟩
  rw [h]
  exact Subgroup.one_mem _

private theorem rawProduct_kernel (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = 1) :
    rawProduct F ζ hζ P T x = 1 := by
  obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).mp hx
  let s : rawB F ζ hζ P := ⟨KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u,
    scalarTuple_mem_rawB F ζ hζ P u⟩
  have hs : rawProduct F ζ hζ P T s = 1 :=
    rawProduct_splitScalar F ζ hζ P T u s rfl
  have hm : (x * s⁻¹).val ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x.val * s.val⁻¹) = 1
    rw [map_mul, map_inv]
    change KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val *
      (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ u)⁻¹ = 1
    rw [hu, mul_inv_cancel]
  have hprod := rawProduct_productOne F ζ hζ P T (x * s⁻¹) hm
  change rawProductHom F ζ hζ P T (x * s⁻¹) = 1 at hprod
  rw [map_mul, map_inv] at hprod
  change rawProductHom F ζ hζ P T s = 1 at hs
  change rawProductHom F ζ hζ P T x = 1
  simpa only [hs, inv_one, mul_one] using hprod

private theorem rawProduct_independent (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x y : rawB F ζ hζ P)
    (hxy : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ y.val)) :
    rawProduct F ζ hζ P T x = rawProduct F ζ hζ P T y := by
  have hk : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x * y⁻¹).val) = 1 := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x.val * y.val⁻¹)) = 1
    rw [map_mul, map_inv, map_mul, map_inv, hxy, mul_inv_cancel]
  have h := rawProduct_kernel F ζ hζ P T (x * y⁻¹) hk
  change rawProductHom F ζ hζ P T (x * y⁻¹) = 1 at h
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h

theorem B_has_raw_lift (P : CompatibleLocalData F ζ hζ) (b : B F ζ hζ P) :
    ∃ x : rawB F ζ hζ P,
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) b.val.val
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.M F ζ hζ) y
  have h : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) = b.val.val :=
    (congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ) hx).trans hy
  refine ⟨⟨x, ?_⟩, h⟩
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) ∈
      (B F ζ hζ P).map (E F ζ hζ).subtype
  rw [h]
  exact Subgroup.mem_map.mpr ⟨b.val, b.property, rfl⟩

def lambdaValue (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b : B F ζ hζ P) : ℂˣ :=
  rawProduct F ζ hζ P T (Classical.choose (B_has_raw_lift F ζ hζ P b))

theorem lambdaValue_raw_formula (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b : B F ζ hζ P) (x : rawB F ζ hζ P)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val) :
    lambdaValue F ζ hζ P T b = rawProduct F ζ hζ P T x := by
  apply rawProduct_independent F ζ hζ P T
  exact (Classical.choose_spec (B_has_raw_lift F ζ hζ P b)).trans hx.symm

theorem lambdaValue_one (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : lambdaValue F ζ hζ P T 1 = 1 := by
  rw [lambdaValue_raw_formula F ζ hζ P T 1 1 (by simp)]
  exact rawProduct_one F ζ hζ P T

theorem lambdaValue_mul (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b c : B F ζ hζ P) :
    lambdaValue F ζ hζ P T (b * c) =
      lambdaValue F ζ hζ P T b * lambdaValue F ζ hζ P T c := by
  obtain ⟨x, hx⟩ := B_has_raw_lift F ζ hζ P b
  obtain ⟨y, hy⟩ := B_has_raw_lift F ζ hζ P c
  have hxy : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x * y).val) = (b * c).val.val := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x.val * y.val)) = b.val.val * c.val.val
    rw [map_mul, map_mul, hx, hy]
  rw [lambdaValue_raw_formula F ζ hζ P T (b * c) (x * y) hxy,
    lambdaValue_raw_formula F ζ hζ P T b x hx,
    lambdaValue_raw_formula F ζ hζ P T c y hy]
  exact rawProduct_mul F ζ hζ P T x y

theorem lambdaValue_continuous (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : Continuous (lambdaValue F ζ hζ P T) := by
  have hq := (ProductPolarization.product_topology F ζ hζ (toRawData F ζ hζ P)
    (toRawAdjustment F ζ hζ P T)).2
  apply hq.continuous_iff.mpr
  have heq : (lambdaValue F ζ hζ P T) ∘
      ProductPolarization.rawProjection F ζ hζ (toRawData F ζ hζ P) =
      rawProduct F ζ hζ P T := by
    funext x
    exact lambdaValue_raw_formula F ζ hζ P T _ x rfl
  exact heq.symm ▸ rawProduct_continuous F ζ hζ P T

def lambdaB (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : B F ζ hζ P →ₜ* ℂˣ where
  toFun := lambdaValue F ζ hζ P T
  map_one' := lambdaValue_one F ζ hζ P T
  map_mul' := lambdaValue_mul F ζ hζ P T
  continuous_toFun := lambdaValue_continuous F ζ hζ P T

theorem lambdaB_extends_center (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b : B F ζ hζ P)
    (z : KPGlobalCenterRationalCharacter.Z F ζ hζ) (hz : b.val = z.val) :
    lambdaB F ζ hζ P T b = KPGlobalCenterRationalCharacter.omegaA F ζ hζ z := by
  exact (ProductPolarization.product_character_values F ζ hζ (toRawData F ζ hζ P)
    (toRawAdjustment F ζ hζ P T) (lambdaValue F ζ hζ P T)
    (lambdaValue_raw_formula F ζ hζ P T)).1 b z hz

theorem lambdaB_norm (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b : B F ζ hζ P) :
    ‖(lambdaB F ζ hζ P T b : ℂ)‖ =
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ b.val : ℝ≥0) : ℝ) := by
  exact (ProductPolarization.product_character_values F ζ hζ (toRawData F ζ hζ P)
    (toRawAdjustment F ζ hζ P T) (lambdaValue F ζ hζ P T)
    (lambdaValue_raw_formula F ζ hζ P T)).2 b

theorem lambdaB_raw_formula (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b : B F ζ hζ P) (x : rawB F ζ hζ P)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val) :
    lambdaB F ζ hζ P T b =
      ∏ᶠ v, adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v) := by
  change lambdaValue F ζ hζ P T b = rawProduct F ζ hζ P T x
  exact lambdaValue_raw_formula F ζ hζ P T b x hx

theorem exists_finite_compatible_adjustment (P : CompatibleLocalData F ζ hζ) :
    ∃ T : FiniteAdjustment F ζ hζ P,
      ∀ (b : B F ζ hζ P) (r : KPGlobalCenterRationalCharacter.R F ζ hζ),
        b.val = r.val →
        lambdaB F ζ hζ P T b = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r := by
  obtain ⟨T, hT⟩ := ProductPolarization.finite_intersection_adjustment F ζ hζ
    (toRawData F ζ hζ P)
  refine ⟨fromRawAdjustment F ζ hζ P T, ?_⟩
  intro b r hbr
  obtain ⟨x, hx⟩ := B_has_raw_lift F ζ hζ P b
  rw [lambdaB_raw_formula F ζ hζ P _ b x hx]
  exact hT x (r) (hx.trans (congrArg Subtype.val hbr))

end
end DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter

section

open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

attribute [local instance] localCoverTopology

theorem exists_compatible_local_data : Nonempty (CompatibleLocalData F ζ hζ) := by
  obtain ⟨P⟩ := ProductPolarization.compatible_local_choices F ζ hζ
  exact ⟨{ localData := fun v => fromRawLocal F ζ hζ v (P.localData v)
           complex_full := P.complex_full
           unramified_almost_everywhere := P.unramified_almost_everywhere }⟩

end
end DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.PhaseTrivialFiniteLevels
section







open scoped NumberField Classical BigOperators Topology

open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private lemma diag_inverse (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit⁻¹.val = A⁻¹ 0 0 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 0 0) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h10, mul_zero, add_zero, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit_spec
  change A⁻¹ 0 0 * A 0 0 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 0 0 * A 0 0) := by rw [h]
    _ = A⁻¹ 0 0 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma diag_inverse11 (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹.val = A⁻¹ 1 1 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 1 1) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h01, mul_zero, zero_add, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit_spec
  change A⁻¹ 1 1 * A 1 1 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 1 1 * A 1 1) := by rw [h]
    _ = A⁻¹ 1 1 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma preimage_diag (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈
      KPGlobalTorusFunctionData.ordinaryTorus F) : A 1 0 = 0 ∧ A 0 1 = 0 := by
  obtain ⟨B, hB, h10, h01⟩ := hA
  rw [QuotientGroup.mk'_eq_mk'] at hB
  obtain ⟨z, hz, he⟩ := hB
  obtain ⟨u, rfl⟩ := hz
  rw [← he]
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
private lemma ratio_continuous : Continuous (KPGlobalTorusFunctionData.torusRatio F) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  let S := (KPGlobalTorusFunctionData.ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).1.unit
  let w (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).2.unit
  have hu : Continuous u := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (u A).val)
      have he : (fun A : q ⁻¹' S => (u A).val) = fun A => A.val 0 0 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (u A)⁻¹.val) = fun A => A.val⁻¹ 0 0 := by
        funext A; exact diag_inverse F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (u A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have hw : Continuous w := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (w A).val)
      have he : (fun A : q ⁻¹' S => (w A).val) = fun A => A.val 1 1 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (w A)⁻¹.val) = fun A => A.val⁻¹ 1 1 := by
        funext A; exact diag_inverse11 F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (w A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have he : (KPGlobalTorusFunctionData.torusRatio F) ∘ S.restrictPreimage q =
      fun A => u A * (w A)⁻¹ := by
    funext A
    apply Units.ext
    exact KPGlobalTorusFunctionData.ratio_formula F _ A.val rfl
      (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
  rw [he]
  exact hu.mul hw.inv

private theorem small_powers (z : ℂ) (h : ∀ n : ℕ, ‖z ^ n - 1‖ < 1 / 2) : z = 1 := by
  by_contra hz
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖z - 1‖)
  have hl : (n : ℝ) / 2 ≤ (∑ i ∈ Finset.range n, z ^ i).re := by
    rw [Complex.re_sum]
    calc
      (n : ℝ) / 2 = ∑ i ∈ Finset.range n, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ i ∈ Finset.range n, (z ^ i).re := by
        apply Finset.sum_le_sum
        intro i hi
        have hr := Complex.re_le_norm (1 - z ^ i)
        have hh := h i
        rw [norm_sub_rev] at hh
        simp only [Complex.sub_re, Complex.one_re] at hr
        linarith
  have hu : ‖∑ i ∈ Finset.range n, z ^ i‖ * ‖z - 1‖ < 1 / 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact h n
  have hl' := Complex.re_le_norm (∑ i ∈ Finset.range n, z ^ i)
  have hn' : 1 < (n : ℝ) * ‖z - 1‖ := (div_lt_iff₀ hp).mp hn
  have hm := mul_le_mul_of_nonneg_right (hl.trans hl') (le_of_lt hp)
  nlinarith

private lemma pD_continuous :
    Continuous (KPGlobalProductPolarizationCharacter.pD F ζ hζ) := by
  apply QuotientGroup.continuous_mk.comp
  apply (ratio_continuous F).comp
  exact ((KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
    continuous_subtype_val).subtype_mk (fun t => t.property)

private lemma finite_basis (W : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ))
    (hW : W ∈ 𝓝 1) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      (U.toOpenSubgroup : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ)) ⊆ W := by
  have he : KPGlobalTorusFunctionData.finitePart F ζ hζ =
      ActualFiniteFactor.finiteSubgroup F ζ hζ := by
    rw [ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
    apply congrArg (fun H : Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) =>
      H.map ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)))
    ext x
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
    rfl
  suffices hb : ∀ (W : Set (ActualFiniteFactor.finiteSubgroup F ζ hζ)), W ∈ 𝓝 1 →
      ∃ U : CompactOpenLevel (ActualFiniteFactor.finiteSubgroup F ζ hζ),
        (U.toOpenSubgroup : Set (ActualFiniteFactor.finiteSubgroup F ζ hζ)) ⊆ W by
    have hb' : ∀ (W : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ)), W ∈ 𝓝 1 →
      ∃ U : CompactOpenLevel (KPGlobalTorusFunctionData.finitePart F ζ hζ),
        (U.toOpenSubgroup : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ)) ⊆ W := by
      rw [he]
      exact hb
    exact hb' W hW
  intro W hW
  obtain ⟨J, hJ⟩ := ActualFiniteFactor.productLevels_cofinal F ζ hζ W hW
  have hc := ActualFiniteFactor.productSubgroup_compact_open F ζ hζ J
  exact ⟨⟨⟨_, hc.2⟩, hc.1⟩, hJ⟩
theorem finitePart_eq_closure : KPGlobalTorusFunctionData.finitePart F ζ hζ =
    ActualFiniteFactor.finiteSubgroup F ζ hζ := by
  rw [ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
  unfold KPGlobalTorusFunctionData.finitePart ActualFiniteFactor.tupleFactor
    PGLComplex.AdelicSlicesRaw.finiteSubgroup
  congr 1
  ext x
  simp [PGLComplex.AdelicSlicesRaw.finiteTuples, Subgroup.mem_iInf, MonoidHom.mem_ker]

theorem finitePart_compactOpen_basis
    (W : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ)) (hW : W ∈ 𝓝 1) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      (U.toOpenSubgroup : Set _) ⊆ W := by
  revert W
  unfold KPGlobalTorusFunctionData.FiniteLevel
  rw [finitePart_eq_closure F ζ hζ]
  intro W hW
  obtain ⟨J, hJ⟩ := ActualFiniteFactor.productLevels_cofinal F ζ hζ W hW
  exact ⟨⟨⟨_, (ActualFiniteFactor.productSubgroup_compact_open F ζ hζ J).2⟩,
    (ActualFiniteFactor.productSubgroup_compact_open F ζ hζ J).1⟩, hJ⟩

theorem finite_level_with_trivial_phase
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hKM : K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P)
    (hopen : IsOpen (K : Set (KPGlobalCubicIdelePairing.D F))) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ j : KPGlobalTorusFunctionData.E F ζ hζ,
        j ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype →
        KPGlobalProductPolarizationCharacter.pD F ζ hζ j ∈ K ∧
        ∀ b : KPGlobalProductPolarizationCharacter.B F ζ hζ P, b.val = j →
          KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val) = 1 := by
  let phase : KPGlobalProductPolarizationCharacter.B F ζ hζ P →* ℂˣ :=
    (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T).toMonoidHom /
      (KPGlobalCenterRationalCharacter.positiveComplex.comp
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ).comp
          (KPGlobalProductPolarizationCharacter.B F ζ hζ P).subtype))
  have hp : Continuous phase := by
    apply (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T).continuous_toFun.mul
    apply Continuous.inv
    apply (show Continuous KPGlobalCenterRationalCharacter.positiveComplex from ?_).comp
    · exact (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ).comp continuous_subtype_val
    · exact ((Complex.continuous_ofReal.comp NNReal.continuous_coe).units_map _)
  let N : Set (KPGlobalProductPolarizationCharacter.B F ζ hζ P) :=
    {b | ‖(phase b : ℂ) - 1‖ < 1 / 2}
  have hoN : IsOpen N := isOpen_lt ((Units.continuous_val.comp hp).sub continuous_const).norm continuous_const
  have h1N : (1 : KPGlobalProductPolarizationCharacter.B F ζ hζ P) ∈ N := by
    change ‖(phase 1 : ℂ) - 1‖ < 1 / 2
    simp
  obtain ⟨V, hoV, heV⟩ := isOpen_induced_iff.mp hoN
  have h1V : (1 : KPGlobalTorusFunctionData.E F ζ hζ) ∈ V := by
    change (1 : KPGlobalProductPolarizationCharacter.B F ζ hζ P).val ∈ V
    rw [← Set.mem_preimage, heV]
    exact h1N
  let O := V ∩ (KPGlobalProductPolarizationCharacter.pD F ζ hζ) ⁻¹' (K : Set (KPGlobalCubicIdelePairing.D F))
  have hoO : IsOpen O := hoV.inter (hopen.preimage (pD_continuous F ζ hζ))
  have h1O : (1 : KPGlobalTorusFunctionData.E F ζ hζ) ∈ O := ⟨h1V, by simp [K.one_mem]⟩
  obtain ⟨W, hoW, heW⟩ := isOpen_induced_iff.mp hoO
  have h1W : (1 : KPGlobalTorusFunctionData.G F ζ hζ) ∈ W := by
    change (1 : KPGlobalTorusFunctionData.E F ζ hζ).val ∈ W
    rw [← Set.mem_preimage, heW]
    exact h1O
  obtain ⟨U, hU⟩ := finite_basis F ζ hζ
    ((KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype ⁻¹' W)
    ((hoW.preimage continuous_subtype_val).mem_nhds h1W)
  have hlevel (j : KPGlobalTorusFunctionData.E F ζ hζ)
      (hj : j ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) : j ∈ O := by
    obtain ⟨u, hu, heu⟩ := hj
    have huw := hU hu
    change u.val ∈ W at huw
    rw [← heW]
    change j.val ∈ W
    change u.val = j.val at heu
    exact heu ▸ huw
  refine ⟨U, ?_⟩
  intro j hj
  refine ⟨(hlevel j hj).2, ?_⟩
  intro b hb
  change phase b = 1
  apply Units.ext
  apply small_powers
  intro n
  have hjn : j ^ n ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype := Subgroup.pow_mem _ hj n
  have hn := (hlevel (j ^ n) hjn).1
  have hbn : (b ^ n).val = j ^ n := by simp [hb]
  have hmem : b ^ n ∈ N := by
    rw [← heV]
    change (b ^ n).val ∈ V
    rw [hbn]
    exact hn
  change ‖(phase (b ^ n) : ℂ) - 1‖ < 1 / 2 at hmem
  simpa only [map_pow, Units.val_pow_eq_pow_val] using hmem
end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ArchimedeanChartCharacter
section






open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def archUnit (z : KPGlobalTorusFunctionData.TorusArch F) (w : InfinitePlace F) : w.Completionˣ :=
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)
  if h : z w = 0 then 1 else Units.mk0 (e.symm (z w))
    (by exact fun h0 => h (by simpa using congrArg e h0))
 def archIdele (z : KPGlobalTorusFunctionData.TorusArch F) : KPGlobalTorusFunctionData.Ideles F where
  val := (fun w => (archUnit F ζ hζ z w).val, 1)
  inv := (fun w => (archUnit F ζ hζ z w).inv, 1)
  val_inv := by
    apply Prod.ext
    · funext w; exact (archUnit F ζ hζ z w).val_inv
    · exact one_mul _
  inv_val := by
    apply Prod.ext
    · funext w; exact (archUnit F ζ hζ z w).inv_val
    · exact one_mul _
private theorem arch_eval (z : KPGlobalTorusFunctionData.TorusArch F) (v : KPHilbert.Place F) :
    KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z) =
      (match v with | Sum.inl w => archUnit F ζ hζ z w | Sum.inr q => 1) := by
  cases v with
  | inl w => apply Units.ext; rfl
  | inr q => apply Units.ext; rfl
private theorem arch_cube (z : KPGlobalTorusFunctionData.TorusArch F) :
    archIdele F ζ hζ z ∈ CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) := by
  apply (QuotientGroup.eq_one_iff _).mp
  apply KPGlobalCubicIdelePairing.classComparison_injective F
  rw [map_one]
  apply RestrictedProduct.ext
  intro v
  change KPGlobalCubicIdelePairing.localClass F v (KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z)) = 1
  cases v with
  | inl w =>
    letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
    exact Subsingleton.elim _ _
  | inr q => rw [arch_eval]; exact map_one _
private theorem arch_tuple (z : KPGlobalTorusFunctionData.TorusArch F) :
    KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ (archIdele F ζ hζ z) =
      KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ z := by
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.A F ζ hζ v (KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z)) = _
  rw [arch_eval]
  cases v with
  | inl w => rfl
  | inr q => exact KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inr q)
theorem arch_center (z : KPGlobalTorusFunctionData.TorusArch F) :
    ∃ c : KPGlobalCenterRationalCharacter.Z F ζ hζ,
      c.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
      KPGlobalCenterRationalCharacter.omegaA F ζ hζ c =
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ c.val) := by
  let y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) :=
    ⟨archIdele F ζ hζ z, arch_cube F ζ hζ z⟩
  let c := KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y
  have hc : c.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z := by
    apply Subtype.ext
    rw [KPGlobalCenterRationalCharacter.cubeLift_formula]
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
        (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ (archIdele F ζ hζ z))) = _
    rw [arch_tuple]
    rfl
  refine ⟨c, hc, ?_⟩
  have ho := KPGlobalCenterRationalCharacter.omegaA_cube F ζ hζ y
  have hn := KPGlobalCenterRationalCharacter.omegaA_norm F ζ hζ c
  have hp (u : (ℝ≥0)ˣ) :
      ‖((KPGlobalCenterRationalCharacter.positiveComplex u : ℂˣ) : ℂ)‖ = ((u : ℝ≥0) : ℝ) := by
    change ‖(((u : ℝ≥0) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [ho, hp] at hn
  have hu : KPGlobalCenterRationalCharacter.sixthPower (KPGlobalTorusFunctionData.ideleAbs F y.val) =
      KPGlobalCenterRationalCharacter.nu F ζ hζ c.val := by
    apply Units.ext
    exact NNReal.eq hn
  exact ho.trans (congrArg KPGlobalCenterRationalCharacter.positiveComplex hu)

theorem normalized_arch_chart_character_one
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ :
      (Q.H = KPGlobalCenterRationalCharacter.R F ζ hζ ∧
        ∀ (r : Q.H) (s : KPGlobalCenterRationalCharacter.R F ζ hζ), r.val = s.val →
          Q.character r = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)) ∨
      (Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P ∧
        ∀ (r : Q.H) (s : KPGlobalProductPolarizationCharacter.B F ζ hζ P), r.val = s.val →
          Q.character r = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val))) :
    ∀ z : KPGlobalTorusFunctionData.TorusArch F,
      ∃ h : Q.H, h.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
        Q.character h = 1 := by
  intro z
  obtain ⟨c, hc, hχc⟩ := arch_center F ζ hζ z
  rcases hQ with ⟨hH, hχ⟩ | ⟨hH, hχ⟩
  · have hr : c.val ∈ KPGlobalCenterRationalCharacter.R F ζ hζ :=
      Subgroup.mem_sup_right c.property
    let r : KPGlobalCenterRationalCharacter.R F ζ hζ := ⟨c.val, hr⟩
    let h : Q.H := ⟨c.val, hH.symm ▸ hr⟩
    refine ⟨h, hc, ?_⟩
    rw [hχ h r rfl]
    rw [KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ r 1 c (by simp [r]), hχc]
    exact div_self' _
  · have hb : c.val ∈ KPGlobalProductPolarizationCharacter.B F ζ hζ P :=
      KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ P c.property
    let b : KPGlobalProductPolarizationCharacter.B F ζ hζ P := ⟨c.val, hb⟩
    let h : Q.H := ⟨c.val, hH.symm ▸ hb⟩
    refine ⟨h, hc, ?_⟩
    rw [hχ h b rfl]
    rw [KPGlobalProductPolarizationCharacter.lambdaB_extends_center F ζ hζ P T b c rfl, hχc]
    exact div_self' _
end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.PrincipalTorusCoordinateInjectivity
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.FrozenTorus
open KPGlobalCubicIdelePairing
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

open _root_.DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw renaming char_mem → char_mem

theorem outside_good (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ A.Sf) :
    ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
  intro hb
  have hs : (6 : 𝓞 F) ∈ q.asIdeal := by
    rcases hb with hb | hb
    · exact q.asIdeal.mem_of_dvd (⟨3, by norm_num⟩ : (2 : 𝓞 F) ∣ 6) (char_mem F q 2 hb)
    · exact q.asIdeal.mem_of_dvd (⟨2, by norm_num⟩ : (3 : 𝓞 F) ∣ 6) (char_mem F q 3 hb)
  exact hq (A.above_six q hs)

private theorem localPairing_one_left (v : KPHilbert.Place F) (a : LocalD F v) :
    localPairing F A.zeta12 A.primitive_zeta12 v 1 a = 1 := by
  induction a using QuotientGroup.induction_on with
  | H a =>
    change KPHilbert.B3 F A.zeta12 A.primitive_zeta12 v 1 a = 1
    simpa using ((KPHilbert.B3_laws F A.zeta12 A.primitive_zeta12 v).2.2.2.2.1 1 a).1

theorem supported_class_mem_unit (u : _root_.IdeleGroup F)
    (hu : u ∈ _root_.IdeleGroup.supportedAt (K := F) (A.Sf : Set _))
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ A.Sf) :
    classComparison F (QuotientGroup.mk' _ (_root_.IdeleGroup.equivAdeleRingUnits u))
      (Sum.inr q) ∈ U F (Sum.inr q) := by
  have hunit := (_root_.IdeleGroup.mem_supportedAt_iff
    (K := F) (A.Sf : Set _) u).mp hu q hq
  letI : ValuativeRel (q.adicCompletion F) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  have mem (z : q.adicCompletion F) (hz : z ∈ q.adicCompletionIntegers F) :
      z ∈ (ValuativeRel.valuation (q.adicCompletion F)).integer := by
    rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
    exact (Valuation.vle_one_iff
      (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))).mpr hz
  let z := u.2 q
  let b : KPHilbert.LocalIntegerUnits F q :=
    ⟨⟨z.val, mem _ hunit.1⟩, ⟨z.inv, mem _ hunit.2⟩,
      by apply Subtype.ext; exact z.val_inv,
      by apply Subtype.ext; exact z.inv_val⟩
  exact ⟨_, ⟨b, rfl⟩, rfl⟩

theorem principal_eq_one_of_frozen_coordinates
    (hCl : Subsingleton (ClassGroup A.R)) (d : D F)
    (hd : d ∈ KPGlobalPrincipalCubicLagrangian.A F)
    (hS : ∀ q ∈ A.Sf, classComparison F d (Sum.inr q) = 1)
    (hU : ∀ q ∉ A.Sf, classComparison F d (Sum.inr q) ∈ U F (Sum.inr q)) :
    d = 1 := by
  apply (beta3_radical_zero F A.zeta12 A.primitive_zeta12 d).mp
  intro y
  induction y using QuotientGroup.induction_on with
  | H y =>
    let e := _root_.IdeleGroup.equivAdeleRingUnits (K := F)
    obtain ⟨u, a, hu, hy⟩ :=
      exists_supportedAt_mul_principalIdele_of_classGroup_subsingleton
        F A hCl (e.symm y)
    have hy' : y = e u * IdeleGroup.unitEmbedding (𝓞 F) F a := by
      have h := congrArg e hy
      simpa only [e, MulEquiv.apply_symm_apply, map_mul,
        _root_.IdeleGroup.equivAdeleRingUnits_principalIdele] using h
    change beta3 F A.zeta12 A.primitive_zeta12 d (QuotientGroup.mk' _ y) = 1
    rw [hy', map_mul, (beta3_bilinear F A.zeta12 A.primitive_zeta12).2.1]
    have hp : beta3 F A.zeta12 A.primitive_zeta12 d
        (KPGlobalPrincipalCubicLagrangian.principalClass F a) = 1 := by
      have hm : d ∈ KPGlobalPrincipalCubicLagrangian.annihilator
          F A.zeta12 A.primitive_zeta12 (KPGlobalPrincipalCubicLagrangian.A F) := by
        rw [KPGlobalPrincipalCubicLagrangian.principal_self_annihilating]
        exact hd
      exact hm _ ⟨a, rfl⟩
    have hu' : beta3 F A.zeta12 A.primitive_zeta12 d (QuotientGroup.mk' _ (e u)) = 1 := by
      unfold beta3 restrictedBeta
      apply finprod_eq_one_of_forall_eq_one
      intro v
      cases v with
      | inl w =>
        letI := local_complex_trivial F w
        rw [show classComparison F d (Sum.inl w) = 1 from Subsingleton.elim _ _]
        exact localPairing_one_left A _ _
      | inr q =>
        by_cases hq : q ∈ A.Sf
        · rw [hS q hq]
          exact localPairing_one_left A _ _
        · exact tame_unit_isotropic F A.zeta12 A.primitive_zeta12 q
            (outside_good A q hq) _ _ (hU q hq) (supported_class_mem_unit A u hu q hq)
    change beta3 F A.zeta12 A.primitive_zeta12 d (QuotientGroup.mk' _ (e u)) *
      beta3 F A.zeta12 A.primitive_zeta12 d
        (KPGlobalPrincipalCubicLagrangian.principalClass F a) = 1
    rw [hu', hp, mul_one]

end DedekindZetaZeroFree.EisensteinReferenceSections.FrozenTorus

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.UnramifiedCharacterExtensions
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.FrozenChoices
open KPGlobalProductPolarizationCharacter
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
open _root_.DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter renaming fromRawLocal → fromRawLocal

theorem exists_initial :
    ∃ P : CompatibleLocalData F A.zeta12 A.primitive_zeta12,
      ∀ q ∉ A.Sf, IsUnramified F A.zeta12 A.primitive_zeta12 q
        (P.localData (Sum.inr q)) := by
  let complexData (w : InfinitePlace F) :=
    (ProductPolarization.complex_local_polarization
      F A.zeta12 A.primitive_zeta12 w).choose
  let finiteData (q : HeightOneSpectrum (𝓞 F)) :
      LocalPolarization F A.zeta12 A.primitive_zeta12 (Sum.inr q) :=
    if h : q ∈ A.Sf then
      fromRawLocal F A.zeta12 A.primitive_zeta12 _
        (ProductPolarization.finite_local_polarization
          F A.zeta12 A.primitive_zeta12 q).some
    else fromRawLocal F A.zeta12 A.primitive_zeta12 _
      (ProductPolarization.good_local_extension
        F A.zeta12 A.primitive_zeta12 q (FrozenTorus.outside_good A q h)).choose
  have hf (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ A.Sf) :
      IsUnramified F A.zeta12 A.primitive_zeta12 q (finiteData q) := by
    unfold finiteData
    rw [dif_neg hq]
    exact (ProductPolarization.good_local_extension F A.zeta12 A.primitive_zeta12
      q (FrozenTorus.outside_good A q hq)).choose_spec
  refine ⟨{
    localData := fun v => match v with
      | Sum.inl w => fromRawLocal F A.zeta12 A.primitive_zeta12 _ (complexData w)
      | Sum.inr q => finiteData q
    complex_full := ?_
    unramified_almost_everywhere := ?_ }, hf⟩
  · intro w
    exact (ProductPolarization.complex_local_polarization
      F A.zeta12 A.primitive_zeta12 w).choose_spec
  · filter_upwards [A.Sf.finite_toSet.compl_mem_cofinite] with q hq
    exact hf q hq

end DedekindZetaZeroFree.EisensteinReferenceSections.FrozenChoices

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Spherical.CubicShellDeformation
section








set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Valued Classical
open NumberField IsDedekindDomain KPLocalExceptionalConstruction
open MeasureTheory ValuativeRel KPLocalPrincipalSeries
open KPRankOneTameSphericalFactor KPRankOneRootParameter KPRankOneShellContinuation
open KPExceptionalRaw.FiniteSource.GoodSphericalVector

theorem integral_of_geometric_cubic_shells
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) (H : K → ℂ) (a b r : ℂ) (hr : ‖r‖ < 1)
    (hInt : Integrable H μ)
    (hBall : (∫ x in ((valuation K).integer : Set K), H x ∂μ) = a)
    (hShell : ∀ n : ℕ, (∫ x in negativeValuationShell K n, H x ∂μ) =
      if 3 ∣ n + 1 then (1 - b) * r ^ ((n + 1) / 3) * a else 0) :
    (∫ x, H x ∂μ) = ((1 - b * r) / (1 - r)) * a := by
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
  have hr1 : 1 - r ≠ 0 := by
    intro h
    have he : r = 1 := by linear_combination -h
    simpa [he] using hr
  let f : ℕ → ℂ := fun n => if 3 ∣ n + 1 then (1 - b) * r ^ ((n + 1) / 3) * a else 0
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
  have hfj (k : ℕ) : f (j k) = (1 - b) * r ^ (k + 1) * a := by
    have h1 : j k + 1 = 3 * (k + 1) := by dsimp [j]; omega
    have h2 : 3 ∣ j k + 1 := by rw [h1]; exact dvd_mul_right 3 (k + 1)
    simp only [f, if_pos h2, h1, Nat.mul_div_right _ (by decide : 0 < 3)]
  have hg : HasSum (fun k : ℕ => (1 - b) * r ^ (k + 1) * a) ((1 - b) * r / (1 - r) * a) := by
    have hh := ((hasSum_geometric_of_norm_lt_one hr).mul_left ((1 - b) * r)).mul_right a
    change HasSum _ ((1 - b) * r * (1 - r)⁻¹ * a) at hh
    have he : (fun k : ℕ => (1 - b) * r ^ (k + 1) * a) =
        (fun k : ℕ => (1 - b) * r * r ^ k * a) := by
      funext k
      simp only [pow_succ]
      ring
    rw [he]
    simpa only [div_eq_mul_inv] using hh
  have hf : HasSum f ((1 - b) * r / (1 - r) * a) := by
    apply (hj.hasSum_iff hf0).mp
    simpa only [Function.comp_def, hfj] using hg
  have hsum := hasSum_integral_iUnion hm hd (hInt.integrableOn)
  have hsum' : HasSum f (∫ x in ((valuation K).integer : Set K)ᶜ, H x ∂μ) := by
    simpa only [hc, hShell, f] using hsum
  have ht : (∫ x in ((valuation K).integer : Set K)ᶜ, H x ∂μ) =
      (1 - b) * r / (1 - r) * a := hsum'.unique hf
  rw [← integral_add_compl ((valuation K).isOpen_integer.measurableSet) hInt, hBall, ht]
  field_simp
  <;> ring

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
  {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : KPLocalStoneVonNeumann.LocalHeisenbergData H D}

theorem spherical_integer_ball_integral
    (A : LocalBorelData (K := K) (G := G) T)
    (P : KPLocalStoneVonNeumann.Polarization T) (I : IwasawaData A)
    (μ : Measure K) (φ : compactPicture A P I .plus)
    (hφ : IsSphericalVector K A P I .plus φ)
    (hw : A.liftedW ∈ I.compact.toOpenSubgroup)
    (hn : ∀ x : (valuation K).integer,
      (A.upperRoot (Multiplicative.ofAdd (x : K)) : G) ∈ I.compact.toOpenSubgroup)
    (s : ℂ) :
    (∫ x in ((valuation K).integer : Set K),
      ((compactTrivialization A P I .plus s φ).val
        (A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G))).val 1 ∂μ) =
      (haarMass K μ : ℂ) := by
  have hm := (valuation K).isOpen_integer.measurableSet
  have hv : Set.EqOn (fun x : K =>
      ((compactTrivialization A P I .plus s φ).val
        (A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G))).val 1)
      (fun _ => (1 : ℂ)) ((valuation K).integer : Set K) := by
    intro x hx
    let k : I.compact.toOpenSubgroup := ⟨_,
      I.compact.toOpenSubgroup.mul_mem (I.compact.toOpenSubgroup.inv_mem hw) (hn ⟨x, hx⟩)⟩
    have hf := congrArg (fun f => (f.val 1).val 1) (hφ.2 s k)
    change ((compactTrivialization A P I .plus s φ).val (1 * (k : G))).val 1 = _ at hf
    rw [one_mul] at hf
    exact hf.trans (hφ.1 s)
  rw [setIntegral_congr_fun hm hv]
  simp [haarMass, Measure.real]

theorem compact_coordinate_deformation
    (A : LocalBorelData (K := K) (G := G) T)
    (P : KPLocalStoneVonNeumann.Polarization T) (I : IwasawaData A)
    (ε : Sign) (φ : compactPicture A P I ε) (s : ℂ) (g : G) (h : H) :
    ((compactTrivialization A P I ε s φ).val g).val h =
      normPower K (A.coordinate (A.retract (I.borelPart g))) s *
        ((compactTrivialization A P I ε 0 φ).val g).val h := by
  change (inducingAction A P ε s (I.borelPart g)
    (φ.val (I.compactPart g))).val h = _ *
      (inducingAction A P ε 0 (I.borelPart g) (φ.val (I.compactPart g))).val h
  change ((deltaHalf A (I.borelPart g) *
      normPower K (A.coordinate (A.retract (I.borelPart g))) s) •
      (borelAction A P ε (I.borelPart g) (φ.val (I.compactPart g)))).val h =
    _ * ((deltaHalf A (I.borelPart g) *
      normPower K (A.coordinate (A.retract (I.borelPart g))) 0) •
      (borelAction A P ε (I.borelPart g) (φ.val (I.compactPart g)))).val h
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, normPower,
    zero_mul, Complex.exp_zero, mul_one]
  ring

theorem normPower_of_valuation_exponent
    (y : Kˣ) (e : ℤ)
    (hy : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (y : K)) =
      WithZero.exp e) (s : ℂ) :
    normPower K y s = r K s ^ (-e) := by
  have hq : 0 < (residueCardinality K : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := 𝓀[K]))
  simp only [normPower, localAbs, hy, WithZero.log_exp]
  rw [Real.log_rpow hq]
  unfold r
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem spherical_shell_integral_deformation
    (A : LocalBorelData (K := K) (G := G) T)
    (P : KPLocalStoneVonNeumann.Polarization T) (I : IwasawaData A)
    (μ : Measure K) (φ : compactPicture A P I .plus)
    (hcoord : ∀ n : ℕ, ∀ x ∈ negativeValuationShell K n,
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (valuation K (A.coordinate (A.retract (I.borelPart
          (A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G)))) : K)) =
          WithZero.exp (-2 * (n + 1 : ℕ) : ℤ))
    (hzero : ∀ n : ℕ,
      (∫ x in negativeValuationShell K n,
        ((compactTrivialization A P I .plus 0 φ).val
          (A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G))).val 1 ∂μ) =
        if 3 ∣ n + 1 then (haarMass K μ : ℂ) *
          (1 - (residueCardinality K : ℂ)⁻¹) *
          ((residueCardinality K : ℂ)⁻¹) ^ ((n + 1) / 3) else 0)
    (s : ℂ) (n : ℕ) :
    (∫ x in negativeValuationShell K n,
      ((compactTrivialization A P I .plus s φ).val
        (A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G))).val 1 ∂μ) =
      if 3 ∣ n + 1 then (haarMass K μ : ℂ) *
        (1 - (residueCardinality K : ℂ)⁻¹) * (t K s) ^ ((n + 1) / 3) else 0 := by
  have hm : MeasurableSet (negativeValuationShell K n) := by
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx0 : valuation K x ≠ 0 := by
      intro h
      have hh := hx
      simp [negativeValuationShell, h] at hh
    filter_upwards [(valuation K).locally_const hx0] with y hy
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K y) = _
    rw [hy]
    exact hx
  have hv : Set.EqOn (fun x : K =>
      ((compactTrivialization A P I .plus s φ).val
        (A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G))).val 1)
      (fun x : K => (r K s) ^ (2 * (n + 1)) *
        ((compactTrivialization A P I .plus 0 φ).val
          (A.liftedW⁻¹ * (A.upperRoot (Multiplicative.ofAdd x) : G))).val 1)
      (negativeValuationShell K n) := by
    intro x hx
    dsimp only
    rw [compact_coordinate_deformation K A P I .plus φ s _ 1,
      normPower_of_valuation_exponent K _ _ (hcoord n x hx) s]
    have he : -(-2 * (n + 1 : ℕ) : ℤ) = (2 * (n + 1) : ℕ) := by
      push_cast
      ring
    rw [he, zpow_natCast]
  rw [setIntegral_congr_fun hm hv, integral_const_mul, hzero]
  split_ifs with h
  · have hn : 2 * (n + 1) = 6 * ((n + 1) / 3) := by
      have := Nat.div_mul_cancel h
      omega
    rw [hn, pow_mul, t, mul_pow]
    ring
  · simp

theorem spherical_scalar_of_cubic_shell_integrals
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (φ : compactPicture S.borel P S.iwasawa .plus)
    (hφ : IsSphericalVector (LocalField F q) S.borel P S.iwasawa .plus φ)
    (hBall : ∀ s : ℂ, convergenceHalfPlane .plus s →
      (∫ x in ((valuation (LocalField F q)).integer : Set (LocalField F q)),
        ((compactTrivialization S.borel P S.iwasawa .plus s φ).val
          (S.borel.liftedW⁻¹ * (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val 1 ∂μ) =
        (haarMass (LocalField F q) μ : ℂ))
    (hShell : ∀ s : ℂ, convergenceHalfPlane .plus s → ∀ n : ℕ,
      (∫ x in negativeValuationShell (LocalField F q) n,
        ((compactTrivialization S.borel P S.iwasawa .plus s φ).val
          (S.borel.liftedW⁻¹ * (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val 1 ∂μ) =
        if 3 ∣ n + 1 then (haarMass (LocalField F q) μ : ℂ) *
          (1 - (residueCardinality (LocalField F q) : ℂ)⁻¹) * (t (LocalField F q) s) ^ ((n + 1) / 3) else 0) :
    ∀ s : ℂ, convergenceHalfPlane .plus s →
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ .plus s φ 1 1 = forwardFactor (LocalField F q) μ s := by
  intro s hs
  let integrand : (LocalField F q) → ℂ := fun x => ((compactTrivialization S.borel P S.iwasawa .plus s φ).val
    (S.borel.liftedW⁻¹ * (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q))).val 1
  have hi : Integrable integrand μ := by
    have hi := DedekindZetaZeroFree.KPRankOneActualShellCaller.integral_integrable_at_level
      F ζ hζ q S P μ hμ S.iwasawa.compact le_rfl .plus s hs
      ⟨φ, spherical_vector_mem_level (LocalField F q) S.borel P S.iwasawa .plus φ hφ⟩ (1 : ActualCover F ζ hζ q) (1 : actualTorus F ζ hζ q)
    simp only [sourceSign, id_eq, sourceParameter, if_pos rfl, kernelW, mul_one] at hi
    exact hi
  have hr : ‖t (LocalField F q) s‖ < 1 := by
    simpa using (convergence_iff_geometric (LocalField F q) .plus s).mp hs
  have he := integral_of_geometric_cubic_shells (LocalField F q) μ integrand (haarMass (LocalField F q) μ : ℂ)
    (residueCardinality (LocalField F q) : ℂ)⁻¹ (t (LocalField F q) s) hr hi (hBall s hs) (fun n => by
      rw [hShell s hs n]
      split_ifs <;> ring)
  change (∫ x, _ ∂μ) = _
  simp only [sourceSign, sourceParameter, if_pos rfl, kernelW, mul_one]
  change (∫ x, integrand x ∂μ) = _
  rw [he]
  unfold forwardFactor forwardFactorInRoot t
  ring

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Iwasawa.NegativeShellCoordinates
section







set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries

private theorem localAbs_injective (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (a b : Kˣ) (hab : localAbs K a = localAbs K b) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (a : K)) =
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (b : K)) := by
  have hq : 1 < (residueCardinality K : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
  have he : WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (a : K))) =
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (b : K))) := by
    exact_mod_cast (Real.rpow_right_inj (lt_trans zero_lt_one hq) (ne_of_gt hq)).mp hab
  have ha : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (a : K)) ≠ 0 := by simp
  have hb : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (b : K)) ≠ 0 := by simp
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb, he]

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

private theorem borel_coordinate_of_compact_factor
    (g : ActualCover F ζ hζ q) (b : S.borel.B)
    (k : S.iwasawa.compact.toOpenSubgroup)
    (hg : g = (b : ActualCover F ζ hζ q) * k) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)) : LocalField F q)) =
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (S.borel.coordinate (S.borel.retract b) : LocalField F q)) := by
  let c := (S.iwasawa.borelPart g)⁻¹ * b
  have hc : (c : ActualCover F ζ hζ q) =
      (S.iwasawa.compactPart g : ActualCover F ζ hζ q) * (k : ActualCover F ζ hζ q)⁻¹ := by
    have he := S.iwasawa.decomposition g
    have hh := hg.symm.trans he
    dsimp [c]
    exact eq_mul_inv_iff_mul_eq.mpr (by
      simpa only [mul_assoc, inv_mul_cancel_left] using
        congrArg (fun z : ActualCover F ζ hζ q => (S.iwasawa.borelPart g : ActualCover F ζ hζ q)⁻¹ * z) hh)
  have hmem : (c : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    rw [hc]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem (S.iwasawa.compactPart g).property
      (S.iwasawa.compact.toOpenSubgroup.inv_mem k.property)
  have hn := S.iwasawa.intersection_norm c hmem
  apply localAbs_injective
  have he : S.iwasawa.borelPart g * c = b := by dsimp [c]; group
  have hh := congrArg (fun d : S.borel.B => localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract d))) he
  simpa only [map_mul, localAbs_mul, hn, mul_one] using hh

theorem signed_bruhat_iwasawa_coordinate
    (hw : S.borel.liftedW ∈ S.iwasawa.compact.toOpenSubgroup)
    (hn : ∀ x : (valuation (LocalField F q)).integer,
      (S.borel.upperRoot (Multiplicative.ofAdd (x : LocalField F q)) : ActualCover F ζ hζ q) ∈
        S.iwasawa.compact.toOpenSubgroup)
    (v : (LocalField F q)ˣ)
    (hv : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ (valuation (LocalField F q)).integer) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (S.borel.coordinate (S.borel.retract
        (S.iwasawa.borelPart (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd (v : LocalField F q)) : ActualCover F ζ hζ q)))) : LocalField F q)) =
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) ((v⁻¹ ^ 2 : (LocalField F q)ˣ) : LocalField F q)) := by
  let B := S.openCell S.polarization
  let u : S.borel.B := S.borel.upperRoot (Multiplicative.ofAdd
    (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)))
  let b : S.borel.B := u * (S.borel.torus (B.rootTorus v))⁻¹ *
    (S.borel.torus (B.centralTorus (KPRankOneOpenCellKernel.kappa F ζ hζ q v 0)))⁻¹
  have hu : (u : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup :=
    hn ⟨_, (valuation (LocalField F q)).integer.neg_mem hv⟩
  let k : S.iwasawa.compact.toOpenSubgroup := ⟨S.borel.liftedW⁻¹ * u * S.borel.liftedW⁻¹,
    S.iwasawa.compact.toOpenSubgroup.mul_mem
      (S.iwasawa.compact.toOpenSubgroup.mul_mem (S.iwasawa.compact.toOpenSubgroup.inv_mem hw) hu)
      (S.iwasawa.compact.toOpenSubgroup.inv_mem hw)⟩
  have hb := KPRankOneOpenCellKernel.lifted_bruhat_identity F ζ hζ q v 0
  have hn0 : KPRankOneOpenCellKernel.nLift F ζ hζ q 0 = 1 := by
    simp only [KPRankOneOpenCellKernel.nLift, KPPGLLocalCover.N,
      KPStandardLocalRootLifts.N_zero, map_one]
  simp only [hn0, zero_add, mul_one] at hb
  rw [← B.weyl_eq, ← B.upper_eq, ← B.upper_eq, ← B.upper_eq, ← B.torus_eq, ← B.central_eq] at hb
  have he : S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd (v : LocalField F q)) : ActualCover F ζ hζ q) =
      (b : ActualCover F ζ hζ q) * k := by
    change _ = (b : ActualCover F ζ hζ q) *
      (S.borel.liftedW⁻¹ * (S.borel.upperRoot (Multiplicative.ofAdd
        (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) : ActualCover F ζ hζ q) * S.borel.liftedW⁻¹)
    rw [hb]
    have hi : (u : ActualCover F ζ hζ q) =
        (S.borel.upperRoot (Multiplicative.ofAdd
          ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) : ActualCover F ζ hζ q)⁻¹ := by
      change (S.borel.upperRoot (Multiplicative.ofAdd (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) : ActualCover F ζ hζ q) = _
      rw [← Subgroup.coe_inv, ← map_inv]
      rfl
    dsimp [b, k]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hi]
    group
  rw [borel_coordinate_of_compact_factor F ζ hζ q S _ b k he]
  dsimp [b, u]
  simp only [map_mul, map_inv, S.borel.retract_upperRoot, S.borel.retract_torus,
    map_one, B.coordinate_eq, B.central_coordinate, inv_one, one_mul, mul_one, inv_pow]
  congr 2

theorem negative_shell_iwasawa_coordinate
    (hw : S.borel.liftedW ∈ S.iwasawa.compact.toOpenSubgroup)
    (hn : ∀ x : (valuation (LocalField F q)).integer,
      (S.borel.upperRoot (Multiplicative.ofAdd (x : LocalField F q)) : ActualCover F ζ hζ q) ∈
        S.iwasawa.compact.toOpenSubgroup) :
    ∀ n : ℕ, ∀ x ∈
      KPExceptionalRaw.FiniteSource.GoodSphericalVector.negativeValuationShell
        (LocalField F q) n,
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
        (valuation (LocalField F q) (S.borel.coordinate (S.borel.retract
          (S.iwasawa.borelPart (S.borel.liftedW⁻¹ *
            (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q)))) : LocalField F q)) =
          WithZero.exp (-2 * (n + 1 : ℕ) : ℤ) := by
  intro n x hx
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) x) = WithZero.exp (n + 1 : ℤ) at hx
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  let v : (LocalField F q)ˣ := Units.mk0 x hx0
  have hv : ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ (valuation (LocalField F q)).integer := by
    change valuation (LocalField F q) (x⁻¹) ≤ 1
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.le_iff_le.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (x⁻¹)) ≤
        IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [map_inv₀, map_inv₀, hx, map_one, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    omega
  have he := signed_bruhat_iwasawa_coordinate F ζ hζ q S hw hn v hv
  dsimp [v] at he
  rw [he]
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (x⁻¹ ^ 2)) = _
  rw [map_pow, map_pow, map_inv₀, map_inv₀, hx, ← WithZero.exp_neg, ← WithZero.exp_nsmul]
  congr 1

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.NarrowModulusPrimePowers
section






noncomputable section

open scoped NumberField Classical
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.AbelianQuotient

theorem narrowModulus_support_iff
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ (narrowIdealModulus K m hm).finitePart.support ↔ m ≤ v.asIdeal := by
  rw [Finsupp.mem_support_iff, narrowIdealModulus_finitePart, Multiset.count_ne_zero,
    Ideal.mem_normalizedFactors_iff hm]
  exact ⟨fun h => h.2, fun h => ⟨v.isPrime, h⟩⟩

theorem mem_ideal_iff_narrow_primePowers
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (r : 𝓞 K) :
    r ∈ m ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      v ∈ (narrowIdealModulus K m hm).finitePart.support →
        r ∈ v.asIdeal ^ ((narrowIdealModulus K m hm).finitePart v) := by
  have hprime : ∀ P ∈ (normalizedFactors m).toFinset, Prime P := by
    intro P hP
    have hmem := Multiset.mem_toFinset.mp hP
    have hPne : P ≠ ⊥ := by
      intro h
      have hmle : m ≤ ⊥ := by
        rw [h] at hmem
        exact ((Ideal.mem_normalizedFactors_iff hm).mp hmem).2
      exact hm (le_bot_iff.mp hmle)
    exact Ideal.prime_of_isPrime hPne ((Ideal.mem_normalizedFactors_iff hm).mp hmem).1
  have hcop : ∀ᵉ (i ∈ (normalizedFactors m).toFinset) (j ∈ (normalizedFactors m).toFinset),
      i ≠ j → (fun P => P) i ≠ (fun P => P) j := fun _ _ _ _ hij => hij
  have hcount : (normalizedFactors m).prod =
      ∏ P ∈ (normalizedFactors m).toFinset,
        P ^ Multiset.count P (normalizedFactors m) :=
    Finset.prod_multiset_count (normalizedFactors m)
  have hinf :
      ∏ P ∈ (normalizedFactors m).toFinset,
        P ^ Multiset.count P (normalizedFactors m) =
      ((normalizedFactors m).toFinset.inf
        fun P => P ^ Multiset.count P (normalizedFactors m)) := by
    simpa using (IsDedekindDomain.inf_pow_eq_prod_of_prime
      (s := (normalizedFactors m).toFinset) (f := fun P => P)
      (e := fun P => Multiset.count P (normalizedFactors m)) hprime hcop).symm
  have hprod : m = (normalizedFactors m).toFinset.inf
      (fun P => P ^ Multiset.count P (normalizedFactors m)) :=
    (Ideal.prod_normalizedFactors_eq_self hm).symm.trans (hcount.trans hinf)
  have key : ∀ r : 𝓞 K, r ∈ m ↔ ∀ P ∈ (normalizedFactors m).toFinset,
      r ∈ P ^ Multiset.count P (normalizedFactors m) := by
    intro r
    conv_lhs => rw [hprod]
    rw [← Ideal.span_singleton_le_iff_mem (x := r), Finset.le_inf_iff]
    simp only [Ideal.span_singleton_le_iff_mem]
  constructor
  · intro hr v hv
    have hvmem : v.asIdeal ∈ (normalizedFactors m).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp (by
        simpa using Finsupp.mem_support_iff.mp hv))
    simpa [narrowIdealModulus_finitePart] using (key r).mp hr v.asIdeal hvmem
  · intro hr
    refine (key r).mpr fun P hP => ?_
    have hPmem : P ∈ normalizedFactors m := Multiset.mem_toFinset.mp hP
    have hv : (HeightOneSpectrum.ofPrime (hprime P hP)) ∈
        (narrowIdealModulus K m hm).finitePart.support := by
      rw [Finsupp.mem_support_iff, narrowIdealModulus_finitePart, Multiset.count_ne_zero]
      exact hPmem
    simpa [narrowIdealModulus_finitePart] using hr (HeightOneSpectrum.ofPrime (hprime P hP)) hv

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.NarrowRealPositivity
section






open scoped NumberField
open NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem narrowRayRealPositivity
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (y : K) :
    (∀ v, v ∈ (narrowIdealModulus K m hm).infinitePart →
      0 < v.1.embedding_of_isReal v.2 y) ↔
    (∀ φ : K →+* ℝ, 0 < φ y) := by
  classical
  constructor
  · intro h φ
    let ψ : K →+* ℂ := Complex.ofRealHom.comp φ
    have hψ : ComplexEmbedding.IsReal ψ := by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      simp [ψ, ComplexEmbedding.conjugate_coe_eq]
    have hw : (InfinitePlace.mk ψ).IsReal := InfinitePlace.isReal_mk_iff.mpr hψ
    have hpos := h ⟨InfinitePlace.mk ψ, hw⟩
      (by rw [narrowIdealModulus_infinitePart]; exact Finset.mem_univ _)
    have hemb : (InfinitePlace.mk ψ).embedding_of_isReal hw = φ := by
      ext x
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply,
        InfinitePlace.embedding_mk_eq_of_isReal hψ]
      rfl
    rwa [hemb] at hpos
  · intro h v _
    exact h (v.1.embedding_of_isReal v.2)

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.IntegralNarrowCongruence
section








noncomputable section

open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

theorem integralNarrowRayCongruence
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (a : 𝓞 K) (ha : (a : K) ≠ 0) :
    ClassFieldTheory.IsRayCongruent (narrowIdealModulus K m hm)
        (Units.mk0 (a : K) ha) ↔
      (a - 1 ∈ m ∧ ∀ φ : K →+* ℝ, 0 < φ (a : K)) := by
  rw [ClassFieldTheory.IsRayCongruent]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [mem_ideal_iff_narrow_primePowers K m hm (a - 1)]
      intro v hv
      have hn : 1 ≤ (narrowIdealModulus K m hm).finitePart v :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      exact (localIntegralRayCongruence K v _ hn a ha).mp (h.1 v hv)
    · exact (narrowRayRealPositivity K m hm (a : K)).mp (fun v hv => h.2 v hv)
  · rintro ⟨hmem, hpos⟩
    constructor
    · intro v hv
      have hn : 1 ≤ (narrowIdealModulus K m hm).finitePart v :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      exact (localIntegralRayCongruence K v _ hn a ha).mpr
        ((mem_ideal_iff_narrow_primePowers K m hm (a - 1)).mp hmem v hv)
    · exact (narrowRayRealPositivity K m hm (a : K)).mpr hpos

theorem narrowRayCongruent_valuation_le_one
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : Kˣ)
    (hx : ClassFieldTheory.IsRayCongruent (narrowIdealModulus K m hm) x) :
    ∀ v : HeightOneSpectrum (𝓞 K),
      v ∈ (narrowIdealModulus K m hm).finitePart.support →
        v.valuation K (x : K) ≤ 1 := by
  intro v hv
  exact valuation_le_one_of_localRayCongruence K v
    ((narrowIdealModulus K m hm).finitePart v) x (hx.1 v hv)

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.DenominatorIdealCoprimality
section






noncomputable section

open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

theorem rayDenominatorIdealCoprime
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : Kˣ)
    (hx : ClassFieldTheory.IsRayCongruent (narrowIdealModulus K m hm) x)
    (D : Ideal (𝓞 K))
    (hD : ∀ d : 𝓞 K, d ∈ D ↔ ∃ a : 𝓞 K, (a : K) = (d : K) * (x : K)) :
    D ⊔ m = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq]
  refine Ideal.coprime_of_no_prime_ge fun P hDP hmP hPprime => ?_
  have hPne : P ≠ ⊥ := fun h => hm (le_bot_iff.mp (h ▸ hmP))
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hPprime, hPne⟩
  have hv : v ∈ (narrowIdealModulus K m hm).finitePart.support := by
    rw [narrowModulus_support_iff K m hm v]
    exact hmP
  obtain ⟨n, d, hnd⟩ :=
    v.exists_primeCompl_mul_eq_of_integer (x : K)
      (narrowRayCongruent_valuation_le_one K m hm x hx v hv)
  exact d.property (hDP ((hD (d : 𝓞 K)).mpr ⟨n, by simpa [mul_comm] using hnd.symm⟩))

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralIdealClassOperations
section






noncomputable section

open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.AbelianQuotient

@[simp] theorem rayIdealClass_top
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    rayIdealClass K m hm ⊤ = some 1 := by
  rw [rayIdealClass_eq_some K m hm ⊤ top_ne_bot (by simp)]
  have heq : rayIdealClassRepresentative K m hm ⊤ top_ne_bot (by simp) = 1 := by
    apply Subtype.ext
    apply Units.ext
    simp [rayIdealClassRepresentative]
  rw [heq, map_one]

theorem rayIdealClass_mul
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (I J : Ideal (𝓞 K)) :
    rayIdealClass K m hm (I * J) =
      (rayIdealClass K m hm I).bind
        (fun a => (rayIdealClass K m hm J).map (fun b => a * b)) := by
  by_cases hI : I = ⊥ ∨ I ⊔ m ≠ ⊤
  · have hIJ : I * J = ⊥ ∨ I * J ⊔ m ≠ ⊤ := by
      rcases hI with hI | hI
      · simp [hI]
      · right
        intro h
        apply hI
        exact top_unique (h ▸ sup_le_sup_right Ideal.mul_le_left m)
    rw [rayIdealClass_eq_none K m hm (I * J) hIJ,
      rayIdealClass_eq_none K m hm I hI]
    rfl
  by_cases hJ : J = ⊥ ∨ J ⊔ m ≠ ⊤
  · have hIJ : I * J = ⊥ ∨ I * J ⊔ m ≠ ⊤ := by
      rcases hJ with hJ | hJ
      · simp [hJ]
      · right
        intro h
        apply hJ
        exact top_unique (h ▸ sup_le_sup_right Ideal.mul_le_right m)
    rw [rayIdealClass_eq_none K m hm (I * J) hIJ,
      rayIdealClass_eq_none K m hm J hJ]
    cases rayIdealClass K m hm I <;> rfl
  have hIn : I ≠ ⊥ := fun h => hI (Or.inl h)
  have hJn : J ≠ ⊥ := fun h => hJ (Or.inl h)
  have hIc : I ⊔ m = ⊤ := not_not.mp (fun h => hI (Or.inr h))
  have hJc : J ⊔ m = ⊤ := not_not.mp (fun h => hJ (Or.inr h))
  have hIJn : I * J ≠ ⊥ := by
    intro h
    exact (not_or.mpr ⟨hIn, hJn⟩) (Ideal.mul_eq_bot.mp h)
  have hIJc : I * J ⊔ m = ⊤ := by
    rw [Ideal.mul_sup_eq_of_coprime_left hIc, hJc]
  rw [rayIdealClass_eq_some K m hm I hIn hIc,
    rayIdealClass_eq_some K m hm J hJn hJc,
    rayIdealClass_eq_some K m hm (I * J) hIJn hIJc]
  simp only [Option.bind_some, Option.map_some]
  have heq : rayIdealClassRepresentative K m hm (I * J) hIJn hIJc =
      rayIdealClassRepresentative K m hm I hIn hIc *
        rayIdealClassRepresentative K m hm J hJn hJc := by
    apply Subtype.ext
    apply Units.ext
    simp [rayIdealClassRepresentative, FractionalIdeal.coeIdeal_mul]
  rw [heq, map_mul]

theorem rayIdealClass_span
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (α : 𝓞 K) (hα : α ≠ 0) (hcong : α - 1 ∈ m)
    (hpos : ∀ φ : K →+* ℝ, 0 < φ (α : K)) :
    rayIdealClass K m hm (Ideal.span {α}) = some 1 := by
  have hn : Ideal.span {α} ≠ ⊥ := fun h => hα (Ideal.span_singleton_eq_bot.mp h)
  have hc : Ideal.span {α} ⊔ m = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have ha : α ∈ Ideal.span {α} ⊔ m := Ideal.mem_sup_left (Ideal.subset_span (by simp))
    have hb : α - 1 ∈ Ideal.span {α} ⊔ m := Ideal.mem_sup_right hcong
    have hh := (Ideal.span {α} ⊔ m).sub_mem ha hb
    simpa using hh
  rw [rayIdealClass_eq_some K m hm (Ideal.span {α}) hn hc]
  apply congrArg some
  apply (QuotientGroup.eq_one_iff _).mpr
  change rayIdealFractionalIdeal K (Ideal.span {α}) hn ∈
    ClassFieldTheory.rayPrincipalIdealSubgroup (narrowIdealModulus K m hm)
  apply Subgroup.subset_closure
  have hαK : (α : K) ≠ 0 := by
    exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα
  refine ⟨Units.mk0 (α : K) hαK,
    (integralNarrowRayCongruence K m hm α hαK).mpr ⟨hcong, hpos⟩, ?_⟩
  apply Units.ext
  simp [coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton]

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PositivePrimeProducts
section






noncomputable section

open scoped NumberField Classical
open IsDedekindDomain UniqueFactorizationMonoid

namespace DedekindZetaZeroFree.AbelianQuotient

private lemma ideal_pow_ne_bot {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    {P : Ideal R} (hP : P ≠ ⊥) (n : ℕ) : P ^ n ≠ ⊥ := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact fun h => bot_ne_top h.symm
  | succ n ih => rw [pow_succ]; exact fun h => (Ideal.mul_eq_bot.mp h).elim ih hP

private lemma prime_coprime_modulus
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ (narrowIdealModulus K m hm).finitePart.support) :
    v.asIdeal ⊔ m = ⊤ := by
  have hnot : ¬ m ≤ v.asIdeal := by
    intro hle
    apply hv
    apply Finsupp.mem_support_iff.mpr
    rw [narrowIdealModulus_finitePart]
    exact Multiset.count_ne_zero.mpr
      ((Ideal.mem_normalizedFactors_iff hm).mpr ⟨v.isPrime, hle⟩)
  by_contra hne
  have heq := v.isMaximal.eq_of_le hne le_sup_left
  exact hnot (heq ▸ le_sup_right)

private lemma rayIdealClass_pow
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (P : Ideal (𝓞 K)) (c : RayIdealClass K m hm)
    (hc : rayIdealClass K m hm P = some c) (n : ℕ) :
    rayIdealClass K m hm (P ^ n) = some (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top]; exact rayIdealClass_top K m hm
  | succ n ih =>
      rw [pow_succ, pow_succ, rayIdealClass_mul K m hm (P ^ n) P, ih, hc]
      simp

private lemma rayIdealClass_prod
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    {ι : Type*} (s : Finset ι) (P : ι → Ideal (𝓞 K))
    (c : ι → RayIdealClass K m hm)
    (hne : ∀ i ∈ s, P i ≠ ⊥)
    (hcop : ∀ i ∈ s, P i ⊔ m = ⊤)
    (hcl : ∀ i ∈ s, rayIdealClass K m hm (P i) = some (c i)) :
    (∏ i ∈ s, P i) ≠ ⊥ ∧ (∏ i ∈ s, P i) ⊔ m = ⊤ ∧
      rayIdealClass K m hm (∏ i ∈ s, P i) = some (∏ i ∈ s, c i) := by
  have key : ∀ s : Finset ι,
      (∀ i ∈ s, P i ≠ ⊥) → (∀ i ∈ s, P i ⊔ m = ⊤) →
      (∀ i ∈ s, rayIdealClass K m hm (P i) = some (c i)) →
      (∏ i ∈ s, P i) ≠ ⊥ ∧ (∏ i ∈ s, P i) ⊔ m = ⊤ ∧
        rayIdealClass K m hm (∏ i ∈ s, P i) = some (∏ i ∈ s, c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _ _ _
        simp [Finset.prod_empty, Ideal.one_eq_top, rayIdealClass_top K m hm]
    | insert v s hv ih =>
        intro hne hcop hcl
        rw [Finset.prod_insert hv, Finset.prod_insert hv]
        obtain ⟨ihne, ihcop, ihcl⟩ :=
          ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))
            (fun i hi => hcop i (Finset.mem_insert_of_mem hi))
            (fun i hi => hcl i (Finset.mem_insert_of_mem hi))
        have hvne : P v ≠ ⊥ := hne v (Finset.mem_insert_self v s)
        have hvcop : P v ⊔ m = ⊤ := hcop v (Finset.mem_insert_self v s)
        have hvcl : rayIdealClass K m hm (P v) = some (c v) := hcl v (Finset.mem_insert_self v s)
        refine ⟨?_, ?_, ?_⟩
        · intro h
          rcases Ideal.mul_eq_bot.mp h with h' | h'
          · exact hvne h'
          · exact ihne h'
        · rw [← Ideal.isCoprime_iff_sup_eq] at hvcop ihcop ⊢
          exact hvcop.mul_left ihcop
        · rw [rayIdealClass_mul K m hm (P v) (∏ i ∈ s, P i), hvcl, ihcl]
          simp
  exact key s hne hcop hcl

theorem rayPositivePrimeProduct
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    let μ := narrowIdealModulus K m hm
    let V := {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) //
      v ∉ μ.finitePart.support}
    ∀ (s : Finset V) (e : V → ℕ),
      let a : Ideal (𝓞 K) := ∏ v ∈ s, v.val.asIdeal ^ e v
      a ≠ ⊥ ∧ a ⊔ m = ⊤ ∧
        rayIdealClass K m hm a =
          some (∏ v ∈ s,
            (ClassFieldTheory.rayClassOfFinitePrime μ v.val v.property) ^ e v) := by
  dsimp only
  intro s e
  exact rayIdealClass_prod K m hm s (fun v : {v : HeightOneSpectrum (𝓞 K) //
      v ∉ (narrowIdealModulus K m hm).finitePart.support} => v.val.asIdeal ^ e v)
    (fun v => (ClassFieldTheory.rayClassOfFinitePrime (narrowIdealModulus K m hm)
      v.val v.property) ^ e v)
    (fun v _ => ideal_pow_ne_bot v.val.ne_bot (e v))
    (fun v _ => Ideal.isCoprime_iff_sup_eq.mp
      (Ideal.isCoprime_iff_sup_eq.mpr (prime_coprime_modulus K m hm v.val v.property)).pow_left)
    (fun v _ => rayIdealClass_pow K m hm v.val
      (ClassFieldTheory.rayClassOfFinitePrime (narrowIdealModulus K m hm) v.val v.property)
      (rayIdealClass_of_finitePrime K m hm v.val v.property) (e v))

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.LogarithmicCuspShapesAndTorusActions
section







noncomputable section

open scoped Classical nonZeroDivisors

open Module

namespace DedekindZetaZeroFree

namespace KPCuspLogShape

abbrev dimension (F : Type*) [Field F] [NumberField F] :=
  NumberField.InfinitePlace.nrComplexPlaces F

end KPCuspLogShape

end DedekindZetaZeroFree

end

section

noncomputable section
open scoped Classical nonZeroDivisors
open Module

namespace DedekindZetaZeroFree
namespace KPCuspLogShape

def sumCoordinates (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun b := ∑ i, b i
  map_add' b c := by simp [Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.mul_sum]

def hyperplane (d : ℕ) : Submodule ℝ (Fin d → ℝ) :=
  (sumCoordinates d).ker

def logRatio (F : Type*) [Field F] [NumberField F] (E : Subgroup Fˣ) :
    Additive E →+ (Fin (dimension F) → ℝ) where
  toFun u := fun i => Real.log ((KPCusp.complexPlace F i) ((u.toMul : Fˣ) : F))
  map_zero' := by ext i; simp
  map_add' u v := by
    ext i
    simp only [toMul_add, Subgroup.coe_mul, Units.val_mul, map_mul, Pi.add_apply]
    exact Real.log_mul ((map_ne_zero _).mpr (Units.ne_zero _))
      ((map_ne_zero _).mpr (Units.ne_zero _))

def meanHeight (d : ℕ) (z : KPArch.Space d) : ℝ :=
  (∑ i, (z i).2) / (d : ℝ)

def shapeCoordinates (d : ℕ) (z : KPArch.Space d) : Fin d → ℝ :=
  fun i => (z i).2 - meanHeight d z

def ratioAction (F : Type*) [Field F] [NumberField F] (E : Subgroup Fˣ)
    (u : E) (z : KPArch.Space (dimension F)) : KPArch.Space (dimension F) :=
  fun i => ((KPCusp.complexPlace F i).embedding ((u : Fˣ) : F) * (z i).1,
    (z i).2 + logRatio F E (Additive.ofMul u) i)

theorem logRatio_mem_hyperplane
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : Additive E) :
    logRatio F E u ∈ hyperplane (dimension F) := by
  rw [hyperplane, LinearMap.mem_ker]
  show ∑ i : Fin (dimension F),
    Real.log ((KPCusp.complexPlace F i) ((u.toMul : Fˣ) : F)) = 0
  obtain ⟨x, hx⟩ := hE (u.toMul).property
  have hxu : ((x : NumberField.RingOfIntegers F) : F) = ((u.toMul : Fˣ) : F) := by
    have h := congrArg (fun w : Fˣ => (w : F)) hx
    rw [Units.coe_map] at h
    simpa using h
  have hprod := NumberField.Units.sum_mult_mul_log x
  rw [NumberField.InfinitePlace.sum_eq_sum_add_sum] at hprod
  haveI : IsEmpty {w : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal w} :=
    Fintype.card_eq_zero_iff.mp hF
  have hreal : (∑ w : {w : NumberField.InfinitePlace F //
        NumberField.InfinitePlace.IsReal w},
      w.1.mult * Real.log (w.1 (algebraMap (NumberField.RingOfIntegers F) F
        (x : NumberField.RingOfIntegers F)))) = 0 := by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  rw [hreal, zero_add] at hprod
  have h1 : 2 * (∑ w : {w : NumberField.InfinitePlace F //
        NumberField.InfinitePlace.IsComplex w},
        Real.log (w.1 (algebraMap (NumberField.RingOfIntegers F) F
          (x : NumberField.RingOfIntegers F))))
      = ∑ w : {w : NumberField.InfinitePlace F //
          NumberField.InfinitePlace.IsComplex w},
          w.1.mult * Real.log (w.1 (algebraMap (NumberField.RingOfIntegers F) F
            (x : NumberField.RingOfIntegers F))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [NumberField.InfinitePlace.IsComplex.mult_eq_two w.property]
    norm_num
  have h2 : (∑ w : {w : NumberField.InfinitePlace F //
        NumberField.InfinitePlace.IsComplex w},
        Real.log (w.1 (algebraMap (NumberField.RingOfIntegers F) F
          (x : NumberField.RingOfIntegers F))))
      = ∑ i : Fin (dimension F),
          Real.log ((KPCusp.complexPlace F i) ((u.toMul : Fˣ) : F)) := by
    rw [← Equiv.sum_comp (Fintype.equivFin {w : NumberField.InfinitePlace F //
        NumberField.InfinitePlace.IsComplex w}).symm
        (fun w => Real.log (w.1 (algebraMap (NumberField.RingOfIntegers F) F
          (x : NumberField.RingOfIntegers F))))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, hxu]
    rfl
  have h2' : 2 * (∑ i : Fin (dimension F),
      Real.log ((KPCusp.complexPlace F i) ((u.toMul : Fˣ) : F))) = 0 := by
    rw [← h2, h1]
    exact hprod
  rcases mul_eq_zero.mp h2' with h | h
  · exact absurd h (by norm_num)
  · exact h

def logarithm (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) :
    Additive E →+ hyperplane (dimension F) :=
  (logRatio F E).codRestrict (hyperplane (dimension F)).toAddSubgroup
    (logRatio_mem_hyperplane F hF E hE)

def logLattice (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) :
    Submodule ℤ (hyperplane (dimension F)) :=
  (logarithm F hF E hE).range.toIntSubmodule

def horizontalLattice (F : Type*) [Field F] [NumberField F] (L : AddSubgroup F) :
    AddSubgroup (NumberField.mixedEmbedding.mixedSpace F) :=
  L.map (NumberField.mixedEmbedding F).toAddMonoidHom

theorem sum_logRatio_eq_zero (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) (u : E) :
    ∑ i : Fin (dimension F), logRatio F E (Additive.ofMul u) i = 0 := by
  have h := logRatio_mem_hyperplane F hF E hE (Additive.ofMul u)
  rw [hyperplane, LinearMap.mem_ker] at h
  simpa [sumCoordinates] using h

theorem meanHeight_ratioAction (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (z : KPArch.Space (dimension F)) :
    meanHeight (dimension F) (ratioAction F E u z) = meanHeight (dimension F) z := by
  unfold meanHeight ratioAction
  simp only [Finset.sum_add_distrib]
  rw [sum_logRatio_eq_zero F hF E hE u, add_zero]

theorem shapeCoordinates_ratioAction (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (hu : logarithm F hF E hE (Additive.ofMul u) = 0)
    (z : KPArch.Space (dimension F)) :
    shapeCoordinates (dimension F) (ratioAction F E u z) =
      shapeCoordinates (dimension F) z := by
  have hlog : logRatio F E (Additive.ofMul u) = 0 := by
    have := congrArg (fun w : hyperplane (dimension F) => (w : Fin (dimension F) → ℝ)) hu
    simpa [logarithm, LinearMap.codRestrict_apply] using this
  funext i
  unfold shapeCoordinates
  rw [meanHeight_ratioAction F hF E hE u z]
  simp [ratioAction, hlog]

theorem finite_logarithm_ker (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F) :
    Finite (logarithm F hF E hE).ker := by
  let f := Units.map (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom
  let T := (NumberField.Units.torsion F).map f
  letI : Finite T := Finite.of_equiv (NumberField.Units.torsion F)
    ((NumberField.Units.torsion F).equivMapOfInjective f
      (Units.map_injective NumberField.RingOfIntegers.coe_injective)).toEquiv
  have hmem (u : (logarithm F hF E hE).ker) :
      ((u.val.toMul : E) : Fˣ) ∈ T := by
    obtain ⟨x, hx⟩ := hE u.val.toMul.property
    refine Subgroup.mem_map.mpr ⟨x, ?_, hx⟩
    apply (NumberField.Units.mem_torsion F).mpr
    intro w
    haveI : IsEmpty {v : NumberField.InfinitePlace F // v.IsReal} :=
      Fintype.card_eq_zero_iff.mp hF
    have hw : w.IsComplex := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
      (fun h => isEmptyElim (⟨w, h⟩ : {v : NumberField.InfinitePlace F // v.IsReal}))
    let i := Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex} ⟨w, hw⟩
    have hplace : KPCusp.complexPlace F i = w := by
      exact congrArg Subtype.val ((Fintype.equivFin
        {v : NumberField.InfinitePlace F // v.IsComplex}).symm_apply_apply ⟨w, hw⟩)
    have hlog : Real.log (w (((u.val.toMul : E) : Fˣ) : F)) = 0 := by
      have h := congrArg (fun b : hyperplane (dimension F) => (b : Fin (dimension F) → ℝ) i)
        u.property
      simpa [logarithm, logRatio, hplace] using h
    have hx' : algebraMap (NumberField.RingOfIntegers F) F
        (x : NumberField.RingOfIntegers F) = (((u.val.toMul : E) : Fˣ) : F) := by
      exact congrArg (fun v : Fˣ => (v : F)) hx
    rw [hx']
    exact Real.eq_one_of_pos_of_log_eq_zero
      (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero _)) hlog
  exact Finite.of_injective (fun u : (logarithm F hF E hE).ker =>
    (⟨((u.val.toMul : E) : Fˣ), hmem u⟩ : T)) (by
      intro u v huv
      have hb : ((u.val.toMul : E) : Fˣ) = ((v.val.toMul : E) : Fˣ) :=
        congrArg (fun t : T => (t : Fˣ)) huv
      have he : u.val.toMul = v.val.toMul := Subtype.ext hb
      exact Subtype.ext (congrArg Additive.ofMul he))

theorem finrank_hyperplane (d : ℕ) (hd : 0 < d) :
    finrank ℝ (hyperplane d) = d - 1 := by
  have hn : sumCoordinates d ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (fun _ => (1 : ℝ))
    have he' : (d : ℝ) = 0 := by simpa [sumCoordinates] using he
    exact (Nat.cast_ne_zero.mpr hd.ne') he'
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change finrank ℝ (sumCoordinates d).ker = d - 1
  omega

theorem dimension_pos (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) : 0 < dimension F := by
  have hc := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have hp := Fintype.card_pos (α := NumberField.InfinitePlace F)
  rw [hc, hF, zero_add] at hp
  exact hp

theorem shapeCoordinates_mem_hyperplane (d : ℕ) (hd : d ≠ 0)
    (z : KPArch.Space d) : shapeCoordinates d z ∈ hyperplane d := by
  rw [hyperplane, LinearMap.mem_ker]
  change ∑ i, ((z i).2 - meanHeight d z) = 0
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, meanHeight]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd), sub_self]

theorem shapeCoordinates_ratioAction_add (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (z : KPArch.Space (dimension F)) :
    shapeCoordinates (dimension F) (ratioAction F E u z) =
      shapeCoordinates (dimension F) z + logRatio F E (Additive.ofMul u) := by
  funext i
  simp only [shapeCoordinates, meanHeight_ratioAction F hF E hE u z, ratioAction,
    Pi.add_apply]
  ring

theorem compact_quotient_of_isZLattice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] : CompactSpace (V ⧸ L.toAddSubgroup) := by
  apply isCompact_univ_iff.mp
  have h := IsZLattice.isCompact_range_of_periodic L
    (QuotientAddGroup.mk : V → V ⧸ L.toAddSubgroup) QuotientAddGroup.continuous_mk ?_
  · simpa only [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] using h
  · intro z w hw
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero]

theorem parallelotope_cover_of_isZLattice (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    [DiscreteTopology (logLattice F hF E hE)] [IsZLattice ℝ (logLattice F hF E hE)] :
    ∃ B : Basis (Fin (dimension F - 1)) ℝ (hyperplane (dimension F)),
      Submodule.span ℤ (Set.range B) = logLattice F hF E hE ∧
      IsCompact (parallelepiped B) ∧
      (∀ b : hyperplane (dimension F), ∃ u : E,
        b - logarithm F hF E hE (Additive.ofMul u) ∈ parallelepiped B) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ b ∈ parallelepiped B, ∀ i : Fin (dimension F),
          |(b : Fin (dimension F) → ℝ) i| ≤ C) ∧
        (∀ z : KPArch.Space (dimension F), ∃ u : E,
          ∃ b : hyperplane (dimension F), b ∈ parallelepiped B ∧
            (b : Fin (dimension F) → ℝ) = shapeCoordinates (dimension F)
              (ratioAction F E u z)) := by
  let L := logLattice F hF E hE
  haveI := ZLattice.module_finite ℝ L
  haveI := ZLattice.module_free ℝ L
  have hr : finrank ℤ L = dimension F - 1 := by
    rw [ZLattice.rank ℝ L, finrank_hyperplane _ (dimension_pos F hF)]
  let b := Module.finBasisOfFinrankEq ℤ L hr
  let B := b.ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (Set.range B) = L := b.ofZLatticeBasis_span ℝ
  have hcompact : IsCompact (parallelepiped B) := by
    exact B.coe_parallelepiped ▸ B.parallelepiped.isCompact
  have hcover (v : hyperplane (dimension F)) :
      ∃ u : E, v - logarithm F hF E hE (Additive.ofMul u) ∈ parallelepiped B := by
    have hm : (ZSpan.floor B v : hyperplane (dimension F)) ∈ L := by
      rw [← hspan]
      exact (ZSpan.floor B v).property
    obtain ⟨u, hu⟩ := hm
    refine ⟨u.toMul, ?_⟩
    change v - logarithm F hF E hE u ∈ parallelepiped B
    rw [hu]
    exact ZSpan.fundamentalDomain_subset_parallelepiped B
      (ZSpan.fract_mem_fundamentalDomain B v)
  refine ⟨B, hspan, hcompact, hcover, ?_⟩
  obtain ⟨r, hr⟩ := hcompact.isBounded.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, ?_, ?_⟩
  · intro v hv i
    have hn : ‖v‖ ≤ r := by simpa using hr hv
    have hcoord : |(v : Fin (dimension F) → ℝ) i| ≤ ‖v‖ := by
      simpa using norm_le_pi_norm (v : Fin (dimension F) → ℝ) i
    exact hcoord.trans (hn.trans (le_max_left _ _))
  · intro z
    let v : hyperplane (dimension F) := ⟨shapeCoordinates (dimension F) z,
      shapeCoordinates_mem_hyperplane _ (dimension_pos F hF).ne' z⟩
    obtain ⟨u, hu⟩ := hcover v
    refine ⟨u⁻¹, v - logarithm F hF E hE (Additive.ofMul u), hu, ?_⟩
    rw [shapeCoordinates_ratioAction_add F hF E hE]
    change shapeCoordinates (dimension F) z - logRatio F E (Additive.ofMul u) =
      shapeCoordinates (dimension F) z + logRatio F E (Additive.ofMul u⁻¹)
    have hi : Additive.ofMul u⁻¹ = -Additive.ofMul u := rfl
    rw [hi, map_neg, sub_eq_add_neg]

open NumberField.Units.dirichletUnitTheorem

variable (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)

private def placeIndex (w : NumberField.InfinitePlace F) : Fin (dimension F) :=
  Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex} ⟨w, by
    haveI : IsEmpty {v : NumberField.InfinitePlace F // v.IsReal} :=
      Fintype.card_eq_zero_iff.mp hF
    exact NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
      (fun h => isEmptyElim (⟨w,h⟩ : {v : NumberField.InfinitePlace F // v.IsReal}))⟩

private lemma placeIndex_complexPlace (i : Fin (dimension F)) :
    placeIndex F hF (KPCusp.complexPlace F i) = i := by
  unfold placeIndex KPCusp.complexPlace
  simp

private lemma complexPlace_placeIndex (w : NumberField.InfinitePlace F) :
    KPCusp.complexPlace F (placeIndex F hF w) = w := by
  unfold placeIndex KPCusp.complexPlace
  simp

private def toDirichlet : hyperplane (dimension F) →ₗ[ℝ] logSpace F where
  toFun b w := 2 * (b : Fin (dimension F) → ℝ) (placeIndex F hF w)
  map_add' b c := by ext w; simp [mul_add]
  map_smul' a b := by ext w; simp; ring

private lemma toDirichlet_injective : Function.Injective (toDirichlet F hF) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro b hb
  apply Subtype.ext
  funext i
  have hz : ∑ j, (b : Fin (dimension F) → ℝ) j = 0 := b.property
  by_cases hw : KPCusp.complexPlace F i = w₀
  · have ho : ∀ j, j ≠ i → (b : Fin (dimension F) → ℝ) j = 0 := by
      intro j hj
      have hwj : KPCusp.complexPlace F j ≠ w₀ := by
        intro he
        have he' : j = i := by
          simpa only [placeIndex_complexPlace] using congrArg (placeIndex F hF) (he.trans hw.symm)
        exact hj he'
      have h := congrFun hb ⟨KPCusp.complexPlace F j, hwj⟩
      change 2 * (b : Fin (dimension F) → ℝ) (placeIndex F hF (KPCusp.complexPlace F j)) = 0 at h
      rw [placeIndex_complexPlace] at h
      linarith
    rw [Finset.sum_eq_single i] at hz
    · exact hz
    · intro j _ hj
      exact ho j hj
    · simp
  · have h := congrFun hb ⟨KPCusp.complexPlace F i, hw⟩
    change 2 * (b : Fin (dimension F) → ℝ) (placeIndex F hF (KPCusp.complexPlace F i)) = 0 at h
    rw [placeIndex_complexPlace] at h
    change (b : Fin (dimension F) → ℝ) i = 0
    linarith

private lemma toDirichlet_bijective : Function.Bijective (toDirichlet F hF) := by
  have hr : finrank ℝ (hyperplane (dimension F)) = finrank ℝ (logSpace F) := by
    rw [finrank_hyperplane _ (dimension_pos F hF), NumberField.Units.finrank_eq_rank]
    simp [NumberField.Units.rank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hF, dimension]
  exact ⟨toDirichlet_injective F hF,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp
      (toDirichlet_injective F hF)⟩

private lemma toDirichlet_logarithm (E : Subgroup Fˣ)
    (hE : E ≤ KPCuspArithmetic.rationalUnits F) (u : Additive E)
    (x : (NumberField.RingOfIntegers F)ˣ)
    (hx : Units.map (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom x =
      (u.toMul : Fˣ)) :
    toDirichlet F hF (logarithm F hF E hE u) =
      NumberField.Units.logEmbedding F (Additive.ofMul x) := by
  ext w
  have hw : w.val.IsComplex := by
    haveI : IsEmpty {v : NumberField.InfinitePlace F // v.IsReal} :=
      Fintype.card_eq_zero_iff.mp hF
    exact NumberField.InfinitePlace.not_isReal_iff_isComplex.mp
      (fun h => isEmptyElim (⟨w.val,h⟩ : {v : NumberField.InfinitePlace F // v.IsReal}))
  have hx' := congrArg (fun v : Fˣ => (v : F)) hx
  simp only [Units.coe_map] at hx'
  simp [toDirichlet, logarithm, logRatio, complexPlace_placeIndex,
    NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
    NumberField.InfinitePlace.IsComplex.mult_eq_two hw]
  have hx'' : ((x : NumberField.RingOfIntegers F) : F) = ((u.toMul : Fˣ) : F) := by
    simpa using hx'
  rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, hx'']

private lemma toDirichlet_mem_unitLattice (E : Subgroup Fˣ)
    (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (b : logLattice F hF E hE) : toDirichlet F hF b ∈ NumberField.Units.unitLattice F := by
  obtain ⟨u, hu⟩ := b.property
  obtain ⟨x, hx⟩ := hE u.toMul.property
  rw [← hu, toDirichlet_logarithm F hF E hE u x hx]
  exact ⟨Additive.ofMul x, Submodule.mem_top, rfl⟩

theorem logarithm_discrete (E : Subgroup Fˣ)
    (hE : E ≤ KPCuspArithmetic.rationalUnits F) :
    DiscreteTopology (logLattice F hF E hE) := by
  let f : logLattice F hF E hE → NumberField.Units.unitLattice F :=
    fun b => ⟨toDirichlet F hF b, toDirichlet_mem_unitLattice F hF E hE b⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
    ((toDirichlet F hF).continuous_of_finiteDimensional.comp continuous_subtype_val |>.subtype_mk _)
    (by intro a b h; apply Subtype.ext; exact toDirichlet_injective F hF (congrArg Subtype.val h))

theorem logarithm_span_top (E : Subgroup Fˣ)
    (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (hindex : (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex) :
    Submodule.span ℝ (logLattice F hF E hE : Set (hyperplane (dimension F))) = ⊤ := by
  let L := logLattice F hF E hE
  let P := Submodule.span ℝ (toDirichlet F hF '' (L : Set (hyperplane (dimension F))))
  have hle : NumberField.Units.unitLattice F ≤ P.restrictScalars ℤ := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := hb
    let f := Units.map (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom
    let xu : KPCuspArithmetic.rationalUnits F := ⟨f x.toMul, ⟨x.toMul, rfl⟩⟩
    letI := hindex
    obtain ⟨n, hn, _, hpow⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero
        (H := E.subgroupOf (KPCuspArithmetic.rationalUnits F))
        Subgroup.FiniteIndex.index_ne_zero xu
    let u : E := ⟨(xu : Fˣ) ^ n, hpow⟩
    have hu : f (x.toMul ^ n) = (u : Fˣ) := by simp [u, xu, map_pow]
    have hlog : toDirichlet F hF (logarithm F hF E hE (Additive.ofMul u)) =
        n • NumberField.Units.logEmbedding F x := by
      rw [toDirichlet_logarithm F hF E hE (Additive.ofMul u) (x.toMul ^ n) hu]
      change NumberField.Units.logEmbedding F (n • x) = _
      exact map_nsmul _ _ _
    have hm : n • NumberField.Units.logEmbedding F x ∈ P := by
      rw [← hlog]
      apply Submodule.subset_span
      exact ⟨logarithm F hF E hE (Additive.ofMul u), ⟨Additive.ofMul u, rfl⟩, rfl⟩
    have hm' : (n : ℝ) • NumberField.Units.logEmbedding F x ∈ P := by
      simpa only [Nat.cast_smul_eq_nsmul] using hm
    have hs := P.smul_mem (n : ℝ)⁻¹ hm'
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul] at hs
    exact hs
  have ht : P = ⊤ := by
    apply top_unique
    rw [← NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top F]
    exact Submodule.span_le.mpr hle
  let e := LinearEquiv.ofBijective (toDirichlet F hF) (toDirichlet_bijective F hF)
  apply (Submodule.map_injective_of_injective e.injective)
  rw [Submodule.map_top, LinearEquiv.range]
  change Submodule.map (toDirichlet F hF) (Submodule.span ℝ (L : Set _)) = ⊤
  rw [Submodule.map_span]
  exact ht

 theorem upper_action_snd (A : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hA : A 1 0 = 0) (u : ℂ) (hu : u ≠ 0) (hr : A 0 0 = u * A 1 1)
    (z : KPArch.H3) : (KPArch.action A z).2 = z.2 + Real.log ‖u‖ := by
  have hd : A 1 1 ≠ 0 := by
    intro hz
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, hA, hz])
  have he : ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det‖ * KPArch.height z /
      KPArch.actionDenominator A z = ‖u‖ * KPArch.height z := by
    simp only [Matrix.det_fin_two, hA, zero_mul, sub_zero, hr, norm_mul,
      KPArch.actionDenominator, norm_zero, mul_zero, zero_add, zero_pow, add_zero]
    field_simp
    <;> ring
  change Real.log _ = _
  rw [he]
  simp [KPArch.height, Real.log_mul (norm_ne_zero_iff.mpr hu) (Real.exp_ne_zero _), add_comm]
theorem actual_upper_height_shape (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (u : E) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hr : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = ((u : Fˣ) : F) *
      (A : Matrix (Fin 2) (Fin 2) F) 1 1)
    (z : KPArch.Space (dimension F)) :
    let Az := KPArch.productAction (dimension F)
      (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A) z
    meanHeight (dimension F) Az = meanHeight (dimension F) z ∧
    shapeCoordinates (dimension F) Az = shapeCoordinates (dimension F) z +
      logRatio F E (Additive.ofMul u) := by
  dsimp only
  have hs (i : Fin (dimension F)) :
      (KPArch.productAction (dimension F)
        (fun j => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F j).embedding A) z i).2 =
      (z i).2 + logRatio F E (Additive.ofMul u) i := by
    let v := KPCusp.complexPlace F i
    have hzero : (Matrix.GeneralLinearGroup.map v.embedding A) 1 0 = 0 := by
      change v.embedding ((A : Matrix (Fin 2) (Fin 2) F) 1 0) = 0
      rw [hA, map_zero]
    have hratio : (Matrix.GeneralLinearGroup.map v.embedding A) 0 0 =
        v.embedding ((u : Fˣ) : F) * (Matrix.GeneralLinearGroup.map v.embedding A) 1 1 := by
      change v.embedding ((A : Matrix (Fin 2) (Fin 2) F) 0 0) = _
      rw [hr, map_mul]
      rfl
    have hh := upper_action_snd (Matrix.GeneralLinearGroup.map v.embedding A) hzero
      (v.embedding ((u : Fˣ) : F)) ((map_ne_zero _).mpr (Units.ne_zero _)) hratio (z i)
    change (KPArch.action (Matrix.GeneralLinearGroup.map v.embedding A) (z i)).2 =
      (z i).2 + Real.log (v ((u : Fˣ) : F))
    simpa only [NumberField.InfinitePlace.norm_embedding_eq] using hh
  have hm : meanHeight (dimension F) (KPArch.productAction (dimension F)
        (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A) z) =
      meanHeight (dimension F) z := by
    unfold meanHeight
    simp_rw [hs]
    rw [Finset.sum_add_distrib, sum_logRatio_eq_zero F hF E hE, add_zero]
  refine ⟨hm, ?_⟩
  funext i
  simp only [shapeCoordinates, hm, Pi.add_apply, hs]
  ring

section TorusAction
variable (F : Type*) [Field F] [NumberField F] (L : AddSubgroup F) (E : Subgroup Fˣ)
variable (hinv : ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L)
private def torusMul (u : E) :
    (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) →+
      (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) :=
  QuotientAddGroup.map (horizontalLattice F L) (horizontalLattice F L)
    (AddMonoidHom.mulLeft (NumberField.mixedEmbedding F ((u : Fˣ) : F))) (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨((u : Fˣ) : F) * a, hinv u a ha,
        (NumberField.mixedEmbedding F).map_mul _ _⟩)
private theorem torusMul_mk (u : E) (x : NumberField.mixedEmbedding.mixedSpace F) :
    torusMul F L E hinv u (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (NumberField.mixedEmbedding F ((u : Fˣ) : F) * x) := rfl
private theorem torusMul_one : torusMul F L E hinv 1 = AddMonoidHom.id _ := by
  ext x
  simp [torusMul_mk]
private theorem torusMul_mul (u v : E) : torusMul F L E hinv (u * v) =
    (torusMul F L E hinv u).comp (torusMul F L E hinv v) := by
  ext x
  simp [torusMul_mk, mul_assoc]
private def torusAut (u : E) :
    AddAut (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) where
  toFun := torusMul F L E hinv u
  invFun := torusMul F L E hinv u⁻¹
  left_inv x := by
    change ((torusMul F L E hinv u⁻¹).comp (torusMul F L E hinv u)) x = x
    rw [← torusMul_mul, inv_mul_cancel, torusMul_one]
    rfl
  right_inv x := by
    change ((torusMul F L E hinv u).comp (torusMul F L E hinv u⁻¹)) x = x
    rw [← torusMul_mul, mul_inv_cancel, torusMul_one]
    rfl
  map_add' := (torusMul F L E hinv u).map_add
 theorem torus_unit_action (hinv : ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L) :
    ∃ α : E →* Multiplicative (AddAut
        (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L)),
      (∀ u : E, Continuous ((α u).toAdd)) ∧
      (∀ (u : E) (x : NumberField.mixedEmbedding.mixedSpace F),
        (α u).toAdd (QuotientAddGroup.mk x) = QuotientAddGroup.mk
          (NumberField.mixedEmbedding F ((u : Fˣ) : F) * x)) := by
  let α : E →* Multiplicative (AddAut
      (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L)) := {
    toFun := fun u => Multiplicative.ofAdd (torusAut F L E hinv u)
    map_one' := by
      apply congrArg Multiplicative.ofAdd
      ext x
      exact DFunLike.congr_fun (torusMul_one F L E hinv) x
    map_mul' := by
      intro u v
      apply congrArg Multiplicative.ofAdd
      ext x
      exact DFunLike.congr_fun (torusMul_mul F L E hinv u v) x }
  refine ⟨α, ?_, ?_⟩
  · intro u
    change Continuous (torusMul F L E hinv u)
    rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)
  · intro u x
    exact torusMul_mk F L E hinv u x
end TorusAction

section AffineAction
variable (F : Type*) [Field F]
private lemma upper_right_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : A 1 0 = 0) : A 1 1 ≠ 0 := by
  intro hz
  exact A.det_ne_zero (by simp [Matrix.det_fin_two, hA, hz])
private lemma upper_translation_eq (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (hAB : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B)
    (hA : A 1 0 = 0) : A 0 1 / A 1 1 = B 0 1 / B 1 1 := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hAB
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
  simp
  rw [mul_div_mul_right _ _ (Units.ne_zero u)]
private def upperRepresentative (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) :=
  Classical.choose (hS g g.property)
private lemma upperRepresentative_upper (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) :
    upperRepresentative F S hS g 1 0 = 0 :=
  (Classical.choose_spec (hS g g.property)).2
private lemma upperRepresentative_mk (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) :
    Matrix.ProjGenLinGroup.mk (upperRepresentative F S hS g) = g :=
  (Classical.choose_spec (hS g g.property)).1
private def upperTranslation (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S) : F :=
  upperRepresentative F S hS g 0 1 / upperRepresentative F S hS g 1 1
private theorem upperTranslation_formula (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) (g : S)
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = g) :
    upperTranslation F S hS g = A 0 1 / A 1 1 := by
  exact upper_translation_eq F _ _ ((upperRepresentative_mk F S hS g).trans hA.symm)
    (upperRepresentative_upper F S hS g)
 theorem upper_translation_cocycle (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (E : Subgroup Fˣ) (ρ : S →* E)
    (hr : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      A 0 0 = ((ρ g : Fˣ) : F) * A 1 1) :
    ∃ τ : S → F, τ 1 = 0 ∧
      (∀ g h : S, τ (g * h) = ((ρ g : Fˣ) : F) * τ h + τ g) ∧
      (∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
        τ g = A 0 1 / A 1 1) := by
  refine ⟨upperTranslation F S hS, ?_, ?_, upperTranslation_formula F S hS⟩
  · rw [upperTranslation_formula F S hS 1 1 (by simp)]
    simp
  · intro g h
    let A := upperRepresentative F S hS g
    let B := upperRepresentative F S hS h
    have hA : A 1 0 = 0 := upperRepresentative_upper F S hS g
    have hB : B 1 0 = 0 := upperRepresentative_upper F S hS h
    have hAr := hr g A (upperRepresentative_mk F S hS g) hA
    have hnA := upper_right_ne_zero F A hA
    have hnB := upper_right_ne_zero F B hB
    rw [upperTranslation_formula F S hS (g * h) (A * B) (by
      rw [map_mul, upperRepresentative_mk, upperRepresentative_mk]; rfl)]
    change (A * B) 0 1 / (A * B) 1 1 =
      ((ρ g : Fˣ) : F) * (B 0 1 / B 1 1) + A 0 1 / A 1 1
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hAr, zero_mul, zero_add]
    field_simp
    <;> ring

 theorem upper_affine_torus_action (S : Subgroup (KPCuspArithmetic.PGL2 F))
    [NumberField F] (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (L : AddSubgroup F) (E : Subgroup Fˣ) (ρ : S →* E)
    (hr : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      A 0 0 = ((ρ g : Fˣ) : F) * A 1 1)
    (hinv : ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L) :
    ∃ β : S → (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) →
        (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L),
      (∀ x, β 1 x = x) ∧
      (∀ g h x, β (g * h) x = β g (β h x)) ∧
      (∀ g, Continuous (β g)) ∧
      (∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
        (x : NumberField.mixedEmbedding.mixedSpace F),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
        A 1 0 = 0 →
        β g (QuotientAddGroup.mk x) = QuotientAddGroup.mk
          (NumberField.mixedEmbedding F ((ρ g : Fˣ) : F) * x +
            NumberField.mixedEmbedding F (A 0 1 / A 1 1))) := by
    obtain ⟨τ, hτ1, hτmul, hτformula⟩ := upper_translation_cocycle F S hS E ρ hr
    obtain ⟨α, hαcont, hαformula⟩ := torus_unit_action F L E hinv
    let β : S → (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) →
        (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) :=
      fun g x => (α (ρ g)).toAdd x + QuotientAddGroup.mk (NumberField.mixedEmbedding F (τ g))
    refine ⟨β, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [β, map_one, hτ1, map_zero,
        QuotientAddGroup.mk_zero, add_zero]
      rfl
    · intro g h x
      simp only [β, map_mul]
      change (α (ρ g)).toAdd ((α (ρ h)).toAdd x) + QuotientAddGroup.mk
        (NumberField.mixedEmbedding F (τ (g * h))) =
        (α (ρ g)).toAdd ((α (ρ h)).toAdd x + QuotientAddGroup.mk
          (NumberField.mixedEmbedding F (τ h))) +
          QuotientAddGroup.mk (NumberField.mixedEmbedding F (τ g))
      rw [hτmul, map_add, QuotientAddGroup.mk_add, map_mul,
        ← hαformula (ρ g) (NumberField.mixedEmbedding F (τ h)), map_add]
      abel
    · intro g
      exact ((hαcont (ρ g)).add continuous_const)
    · intro g A x hA _
      simp only [β, hαformula, hτformula g A hA, QuotientAddGroup.mk_add]
end AffineAction

 theorem actual_translation_lattice_stable (F : Type*) [Field F]
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
    (L : AddSubgroup F) (E : Subgroup Fˣ)
    (ι : Multiplicative L →* S) (ρ : S →* E)
    (hsurj : Function.Surjective ρ) (hexact : ι.range = ρ.ker)
    (htrans : ∀ (x : L) (A : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk A = (ι (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F) →
      A 1 0 = 0 ∧ A 0 0 = A 1 1 ∧ A 0 1 = (x : F) * A 0 0)
    (hr : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
      A 0 0 = ((ρ g : Fˣ) : F) * A 1 1) :
    ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L := by
  obtain ⟨τ, hτ1, hτmul, hτformula⟩ := upper_translation_cocycle F S hS E ρ hr
  have hτi (x : L) : τ (ι (Multiplicative.ofAdd x)) = x := by
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective
      (ι (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F)
    obtain ⟨hzero, hdiag, ht⟩ := htrans x A hA
    have hd : A 1 1 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, hzero, hz])
    rw [hτformula _ _ hA, ht, hdiag, mul_div_cancel_right₀ _ hd]
  have hρi (x : L) : ρ (ι (Multiplicative.ofAdd x)) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← hexact]
    exact ⟨Multiplicative.ofAdd x, rfl⟩
  intro u x hx
  obtain ⟨g, rfl⟩ := hsurj u
  let xi : L := ⟨x, hx⟩
  have hker : g * ι (Multiplicative.ofAdd xi) * g⁻¹ ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, hρi, mul_one, map_inv, mul_inv_cancel]
  rw [← hexact] at hker
  obtain ⟨y, hy⟩ := hker
  have hτinv : ((ρ g : Fˣ) : F) * τ g⁻¹ + τ g = 0 := by
    rw [← hτmul, mul_inv_cancel, hτ1]
  have hτconj : τ (g * ι (Multiplicative.ofAdd xi) * g⁻¹) =
      ((ρ g : Fˣ) : F) * x := by
    rw [hτmul, map_mul, hρi, mul_one, hτmul, hτi]
    change ((ρ g : Fˣ) : F) * τ g⁻¹ +
      (((ρ g : Fˣ) : F) * x + τ g) = ((ρ g : Fˣ) : F) * x
    linear_combination hτinv
  have hxy : (y.toAdd : F) = ((ρ g : Fˣ) : F) * x := by
    rw [← hτi y.toAdd]
    change τ (ι y) = _
    rw [hy, hτconj]
  rw [← hxy]
  exact y.toAdd.property

end KPCuspLogShape

theorem kp_cusp_log_unit_shape
    (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (E : Subgroup Fˣ) (hE : E ≤ KPCuspArithmetic.rationalUnits F)
    (hindex : (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex) :
    let d := KPCuspLogShape.dimension F
    let H := KPCuspLogShape.hyperplane d
    let ell := KPCuspLogShape.logarithm F hF E hE
    let Λ := KPCuspLogShape.logLattice F hF E hE
    (∃ hdisc : DiscreteTopology Λ, letI := hdisc; IsZLattice ℝ Λ) ∧
    CompactSpace (H ⧸ Λ.toAddSubgroup) ∧
    Finite ell.ker ∧
    (∀ (u : E) (z : KPArch.Space d),
      KPCuspLogShape.meanHeight d (KPCuspLogShape.ratioAction F E u z) =
        KPCuspLogShape.meanHeight d z) ∧
    (∀ (u : E), ell (Additive.ofMul u) = 0 →
      ∀ z : KPArch.Space d,
        KPCuspLogShape.shapeCoordinates d (KPCuspLogShape.ratioAction F E u z) =
          KPCuspLogShape.shapeCoordinates d z) ∧
    ∃ B : Basis (Fin (d - 1)) ℝ H,
      Submodule.span ℤ (Set.range B) = Λ ∧
      IsCompact (parallelepiped B) ∧
      (∀ b : H, ∃ u : E, b - ell (Additive.ofMul u) ∈ parallelepiped B) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ b ∈ parallelepiped B, ∀ i : Fin d, |(b : Fin d → ℝ) i| ≤ C) ∧
        (∀ z : KPArch.Space d, ∃ u : E,
          ∃ b : H, b ∈ parallelepiped B ∧
            (b : Fin d → ℝ) = KPCuspLogShape.shapeCoordinates d
              (KPCuspLogShape.ratioAction F E u z)) := by
  dsimp only
  have hlat : ∃ hdisc : DiscreteTopology (KPCuspLogShape.logLattice F hF E hE),
      letI := hdisc; IsZLattice ℝ (KPCuspLogShape.logLattice F hF E hE) := by
    letI := KPCuspLogShape.logarithm_discrete F hF E hE
    exact ⟨inferInstance, ⟨KPCuspLogShape.logarithm_span_top F hF E hE hindex⟩⟩
  obtain ⟨hdisc, hfull⟩ := hlat
  letI := hdisc
  letI := hfull
  refine ⟨⟨hdisc, hfull⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact KPCuspLogShape.compact_quotient_of_isZLattice _
  · exact KPCuspLogShape.finite_logarithm_ker F hF E hE
  · exact fun u z => KPCuspLogShape.meanHeight_ratioAction F hF E hE u z
  · exact fun u hu z => KPCuspLogShape.shapeCoordinates_ratioAction F hF E hE u hu z
  · exact KPCuspLogShape.parallelotope_cover_of_isZLattice F hF E hE

namespace KPCuspLogShape.UnitTorus

variable (F : Type*) [Field F] [NumberField F]
variable (L : AddSubgroup F) (E : Subgroup Fˣ)
variable (hstable : ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L)
private def mulHom (u : E) : NumberField.mixedEmbedding.mixedSpace F →+ NumberField.mixedEmbedding.mixedSpace F where
  toFun x := NumberField.mixedEmbedding F ((u : Fˣ) : F) * x
  map_zero' := mul_zero _
  map_add' := mul_add _
include hstable
private lemma mulHom_stable (u : E) : horizontalLattice F L ≤ AddSubgroup.comap (mulHom F E u) (horizontalLattice F L) := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨((u : Fˣ) : F) * y, hstable u y hy, by simp [mulHom]⟩
private def torusMul (u : E) : (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) →+
    (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) :=
  QuotientAddGroup.map _ _ (mulHom F E u) (mulHom_stable F L E hstable u)
private lemma torusMul_mk (u : E) (x : NumberField.mixedEmbedding.mixedSpace F) :
    torusMul F L E hstable u (QuotientAddGroup.mk x) = QuotientAddGroup.mk (NumberField.mixedEmbedding F ((u : Fˣ) : F) * x) := rfl
private lemma torusMul_one (x : NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) :
    torusMul F L E hstable 1 x = x := by
  induction x using QuotientAddGroup.induction_on with | H x => simp [torusMul_mk]
private lemma torusMul_mul (u v : E) (x : NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) :
    torusMul F L E hstable (u * v) x = torusMul F L E hstable u (torusMul F L E hstable v x) := by
  induction x using QuotientAddGroup.induction_on with
  | H x => simp [torusMul_mk, map_mul, mul_assoc]
private def torusAut (u : E) : AddAut (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) where
  toFun := torusMul F L E hstable u
  invFun := torusMul F L E hstable u⁻¹
  left_inv x := by rw [← torusMul_mul, inv_mul_cancel, torusMul_one]
  right_inv x := by rw [← torusMul_mul, mul_inv_cancel, torusMul_one]
  map_add' := map_add _

theorem exists_unit_torus_action : ∃ α : E →* Multiplicative (AddAut (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L)),
    (∀ u : E, Continuous ((α u).toAdd)) ∧
    (∀ (u : E) (x : NumberField.mixedEmbedding.mixedSpace F),
      (α u).toAdd (QuotientAddGroup.mk x) = QuotientAddGroup.mk
        (NumberField.mixedEmbedding F ((u : Fˣ) : F) * x)) := by
  let α : E →* Multiplicative (AddAut (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L)) := {
    toFun := fun u => Multiplicative.ofAdd (torusAut F L E hstable u)
    map_one' := by apply Multiplicative.toAdd.injective; ext x; exact torusMul_one F L E hstable x
    map_mul' := by intro u v; apply Multiplicative.toAdd.injective; ext x; exact torusMul_mul F L E hstable u v x }
  refine ⟨α, ?_, fun u x => torusMul_mk F L E hstable u x⟩
  intro u
  apply continuous_quot_lift
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)

end KPCuspLogShape.UnitTorus

namespace KPCuspLogShape.AffineTorus

variable {F : Type*} [Field F] [NumberField F]
private lemma upper_diagonal_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) F) (hA : A 1 0 = 0) : A 1 1 ≠ 0 := by
  intro hz
  exact A.det_ne_zero (by simp [Matrix.det_fin_two, hA, hz])

private lemma translation_same (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    A 0 1 / A 1 1 = B 0 1 / B 1 1 := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  field_simp
  <;> ring
private lemma translation_mul (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : A 1 0 = 0) (hB : B 1 0 = 0) (u : F) (hu : A 0 0 = u * A 1 1) :
    (A * B) 0 1 / (A * B) 1 1 = u * (B 0 1 / B 1 1) + A 0 1 / A 1 1 := by
  have ha := upper_diagonal_ne_zero A hA
  have hb := upper_diagonal_ne_zero B hB
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    hA, hu, zero_mul, zero_add]
  field_simp
  <;> ring
variable (F : Type*) [Field F] [NumberField F]
variable (S : Subgroup (KPCuspArithmetic.PGL2 F)) (E : Subgroup Fˣ) (ρ : S →* E)
variable (hupper : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
variable (hratio : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
  Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
  A 0 0 = ((ρ g : Fˣ) : F) * A 1 1)
private def representative (g : S) : Matrix.GeneralLinearGroup (Fin 2) F := (hupper g g.property).choose
private lemma representative_spec (g : S) :
    Matrix.ProjGenLinGroup.mk (representative F S hupper g) = (g : KPCuspArithmetic.PGL2 F) ∧
    representative F S hupper g 1 0 = 0 := (hupper g g.property).choose_spec
private def translation (g : S) : F := representative F S hupper g 0 1 / representative F S hupper g 1 1
private lemma translation_formula (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F)) :
    translation F S hupper g = A 0 1 / A 1 1 :=
  translation_same _ A ((representative_spec F S hupper g).1.trans h.symm)
private lemma translation_one : translation F S hupper 1 = 0 := by
  rw [translation_formula F S hupper 1 1 (by simp)]
  simp
include hratio
private lemma translation_product (g h : S) : translation F S hupper (g * h) =
    ((ρ g : Fˣ) : F) * translation F S hupper h + translation F S hupper g := by
  let A := representative F S hupper g
  let B := representative F S hupper h
  have ha := representative_spec F S hupper g
  have hb := representative_spec F S hupper h
  rw [translation_formula F S hupper (g * h) (A * B) (by rw [map_mul, ha.1, hb.1]; rfl)]
  exact translation_mul A B ha.2 hb.2 ((ρ g : Fˣ) : F) (hratio g A ha.1 ha.2)
variable (L : AddSubgroup F)
variable (hstable : ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L)
include hupper hratio hstable

theorem exists_affine_torus_action :
    ∃ β : S → (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L) →
        (NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L),
      (∀ x, β 1 x = x) ∧
      (∀ g h x, β (g * h) x = β g (β h x)) ∧
      (∀ g, Continuous (β g)) ∧
      (∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
          (x : NumberField.mixedEmbedding.mixedSpace F),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
        A 1 0 = 0 → β g (QuotientAddGroup.mk x) = QuotientAddGroup.mk
          (NumberField.mixedEmbedding F ((ρ g : Fˣ) : F) * x +
            NumberField.mixedEmbedding F (A 0 1 / A 1 1))) := by
  obtain ⟨α, hcont, hformula⟩ := torus_unit_action F L E hstable
  let τ : S → NumberField.mixedEmbedding.mixedSpace F ⧸ horizontalLattice F L :=
    fun g => QuotientAddGroup.mk (NumberField.mixedEmbedding F (translation F S hupper g))
  let β := fun (g : S) x => (α (ρ g)).toAdd x + τ g
  have hτ1 : τ 1 = 0 := by simp [τ, translation_one]
  have hτmul (g h : S) : τ (g * h) = (α (ρ g)).toAdd (τ h) + τ g := by
    simp only [τ, translation_product F S E ρ hupper hratio, map_add, map_mul,
      QuotientAddGroup.mk_add, hformula]
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [β, hτ1]
  · intro g h x
    change (α (ρ (g * h))).toAdd x + τ (g * h) =
      (α (ρ g)).toAdd ((α (ρ h)).toAdd x + τ h) + τ g
    rw [map_mul, map_mul, hτmul, map_add]
    change (α (ρ g)).toAdd ((α (ρ h)).toAdd x) +
      ((α (ρ g)).toAdd (τ h) + τ g) = _
    abel
  · intro g
    exact (hcont (ρ g)).add continuous_const
  · intro g A x hA _
    simp only [β, hformula, τ, translation_formula F S hupper g A hA,
      QuotientAddGroup.mk_add]

end KPCuspLogShape.AffineTorus

namespace KPCuspLogShape.ExactSequence

variable (F : Type*) [Field F] [NumberField F]
variable (S : Subgroup (KPCuspArithmetic.PGL2 F))
variable (hS : ∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g)
variable (L : AddSubgroup F) (E : Subgroup Fˣ) (ι : Multiplicative L →* S) (ρ : S →* E)
variable (hsurj : Function.Surjective ρ) (hexact : ι.range = ρ.ker)
variable (hi : ∀ (x : L) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (ι (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F) →
    A 1 0 = 0 ∧ A 0 0 = A 1 1 ∧ A 0 1 = (x : F) * A 0 0)
variable (hr : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
  Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
  A 0 0 = ((ρ g : Fˣ) : F) * A 1 1)
include hS hsurj hexact hi hr

theorem actual_translation_lattice_stable : ∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L := by
  obtain ⟨τ, hτone, hτmul, hτformula⟩ := KPCuspLogShape.upper_translation_cocycle F S hS E ρ hr
  have hker (x : Multiplicative L) : ρ (ι x) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← hexact]
    exact ⟨x, rfl⟩
  have hτi (x : L) : τ (ι (Multiplicative.ofAdd x)) = (x : F) := by
    obtain ⟨A, hA, ha⟩ := hS (ι (Multiplicative.ofAdd x)) (ι (Multiplicative.ofAdd x)).property
    obtain ⟨h0, hd, ht⟩ := hi x A hA
    have hn : A 1 1 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, h0, hz])
    rw [hτformula _ A hA, ht, hd, mul_div_cancel_right₀ _ hn]
  intro u x hx
  obtain ⟨g, rfl⟩ := hsurj u
  let k := ι (Multiplicative.ofAdd (⟨x, hx⟩ : L))
  have hconj : g * k * g⁻¹ ∈ ι.range := by
    rw [hexact, MonoidHom.mem_ker]
    simp [k, hker]
  obtain ⟨y, hy⟩ := hconj
  have ht : τ (g * k * g⁻¹) = ((ρ g : Fˣ) : F) * x := by
    have hiinv := hτmul g g⁻¹
    simp only [mul_inv_cancel, hτone] at hiinv
    rw [hτmul, hτmul]
    have hrk : ρ k = 1 := hker _
    simp only [map_mul, hrk, mul_one, Units.val_mul, Subgroup.coe_mul]
    have hk : τ k = x := hτi ⟨x, hx⟩
    rw [hk]
    linear_combination -hiinv
  have hty : τ (g * k * g⁻¹) = ((y.toAdd : L) : F) := by
    rw [← hy]
    exact hτi y.toAdd
  rw [← ht, hty]
  exact y.toAdd.property

end KPCuspLogShape.ExactSequence

theorem kp_cusp_log_unit_shape_actual_stabilizer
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
    (∀ g ∈ S, KPCuspArithmetic.IsUpperTriangular F g) ∧
    ∃ (L : AddSubgroup F) (E : Subgroup Fˣ)
      (ι : Multiplicative L →* S) (ρ : S →* E)
      (hE : E ≤ KPCuspArithmetic.rationalUnits F),
      (E.subgroupOf (KPCuspArithmetic.rationalUnits F)).FiniteIndex ∧
      Function.Injective ι ∧ Function.Surjective ρ ∧ ι.range = ρ.ker ∧
      (∀ (x : L) (A : Matrix.GeneralLinearGroup (Fin 2) F),
        Matrix.ProjGenLinGroup.mk A =
          (ι (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F) →
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
        (A : Matrix (Fin 2) (Fin 2) F) 0 0 = (A : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
        (A : Matrix (Fin 2) (Fin 2) F) 0 1 =
          (x : F) * (A : Matrix (Fin 2) (Fin 2) F) 0 0) ∧
      (∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
        (A : Matrix (Fin 2) (Fin 2) F) 0 0 = ((ρ g : Fˣ) : F) *
          (A : Matrix (Fin 2) (Fin 2) F) 1 1) ∧
      (∀ (u : E) (x : F), x ∈ L → ((u : Fˣ) : F) * x ∈ L) ∧
      (∃ hdisc : DiscreteTopology (KPCuspLogShape.horizontalLattice F L).toIntSubmodule,
        letI := hdisc
        IsZLattice ℝ (KPCuspLogShape.horizontalLattice F L).toIntSubmodule) ∧
      let ell := KPCuspLogShape.logarithm F hF E hE
      let Λ := KPCuspLogShape.logLattice F hF E hE
      let T := NumberField.mixedEmbedding.mixedSpace F ⧸
        KPCuspLogShape.horizontalLattice F L
      CompactSpace T ∧
      (∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
        (z : KPArch.Space (KPCuspLogShape.dimension F)),
        Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
        let Az := KPArch.productAction (KPCuspLogShape.dimension F)
          (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A) z
        KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) Az =
          KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z ∧
        KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F) Az =
          KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F) z +
            KPCuspLogShape.logRatio F E (Additive.ofMul (ρ g))) ∧
      (∃ β : S → T → T,
        (∀ x : T, β 1 x = x) ∧
        (∀ (g h : S) (x : T), β (g * h) x = β g (β h x)) ∧
        (∀ g : S, Continuous (β g)) ∧
        (∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
          (x : NumberField.mixedEmbedding.mixedSpace F),
          Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) →
          (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
          β g (QuotientAddGroup.mk x) = QuotientAddGroup.mk
            (NumberField.mixedEmbedding F ((ρ g : Fˣ) : F) * x +
              NumberField.mixedEmbedding F
                ((A : Matrix (Fin 2) (Fin 2) F) 0 1 /
                  (A : Matrix (Fin 2) (Fin 2) F) 1 1)))) ∧
      (∃ hdisc : DiscreteTopology Λ, letI := hdisc; IsZLattice ℝ Λ) ∧
      CompactSpace (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F) ⧸
        Λ.toAddSubgroup) ∧
      (∃ B : Basis (Fin (KPCuspLogShape.dimension F - 1)) ℝ
          (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)),
        Submodule.span ℤ (Set.range B) = Λ ∧ IsCompact (parallelepiped B) ∧
        (∀ b : KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F),
          ∃ u : E, b - ell (Additive.ofMul u) ∈ parallelepiped B)) ∧
      Finite ell.ker ∧
      ∃ α : E →* Multiplicative (AddAut T),
        (∀ u : E, Continuous ((α u).toAdd)) ∧
        (∀ (u : E) (x : NumberField.mixedEmbedding.mixedSpace F),
          (α u).toAdd (QuotientAddGroup.mk x) = QuotientAddGroup.mk
            (NumberField.mixedEmbedding F ((u : Fˣ) : F) * x)) ∧
        (∀ u : E, ell (Additive.ofMul u) = 0 →
          ∀ z : KPArch.Space (KPCuspLogShape.dimension F),
            KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F)
              (KPCuspLogShape.ratioAction F E u z) =
            KPCuspLogShape.shapeCoordinates (KPCuspLogShape.dimension F) z) := by
  obtain ⟨hupper, J, L, E, ι, ρ, hJ, hL, hLindex, hhor, hE, hindex,
    hinj, hsurj, hexact, hiota, hratio⟩ :=
    kp_cusp_arithmetic_parabolic_stabilizers F M hM Γ hΓ hcomm q σ hσ
  have hstable := KPCuspLogShape.ExactSequence.actual_translation_lattice_stable F
    (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) hupper L E ι ρ hsurj hexact hiota hratio
  obtain ⟨hlog, hcompact, hfinite, hmean, hshape, B, hspan, hBcompact, hBcover, hbound⟩ :=
    kp_cusp_log_unit_shape F hF E hE hindex
  obtain ⟨α, hαcont, hαformula⟩ := KPCuspLogShape.torus_unit_action F L E hstable
  obtain ⟨β, hβone, hβmul, hβcont, hβformula⟩ :=
    KPCuspLogShape.AffineTorus.exists_affine_torus_action F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) E ρ hupper hratio L hstable
  have hTcompact : CompactSpace (NumberField.mixedEmbedding.mixedSpace F ⧸
      KPCuspLogShape.horizontalLattice F L) := by
    change ∃ hdisc : DiscreteTopology (KPCuspLogShape.horizontalLattice F L).toIntSubmodule,
      letI := hdisc; IsZLattice ℝ (KPCuspLogShape.horizontalLattice F L).toIntSubmodule at hhor
    obtain ⟨hdisc, hfull⟩ := hhor
    letI := hdisc
    letI := hfull
    exact KPCuspLogShape.compact_quotient_of_isZLattice
      (KPCuspLogShape.horizontalLattice F L).toIntSubmodule
  refine ⟨hupper, L, E, ι, ρ, hE, hindex, hinj, hsurj, hexact,
    hiota, hratio, hstable, ?_, hTcompact, ?_, ⟨β, hβone, hβmul, hβcont, hβformula⟩,
    hlog, hcompact, ?_, hfinite, ⟨α, hαcont, hαformula, hshape⟩⟩
  · exact hhor
  · intro g A z hA hzero
    exact KPCuspLogShape.actual_upper_height_shape F hF E hE (ρ g) A hzero
      (hratio g A hA hzero) z
  · exact ⟨B, hspan, hBcompact, hBcover⟩

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.PGLOrbitNeighborhoods
section







noncomputable section

open scoped Classical Matrix

namespace DedekindZetaZeroFree

namespace KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

def glAction (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPArch.Space (KPCuspLogShape.dimension F) :=
  KPArch.productAction (KPCuspLogShape.dimension F)
    (fun i => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F i).embedding A) z

theorem glAction_mul (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    glAction F (A * B) z = glAction F A (glAction F B z) := by
  funext i
  simp only [glAction, KPArch.productAction, map_mul]
  exact (KPArch.action_laws _ _ _).2

private theorem glAction_eq_of_mk_eq (A B : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) : glAction F A z = glAction F B z := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  rw [glAction_mul]
  congr 1
  funext i
  simp only [glAction, KPArch.productAction]
  rw [Matrix.GeneralLinearGroup.map_scalar]
  exact (KPArch.scalar_action _ _).symm

def action (g : KPCuspArithmetic.PGL2 F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPArch.Space (KPCuspLogShape.dimension F) :=
  glAction F (Classical.choose (Matrix.ProjGenLinGroup.mk_surjective g)) z

theorem action_mk (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    action F (Matrix.ProjGenLinGroup.mk A) z = glAction F A z := by
  exact glAction_eq_of_mk_eq F _ A
    (Classical.choose_spec (Matrix.ProjGenLinGroup.mk_surjective _)) z

instance : MulAction (KPCuspArithmetic.PGL2 F)
    (KPArch.Space (KPCuspLogShape.dimension F)) where
  smul := action F
  one_smul z := by
    change action F 1 z = z
    rw [← map_one Matrix.ProjGenLinGroup.mk, action_mk]
    funext i
    simp only [glAction, KPArch.productAction, map_one]
    exact (KPArch.action_laws 1 1 (z i)).1
  mul_smul g h z := by
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective h
    change action F (Matrix.ProjGenLinGroup.mk A * Matrix.ProjGenLinGroup.mk B) z =
      action F (Matrix.ProjGenLinGroup.mk A) (action F (Matrix.ProjGenLinGroup.mk B) z)
    rw [← map_mul, action_mk, action_mk, action_mk, glAction_mul]

end KPCuspSiegel

end DedekindZetaZeroFree

end

section

noncomputable section
open scoped Classical Matrix

namespace DedekindZetaZeroFree
namespace KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

abbrev OrbitQuotient (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) :=
  Quotient (MulAction.orbitRel Γ (KPArch.Space (KPCuspLogShape.dimension F)))

def projection (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) :
    KPArch.Space (KPCuspLogShape.dimension F) → OrbitQuotient F Γ :=
  Quotient.mk _

def box (P : Set (Fin (KPCuspLogShape.dimension F) → ℂ))
    (B : Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F))) (I : Set ℝ) :
    Set (KPArch.Space (KPCuspLogShape.dimension F)) :=
  {z | ∃ x ∈ P, ∃ b ∈ B, ∃ t ∈ I,
    z = fun i => (x i, t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)}

def highCusp (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    Set (KPArch.Space (KPCuspLogShape.dimension F)) :=
  (action F σ) '' {z | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z}

def parabolic (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F) :
    Subgroup (KPCuspArithmetic.PGL2 F) :=
  Γ ⊓ MulAction.stabilizer (KPCuspArithmetic.PGL2 F) q

abbrev CuspQuotient (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (U : Set (KPArch.Space (KPCuspLogShape.dimension F))) :=
  Quotient (Setoid.comap (Subtype.val : U → KPArch.Space (KPCuspLogShape.dimension F))
    (MulAction.orbitRel (parabolic F Γ q) (KPArch.Space (KPCuspLogShape.dimension F))))

end KPCuspSiegel
end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.AffineTorusBundles.QuotientCoordinates
section






noncomputable section
open scoped Classical Matrix
open MeasureTheory
namespace DedekindZetaZeroFree
namespace KPCuspChart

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

structure ExtensionData (F : Type*) [Field F] [NumberField F]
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

structure AtlasData (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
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

structure GeometryData (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S) where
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
  atlas : AtlasData F hF S D torusAction
  compact_cross : CompactSpace (CrossQuotient F S)
  crossAction : S →* (Cross F ≃ₜ Cross F)
  crossAction_formula : ∀ (g : S) (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    ∀ p : Cross F,
      crossAction g p = crossAffine F hF D.E D.integralUnits (D.ratio g)
        (A 0 1 / A 1 1) p

structure SectionData (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) where
  shapeMeasure : Measure (Shape F)
  haar_shapeMeasure : shapeMeasure.IsAddHaarMeasure
  archVolume_formula :
    Measure.map (toArch F)
      ((volume.prod shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))) =
      KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  measure_invariant : ∀ g : S,
    Measure.map (G.crossAction g) (volume.prod shapeMeasure) = volume.prod shapeMeasure
  fundamentalDomain : Set (Cross F)
  measurable_fundamentalDomain : MeasurableSet fundamentalDomain
  isFundamentalDomain :
    letI := homeomorphAction G.crossAction
    IsFundamentalDomain S fundamentalDomain (volume.prod shapeMeasure)
  sectionMeasure : Measure (CrossQuotient F S)
  sectionMeasure_formula : sectionMeasure = Measure.map (Quotient.mk (crossRelation F S))
    ((volume.prod shapeMeasure).restrict fundamentalDomain)
  finite_sectionMeasure : IsFiniteMeasure sectionMeasure
  positive_sectionMeasure : sectionMeasure Set.univ ≠ 0

structure RadialData (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : ExtensionData F S)
    (G : GeometryData F hF S D) (V : SectionData F hF S D G) where
  radialPresentation : CrossQuotient F S × ℝ ≃ₜ TotalQuotient F S
  radialPresentation_formula : ∀ (p : Cross F) (t : ℝ),
    radialPresentation (Quotient.mk _ p, t) = Quotient.mk _ (p, t)
  quotientVolume_formula :
    Measure.map radialPresentation
      (V.sectionMeasure.prod (radialMeasure (KPCuspLogShape.dimension F))) =
    Measure.map (Quotient.mk (totalRelation F S))
      (((volume.prod V.shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
        {p : Coordinates F | p.1 ∈ V.fundamentalDomain})
  highPresentation : ∀ T : ℝ,
    CrossQuotient F S × Set.Ioi T ≃ₜ HighQuotient F S T
  highPresentation_formula : ∀ (T : ℝ) (p : Cross F) (t : Set.Ioi T),
    highPresentation T (Quotient.mk _ p, t) = Quotient.mk _ ⟨(p, t.val), t.property⟩
  highVolume_formula : ∀ T : ℝ,
    Measure.map (highPresentation T)
      (V.sectionMeasure.prod (Measure.comap (Subtype.val : Set.Ioi T → ℝ)
        (radialMeasure (KPCuspLogShape.dimension F)))) =
    Measure.map (Quotient.mk (highRelation F S T))
      (Measure.comap (Subtype.val : {p : Coordinates F // T < p.2} → Coordinates F)
        (((volume.prod V.shapeMeasure).prod (radialMeasure (KPCuspLogShape.dimension F))).restrict
          {p : Coordinates F | p.1 ∈ V.fundamentalDomain}))

end KPCuspChart
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.SiegelReduction.CompactBoxes
section






noncomputable section

namespace DedekindZetaZeroFree.KPCuspSiegel

variable (F : Type*) [Field F] [NumberField F]

theorem isCompact_box
    (P : Set (Fin (KPCuspLogShape.dimension F) → ℂ))
    (B : Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)))
    (I : Set ℝ) (hP : IsCompact P) (hB : IsCompact B) (hI : IsCompact I) :
    IsCompact (box F P B I) := by
  let f : ((Fin (KPCuspLogShape.dimension F) → ℂ) ×
      KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)) × ℝ →
      KPArch.Space (KPCuspLogShape.dimension F) :=
    fun p i => (p.1.1 i, p.2 + (p.1.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_fst.fst).prodMk
      (continuous_snd.add ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst.snd)))
  have he : box F P B I = f '' ((P ×ˢ B) ×ˢ I) := by
    ext z
    constructor
    · rintro ⟨x, hx, b, hb, t, ht, rfl⟩
      exact ⟨((x, b), t), ⟨⟨hx, hb⟩, ht⟩, rfl⟩
    · rintro ⟨⟨⟨x, b⟩, t⟩, ⟨⟨hx, hb⟩, ht⟩, rfl⟩
      exact ⟨x, hx, b, hb, t, ht, rfl⟩
  rw [he]
  exact ((hP.prod hB).prod hI).image hf

theorem continuous_arch_action (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Continuous (KPArch.action A) := by
  have hden : Continuous (KPArch.actionDenominator A) := by
    unfold KPArch.actionDenominator KPArch.height
    fun_prop
  have hq : Continuous (fun z : KPArch.H3 =>
      ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det‖ * KPArch.height z /
        KPArch.actionDenominator A z) := by
    apply Continuous.div
    · unfold KPArch.height
      fun_prop
    · exact hden
    · exact fun z => ne_of_gt (KPArch.actionDenominator_pos A z)
  apply Continuous.prodMk
  · apply Continuous.div
    · unfold KPArch.height
      fun_prop
    · exact (Complex.continuous_ofReal.comp hden)
    · intro z
      exact_mod_cast ne_of_gt (KPArch.actionDenominator_pos A z)
  · apply Continuous.log hq
    intro z
    exact ne_of_gt (div_pos (mul_pos (norm_pos_iff.mpr A.det_ne_zero)
      (Real.exp_pos _)) (KPArch.actionDenominator_pos A z))

theorem continuous_action (g : KPCuspArithmetic.PGL2 F) :
    Continuous (action F g) := by
  change Continuous (glAction F (Classical.choose (Matrix.ProjGenLinGroup.mk_surjective g)))
  apply continuous_pi
  intro i
  exact (continuous_arch_action _).comp (continuous_apply i)

theorem continuous_projection (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) :
    Continuous (projection F Γ) := continuous_quotient_mk'

theorem isCompact_projected_truncated_boxes
    {n : ℕ} (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (σ : Fin n → KPCuspArithmetic.PGL2 F)
    (P : Fin n → Set (Fin (KPCuspLogShape.dimension F) → ℂ))
    (B : Fin n → Set (KPCuspLogShape.hyperplane (KPCuspLogShape.dimension F)))
    (hP : ∀ a, IsCompact (P a)) (hB : ∀ a, IsCompact (B a)) (t₀ T : ℝ) :
    IsCompact (projection F Γ ''
      (⋃ a : Fin n, action F (σ a) '' box F (P a) (B a) (Set.Icc t₀ T))) := by
  apply IsCompact.image _ (continuous_projection F Γ)
  apply isCompact_iUnion
  intro a
  exact (isCompact_box F (P a) (B a) _ (hP a) (hB a) isCompact_Icc).image
    (continuous_action F (σ a))

end DedekindZetaZeroFree.KPCuspSiegel

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FieldDenominatorIdeal
section






open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

def fieldDenomIdeal (K : Type) [Field K] [NumberField K] (y : K) : Ideal (𝓞 K) where
  carrier := {d | ∃ a : 𝓞 K, (a : K) = (d : K) * y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro d₁ d₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    refine ⟨a₁ + a₂, ?_⟩
    push_cast
    simp only [h₁, h₂]
    ring
  smul_mem' := by
    rintro c d ⟨a, h⟩
    refine ⟨c * a, ?_⟩
    simp only [smul_eq_mul, map_mul]
    simp only [h]
    ring

theorem fieldDenominatorIdeal
    (K : Type) [Field K] [NumberField K] (y : K) :
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧
      ∀ d : 𝓞 K, d ∈ D ↔ ∃ a : 𝓞 K, (a : K) = (d : K) * y := by
  refine ⟨fieldDenomIdeal K y, ?_, fun d => Iff.rfl⟩
  rw [Submodule.ne_bot_iff]
  by_cases hy : y = 0
  · refine ⟨1, ⟨0, ?_⟩, one_ne_zero⟩
    simp [hy]
  · obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) y
    exact ⟨d, ⟨n, by linear_combination -hd⟩, mem_nonZeroDivisors_iff_ne_zero.mp d.2⟩

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TotallyPositiveChineseRemainder
section






open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

private lemma exists_shift_totallyPositive
    (K : Type) [Field K] [NumberField K] (d₀ : 𝓞 K) (N : ℕ) (hN : 0 < N) :
    ∃ t : ℕ, d₀ + (t * N : 𝓞 K) ≠ 0 ∧
      ∀ φ : K →+* ℝ, 0 < φ ((d₀ + (t * N : 𝓞 K) : 𝓞 K) : K) := by
  classical
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbound : ∀ φ : K →+* ℝ, ∃ t : ℕ, 0 < φ (d₀ : K) + (t : ℝ) * (N : ℝ) := by
    intro φ
    obtain ⟨t, ht⟩ := exists_nat_gt (- φ (d₀ : K) / (N : ℝ))
    refine ⟨t, ?_⟩
    have h1 : - φ (d₀ : K) / (N : ℝ) * (N : ℝ) < (t : ℝ) * (N : ℝ) :=
      mul_lt_mul_of_pos_right ht hNR
    have h2 : - φ (d₀ : K) / (N : ℝ) * (N : ℝ) = - φ (d₀ : K) := by
      field_simp
    linarith
  let T : ℕ := (Finset.univ.sum fun φ : K →+* ℝ => Classical.choose (hbound φ)) + 1
  have hT : ∀ φ : K →+* ℝ, 0 < φ (d₀ : K) + (T : ℝ) * (N : ℝ) := by
    intro φ
    have hch := Classical.choose_spec (hbound φ)
    have hle : Classical.choose (hbound φ) ≤ T := by
      have h1 : Classical.choose (hbound φ) ≤
          Finset.univ.sum fun φ : K →+* ℝ => Classical.choose (hbound φ) :=
        Finset.single_le_sum
          (f := fun φ : K →+* ℝ => Classical.choose (hbound φ))
          (fun i _ => Nat.zero_le _) (Finset.mem_univ φ)
      omega
    have hcast : ((Classical.choose (hbound φ) : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle
    have hNn : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNR
    nlinarith [mul_le_mul_of_nonneg_right hcast hNn]
  have hTle : ∀ t : ℕ, T ≤ t → ∀ φ : K →+* ℝ,
      0 < φ ((d₀ + (t * N : 𝓞 K) : 𝓞 K) : K) := by
    intro t ht φ
    have hTφ := hT φ
    have hcast : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hNn : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNR
    have hmul : (T : ℝ) * (N : ℝ) ≤ (t : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hcast hNn
    have hcoeeq : ((d₀ + (t * N : 𝓞 K) : 𝓞 K) : K) = (d₀ : K) + (t : K) * (N : K) := by
      push_cast; ring
    rw [hcoeeq, map_add, map_mul, map_natCast, map_natCast]
    linarith
  have hNne : (N : 𝓞 K) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  by_cases hzero : d₀ + (T * N : 𝓞 K) = 0
  · refine ⟨T + 1, ?_, hTle (T + 1) (Nat.le_succ T)⟩
    intro h
    apply hNne
    have h3 : (↑(T + 1) : 𝓞 K) * (N : 𝓞 K) = (T : 𝓞 K) * (N : 𝓞 K) := by
      have h2 : d₀ + (↑(T + 1) : 𝓞 K) * (N : 𝓞 K) = d₀ + (T : 𝓞 K) * (N : 𝓞 K) := by
        rw [h, hzero]
      exact add_left_cancel h2
    have hh : (↑(T + 1) : 𝓞 K) * (N : 𝓞 K) - (T : 𝓞 K) * (N : 𝓞 K) = 0 :=
      sub_eq_zero.mpr h3
    rw [show (↑(T + 1) : 𝓞 K) * (N : 𝓞 K) - (T : 𝓞 K) * (N : 𝓞 K) = (N : 𝓞 K) by
      rw [Nat.cast_add, Nat.cast_one]; ring] at hh
    exact hh
  · exact ⟨T, hzero, hTle T le_rfl⟩

theorem positiveIdealCRT
    (K : Type) [Field K] [NumberField K]
    (D m : Ideal (𝓞 K)) (hD : D ≠ ⊥) (hm : m ≠ ⊥)
    (hcop : D ⊔ m = ⊤) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ d ∈ D ∧ d - 1 ∈ m ∧
      ∀ φ : K →+* ℝ, 0 < φ (d : K) := by
  classical
  have hcop' : IsCoprime D m := Ideal.isCoprime_iff_sup_eq.mpr hcop
  obtain ⟨d₀, hd₀D, j, hjm, hsum⟩ := hcop'.exists
  have hd₀m : d₀ - 1 ∈ m := by
    have heq : d₀ - 1 = -j := by rw [← hsum]; ring
    rw [heq]; exact m.neg_mem hjm
  have hDm : D ⊓ m ≠ ⊥ := Ideal.inf_ne_bot_of_ne_bot hD hm
  have hNpos : 0 < Ideal.absNorm (D ⊓ m) :=
    Nat.pos_of_ne_zero fun h => hDm (Ideal.absNorm_eq_zero_iff.mp h)
  have hNmem : (Ideal.absNorm (D ⊓ m) : 𝓞 K) ∈ D ⊓ m := Ideal.absNorm_mem _
  obtain ⟨t, htne, htpos⟩ :=
    exists_shift_totallyPositive K d₀ (Ideal.absNorm (D ⊓ m)) hNpos
  refine ⟨d₀ + (t * Ideal.absNorm (D ⊓ m) : 𝓞 K), htne, ?_, ?_, htpos⟩
  · apply D.add_mem hd₀D
    have hmul : (t * Ideal.absNorm (D ⊓ m) : 𝓞 K) =
        (Ideal.absNorm (D ⊓ m) : 𝓞 K) * (t : 𝓞 K) := by ring
    rw [hmul]
    exact D.mul_mem_right _ (Ideal.mem_inf.mp hNmem).1
  · have heq : d₀ + (t * Ideal.absNorm (D ⊓ m) : 𝓞 K) - 1 =
        (d₀ - 1) + (t * Ideal.absNorm (D ⊓ m) : 𝓞 K) := by ring
    rw [heq]
    apply m.add_mem hd₀m
    have hmul : (t * Ideal.absNorm (D ⊓ m) : 𝓞 K) =
        (Ideal.absNorm (D ⊓ m) : 𝓞 K) * (t : 𝓞 K) := by ring
    rw [hmul]
    exact m.mul_mem_right _ (Ideal.mem_inf.mp hNmem).2

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.PositiveDenominator
section








open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem positiveRayDenominator
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : Kˣ)
    (hx : ClassFieldTheory.IsRayCongruent (narrowIdealModulus K m hm) x) :
    ∃ a d : 𝓞 K, a ≠ 0 ∧ d ≠ 0 ∧
      (a : K) = (d : K) * (x : K) ∧ a - 1 ∈ m ∧ d - 1 ∈ m ∧
      (∀ φ : K →+* ℝ, 0 < φ (a : K)) ∧
      (∀ φ : K →+* ℝ, 0 < φ (d : K)) := by
  obtain ⟨D, hDne, hDmem⟩ := fieldDenominatorIdeal K (x : K)
  have hcop : D ⊔ m = ⊤ := rayDenominatorIdealCoprime K m hm x hx D hDmem
  obtain ⟨d, hdne, hdD, hdm, hdpos⟩ := positiveIdealCRT K D m hDne hm hcop
  obtain ⟨a, haeq⟩ := (hDmem d).mp hdD
  have hdK : (d : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hdne
  have haK : (a : K) ≠ 0 := by rw [haeq]; exact mul_ne_zero hdK x.ne_zero
  have hane : a ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mp haK
  let du : Kˣ := Units.mk0 (d : K) hdK
  let au : Kˣ := Units.mk0 (a : K) haK
  have hdu : ClassFieldTheory.IsRayCongruent (narrowIdealModulus K m hm) du :=
    (integralNarrowRayCongruence K m hm d hdK).mpr ⟨hdm, hdpos⟩
  have hdua : ClassFieldTheory.IsRayCongruent (narrowIdealModulus K m hm) (du * x) :=
    hdu.mul hx
  have heq : du * x = au := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, du, au]
    rw [haeq]
  have hau : ClassFieldTheory.IsRayCongruent (narrowIdealModulus K m hm) au :=
    heq ▸ hdua
  obtain ⟨ham, hapos⟩ := (integralNarrowRayCongruence K m hm a haK).mp hau
  exact ⟨a, d, hane, hdne, haeq, ham, hdm, hapos, hdpos⟩

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.FractionalIdealCharacterKernel
section







open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem rayFractionalCharacterKernel
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) :
    let μ := narrowIdealModulus K m hm
    let P := ClassFieldTheory.rayClassPrimeToIdeals μ
    let F := FractionalIdeal (nonZeroDivisors (𝓞 K)) K
    ∀ (f : P →* ℂˣ),
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ → I ⊔ m = ⊤ →
        ∀ J : P,
          ((J : ClassFieldTheory.NumberFieldFractionalIdealGroup K) : F) =
            (I : F) →
          (f J : ℂ) = χ I) →
      ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo μ ≤ f.ker := by
  intro μ P F f hf
  intro J hJ
  rw [MonoidHom.mem_ker]
  have hJmem : (J : ClassFieldTheory.NumberFieldFractionalIdealGroup K) ∈
      ClassFieldTheory.rayPrincipalIdealSubgroup μ := by
    have hJ' := hJ
    rw [ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo, Subgroup.mem_comap] at hJ'
    exact hJ'
  obtain ⟨x, hx, hJx⟩ :=
    (ClassFieldTheory.mem_rayPrincipalIdealSubgroup_iff μ
      (J : ClassFieldTheory.NumberFieldFractionalIdealGroup K)).1 hJmem
  obtain ⟨a, d, ha, hd, had, ha1, hd1, hapos, hdpos⟩ :=
    positiveRayDenominator K m hm x hx

  have hIa : Ideal.span ({a} : Set (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact ha
  have hId : Ideal.span ({d} : Set (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hd
  have hca : Ideal.span ({a} : Set (𝓞 K)) ⊔ m = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 K) = a - (a - 1) := by ring
    rw [h1]
    exact sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
      (Submodule.mem_sup_right ha1)
  have hcd : Ideal.span ({d} : Set (𝓞 K)) ⊔ m = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 K) = d - (d - 1) := by ring
    rw [h1]
    exact sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self d))
      (Submodule.mem_sup_right hd1)

  let Ja : P := rayIdealClassRepresentative K m hm (Ideal.span {a}) hIa hca
  let Jd : P := rayIdealClassRepresentative K m hm (Ideal.span {d}) hId hcd
  have hJa_coe : (Ja : ClassFieldTheory.NumberFieldFractionalIdealGroup K) =
      rayIdealFractionalIdeal K (Ideal.span {a}) hIa := rfl
  have hJd_coe : (Jd : ClassFieldTheory.NumberFieldFractionalIdealGroup K) =
      rayIdealFractionalIdeal K (Ideal.span {d}) hId := rfl
  have hJa_val : (((Ja : ClassFieldTheory.NumberFieldFractionalIdealGroup K) : F)) =
      ((Ideal.span {a} : Ideal (𝓞 K)) : F) := by
    rw [hJa_coe, rayIdealFractionalIdeal_coe]
  have hJd_val : (((Jd : ClassFieldTheory.NumberFieldFractionalIdealGroup K) : F)) =
      ((Ideal.span {d} : Ideal (𝓞 K)) : F) := by
    rw [hJd_coe, rayIdealFractionalIdeal_coe]

  have hfa : f Ja = 1 := by
    have h := hf (Ideal.span {a}) hIa hca Ja hJa_val
    rw [χ.map_span' a ha ha1 hapos] at h
    exact Units.val_eq_one.mp h
  have hfd : f Jd = 1 := by
    have h := hf (Ideal.span {d}) hId hcd Jd hJd_val
    rw [χ.map_span' d hd hd1 hdpos] at h
    exact Units.val_eq_one.mp h

  have hdK : (d : K) ≠ 0 := fun hzero =>
    hd (IsFractionRing.injective (𝓞 K) K (by simpa using hzero))
  have hdiv : (a : K) / (d : K) = (x : K) := by
    rw [had, mul_div_cancel_left₀ _ hdK]
  have hunit : toPrincipalIdeal (𝓞 K) K x =
      rayIdealFractionalIdeal K (Ideal.span {a}) hIa *
        (rayIdealFractionalIdeal K (Ideal.span {d}) hId)⁻¹ := by
    apply Units.ext
    rw [coe_toPrincipalIdeal, Units.val_mul, Units.val_inv_eq_inv_val,
      rayIdealFractionalIdeal_coe, rayIdealFractionalIdeal_coe,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← div_eq_mul_inv, FractionalIdeal.spanSingleton_div_spanSingleton, hdiv]
  have hJeq : J = Ja * Jd⁻¹ := by
    apply Subtype.ext
    rw [← hJx, Subgroup.coe_mul, Subgroup.coe_inv, hJa_coe, hJd_coe]
    exact hunit
  rw [hJeq, map_mul, map_inv, hfa, hfd]
  simp

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.FundamentalDomainIntegration
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Mechanical port of `LeanPool/Odlyzko/CompletedZeta/UnitFundamentalDomain.lean`
from https://github.com/LeanPool/lean-pool at exact revision
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3, ported to rc2).
Original copyright and author attribution are retained above. Released under
Apache 2.0; the full license is in the repository root `LICENSE`.
The only source changes are imports, module visibility syntax, and namespace.
-/

noncomputable section

open Finset MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.Units Set dirichletUnitTheorem

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding mixedEmbedding.fundamentalCone

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in

abbrev unitFundamentalParamSet (K : Type*) [Field K] [NumberField K] :
    Set (realSpace K) :=
  Set.univ.pi fun w ↦ if w = w₀ then Set.univ else Set.Ico 0 1

theorem measurableSet_unitFundamentalParamSet :
    MeasurableSet (unitFundamentalParamSet K) := by
  classical
  refine MeasurableSet.univ_pi fun _ ↦ ?_
  split_ifs
  · simp
  · simp

theorem mem_unitFundamentalParamSet_iff
    (x : realSpace K) :
    x ∈ unitFundamentalParamSet K ↔
      ∀ w, w ≠ w₀ → x w ∈ Set.Ico 0 1 := by simp

open scoped Classical in
open scoped Classical in
open scoped Classical in

def unitFloor (x : realSpace K) : InfinitePlace K → ℤ :=
  fun w ↦ if w = w₀ then 0 else ⌊x w⌋

open scoped Classical in

def unitCoordinateShift
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : realSpace K :=
  fun w ↦ if hw : w = w₀ then 0 else z ⟨w, hw⟩

open scoped Classical in

def fundamentalUnitForShift
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : (𝓞 K)ˣ :=
  ∏ i, fundSystem K (equivFinRank.symm i) ^ z i

theorem expMapBasis_add_unitCoordinateShift
    (x : realSpace K) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    expMapBasis (x + unitCoordinateShift z) =
      (fun w ↦ w (fundamentalUnitForShift z)) * expMapBasis x := by
  classical
  ext w
  rw [expMapBasis_apply', expMapBasis_apply']
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  have hradial :
      (x + unitCoordinateShift z) w₀ = x w₀ := by
    simp [unitCoordinateShift]
  have hcoord (i : {w : InfinitePlace K // w ≠ w₀}) :
      (x + unitCoordinateShift z) i = x i + (z i : ℝ) := by
    simp [unitCoordinateShift, i.prop]
  have hrpow (i : {w : InfinitePlace K // w ≠ w₀}) :
      w (fundSystem K (equivFinRank.symm i)) ^
          (x i + (z i : ℝ)) =
        w (fundSystem K (equivFinRank.symm i)) ^ x i *
          w (fundSystem K (equivFinRank.symm i)) ^ z i := by
    rw [Real.rpow_add_intCast]
    simp
  rw [hradial]
  simp_rw [hcoord, hrpow]
  rw [Finset.prod_mul_distrib]
  have hunit :
      w (fundamentalUnitForShift z) =
        ∏ i, w (fundSystem K (equivFinRank.symm i)) ^ z i := by
    rw [fundamentalUnitForShift, Units.coe_prod, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases z i <;> simp [zpow_negSucc, map_inv₀]
  grind

open scoped Classical in
open scoped Classical in

def unitFundamentalTranslate
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : Set (realSpace K) :=
  (fun x ↦ x - unitCoordinateShift z) ⁻¹' unitFundamentalParamSet K

theorem measurableSet_unitFundamentalTranslate
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    MeasurableSet (unitFundamentalTranslate z) :=
  (measurable_id.sub_const _)
    measurableSet_unitFundamentalParamSet

theorem mem_unitFundamentalTranslate_iff
    (x : realSpace K) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    x ∈ unitFundamentalTranslate z ↔
      (fun i : {w : InfinitePlace K // w ≠ w₀} ↦ unitFloor x i) = z := by
  rw [unitFundamentalTranslate, Set.mem_preimage,
    mem_unitFundamentalParamSet_iff]
  constructor
  · intro hx
    funext i
    have hi := hx i i.prop
    have hi' : x i - (z i : ℝ) ∈ Set.Ico 0 1 := by
      simpa [unitCoordinateShift, i.prop] using hi
    have hfloor :
        ⌊x i - (z i : ℝ)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr hi'
    simp only [Int.floor_sub_intCast] at hfloor
    simpa [unitFloor, i.prop] using sub_eq_zero.mp hfloor
  · intro hz w hw
    have hfloor := congr_fun hz ⟨w, hw⟩
    have hfloor' : ⌊x w⌋ = z ⟨w, hw⟩ := by
      simpa [unitFloor, hw] using hfloor
    have hshift :
        unitCoordinateShift z w = (z ⟨w, hw⟩ : ℝ) := by
      simp [unitCoordinateShift, hw]
    simp only [Pi.sub_apply, hshift]
    rw [← hfloor']
    simpa only [Int.fract] using
      (show Int.fract (x w) ∈ Set.Ico (0 : ℝ) 1 from
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

theorem pairwise_disjoint_unitFundamentalTranslate :
    Pairwise fun (z z' : {w : InfinitePlace K // w ≠ w₀} → ℤ) ↦
      Disjoint (unitFundamentalTranslate z) (unitFundamentalTranslate z') := by
  intro z z' hne
  rw [Set.disjoint_left]
  intro x hx hx'
  have hz := (mem_unitFundamentalTranslate_iff x z).mp hx
  have hz' := (mem_unitFundamentalTranslate_iff x z').mp hx'
  simp_all

theorem iUnion_unitFundamentalTranslate :
    ⋃ z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
      unitFundamentalTranslate z = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun i ↦ unitFloor x i,
    (mem_unitFundamentalTranslate_iff _ _).mpr rfl⟩

theorem unitFundamentalTranslate_eq_image
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    unitFundamentalTranslate z =
      (fun x ↦ x + unitCoordinateShift z) '' unitFundamentalParamSet K := by
  ext x
  constructor
  · intro hx
    refine ⟨x - unitCoordinateShift z, hx, ?_⟩
    simp
  · rintro ⟨y, hy, rfl⟩
    simpa [unitFundamentalTranslate] using hy

theorem setIntegral_unitFundamentalTranslate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E)
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (∫ x in unitFundamentalTranslate z, f x) =
      ∫ x in unitFundamentalParamSet K,
        f (x + unitCoordinateShift z) := by
  rw [unitFundamentalTranslate_eq_image]
  let e : realSpace K ≃ᵐ realSpace K :=
    MeasurableEquiv.addRight (unitCoordinateShift z)
  have he : MeasurePreserving e volume volume :=
    ⟨e.measurable, by
      simpa [e] using
        (map_add_right_eq_self volume (unitCoordinateShift z))⟩
  exact he.setIntegral_image_emb e.measurableEmbedding f
    (unitFundamentalParamSet K)

theorem integral_eq_tsum_setIntegral_unitFundamentalTranslate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E) (hf : Integrable f) :
    (∫ x, f x) =
      ∑' z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
        ∫ x in unitFundamentalTranslate z, f x := by
  calc
    (∫ x, f x) =
        ∫ x in ⋃ z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
          unitFundamentalTranslate z, f x := by
      rw [iUnion_unitFundamentalTranslate, setIntegral_univ]
    _ = _ := integral_iUnion measurableSet_unitFundamentalTranslate
      pairwise_disjoint_unitFundamentalTranslate (by
        rw [iUnion_unitFundamentalTranslate]
        simp_all)

theorem integral_eq_tsum_setIntegral_add_unitCoordinateShift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E) (hf : Integrable f) :
    (∫ x, f x) =
      ∑' z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
        ∫ x in unitFundamentalParamSet K,
          f (x + unitCoordinateShift z) := by
  rw [integral_eq_tsum_setIntegral_unitFundamentalTranslate f hf]
  congr 1
  funext z
  exact setIntegral_unitFundamentalTranslate f z

open scoped Classical in
theorem setIntegral_expMapBasis_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (realSpace K)} (hs : MeasurableSet s)
    (f : realSpace K → E) :
    (∫ q in expMapBasis '' s, f q) =
      ∫ x in s,
        (Real.exp (x w₀ * Module.finrank ℚ K) *
          (∏ w : {w : InfinitePlace K // IsComplex w},
            expMapBasis x w.1)⁻¹ *
          2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
            f (expMapBasis x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
    (injective_expMapBasis K).injOn]
  apply setIntegral_congr_fun hs
  intro x _
  change |(fderiv_expMapBasis K x).det| • f (expMapBasis x) = _
  rw [abs_det_fderiv_expMapBasis]

open scoped Classical in
theorem integrableOn_expMapBasis_image_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (realSpace K)} (hs : MeasurableSet s)
    (f : realSpace K → E) :
    IntegrableOn f (expMapBasis '' s) ↔
      IntegrableOn
        (fun x ↦
          (Real.exp (x w₀ * Module.finrank ℚ K) *
            (∏ w : {w : InfinitePlace K // IsComplex w},
              expMapBasis x w.1)⁻¹ *
            2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
              f (expMapBasis x))
        s := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
    (injective_expMapBasis K).injOn]
  apply integrableOn_congr_fun _ hs
  intro x _
  dsimp only
  rw [abs_det_fderiv_expMapBasis]

end DedekindZetaZeroFree.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.TorsionFreeDecomposition
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Mechanical port of `LeanPool/Odlyzko/CompletedZeta/UnitDecomposition.lean`
from https://github.com/LeanPool/lean-pool at exact revision
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3, ported to rc2).
Original copyright and author attribution are retained above. Released under
Apache 2.0; the full license is in the repository root `LICENSE`.
Source changes: imports, module visibility syntax, namespace, and additional
multiplication/inverse formulas below the original declarations.
-/

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.Units
  dirichletUnitTheorem

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding.fundamentalCone

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

def unitExponentReindex :
    (Fin (rank K) → ℤ) ≃
      ({w : InfinitePlace K // w ≠ w₀} → ℤ) where
  toFun f i := f (equivFinRank.symm i)
  invFun z i := z (equivFinRank i)
  left_inv f := by
    simp
  right_inv z := by
    simp

theorem fundamentalUnitForShift_unitExponentReindex
    (f : Fin (rank K) → ℤ) :
    fundamentalUnitForShift (unitExponentReindex K f) =
      ∏ i, fundSystem K i ^ f i := by
  classical
  exact (Fintype.prod_equiv
    (mixedEmbedding.fundamentalCone.equivFinRank (K := K))
    (fun i ↦ fundSystem K i ^ f i)
    (fun w ↦ fundSystem K (equivFinRank.symm w) ^
      unitExponentReindex K f w)
    (fun _ ↦ by simp [unitExponentReindex])).symm

noncomputable def unitDecompositionMap :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) →
      (𝓞 K)ˣ :=
  fun p ↦ p.1 * fundamentalUnitForShift p.2

theorem bijective_unitDecompositionMap :
    Function.Bijective (unitDecompositionMap K) := by
  classical
  constructor
  · rintro ⟨ζ, z⟩ ⟨ζ', z'⟩ h
    let f := (unitExponentReindex K).symm z
    let f' := (unitExponentReindex K).symm z'
    have hfund : fundamentalUnitForShift z =
        ∏ i, fundSystem K i ^ f i := by
      rw [← fundamentalUnitForShift_unitExponentReindex K f]
      simp [f]
    have hfund' : fundamentalUnitForShift z' =
        ∏ i, fundSystem K i ^ f' i := by
      rw [← fundamentalUnitForShift_unitExponentReindex K f']
      simp [f']
    have hu := exist_unique_eq_mul_prod K (unitDecompositionMap K (ζ, z))
    have h₁ : unitDecompositionMap K (ζ, z) =
        ζ * ∏ i, fundSystem K i ^ f i := by
      rw [unitDecompositionMap, hfund]
    have h₂ : unitDecompositionMap K (ζ, z) =
        ζ' * ∏ i, fundSystem K i ^ f' i := by
      calc
        unitDecompositionMap K (ζ, z) =
            unitDecompositionMap K (ζ', z') := h
        _ = ζ' * ∏ i, fundSystem K i ^ f' i := by
          rw [unitDecompositionMap, hfund']
    have hp : (ζ, f) = (ζ', f') := hu.unique h₁ h₂
    apply Prod.ext
    · simp_all
    · apply (unitExponentReindex K).symm.injective
      grind
  · intro u
    obtain ⟨⟨ζ, f⟩, hu, _⟩ := exist_unique_eq_mul_prod K u
    refine ⟨(ζ, unitExponentReindex K f), ?_⟩
    rw [unitDecompositionMap,
      fundamentalUnitForShift_unitExponentReindex]
    simp_all

open scoped Classical in

def unitDecompositionEquiv :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃
      (𝓞 K)ˣ :=
  Equiv.ofBijective (unitDecompositionMap K)
    (bijective_unitDecompositionMap K)

@[simp]
theorem unitDecompositionEquiv_apply
    (p : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ)) :
    unitDecompositionEquiv K p =
      p.1 * fundamentalUnitForShift p.2 :=
  rfl

@[simp]
theorem fundamentalUnitForShift_zero :
    fundamentalUnitForShift (K := K) 0 = 1 := by
  classical
  simp [fundamentalUnitForShift]

theorem fundamentalUnitForShift_add
    (z z' : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    fundamentalUnitForShift (z + z') =
      fundamentalUnitForShift z * fundamentalUnitForShift z' := by
  classical
  simp [fundamentalUnitForShift, zpow_add, Finset.prod_mul_distrib]

@[simp]
theorem fundamentalUnitForShift_neg
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    fundamentalUnitForShift (-z) = (fundamentalUnitForShift z)⁻¹ := by
  classical
  simp [fundamentalUnitForShift, Finset.prod_inv_distrib]

@[simp]
theorem unitDecompositionEquiv_symm_apply_mul
    (ζ : torsion K) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (unitDecompositionEquiv K).symm (ζ * fundamentalUnitForShift z) =
      (ζ, z) := by
  exact (unitDecompositionEquiv K).symm_apply_apply (ζ, z)

@[simp]
theorem unitDecompositionEquiv_symm_apply_fundamentalUnitForShift
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (unitDecompositionEquiv K).symm (fundamentalUnitForShift z) = (1, z) := by
  simpa using unitDecompositionEquiv_symm_apply_mul K 1 z

theorem unitDecompositionEquiv_mul
    (p q : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ)) :
    unitDecompositionEquiv K (p.1 * q.1, p.2 + q.2) =
      unitDecompositionEquiv K p * unitDecompositionEquiv K q := by
  simp only [unitDecompositionEquiv_apply, fundamentalUnitForShift_add,
    Subgroup.coe_mul]
  ac_rfl

@[simp]
theorem unitDecompositionEquiv_symm_mul (u v : (𝓞 K)ˣ) :
    (unitDecompositionEquiv K).symm (u * v) =
      (((unitDecompositionEquiv K).symm u).1 *
        ((unitDecompositionEquiv K).symm v).1,
       ((unitDecompositionEquiv K).symm u).2 +
        ((unitDecompositionEquiv K).symm v).2) := by
  apply (unitDecompositionEquiv K).injective
  simp only [Equiv.apply_symm_apply, unitDecompositionEquiv_mul]

end DedekindZetaZeroFree.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.UnitSlabRadialAngularIntegration
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Port of `LeanPool/Odlyzko/CompletedZeta/UnitSlabTranslation.lean`,
`UnitSlabRadial.lean`, and `UnitSlabRadialIntegral.lean` from
https://github.com/LeanPool/lean-pool at exact revision
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3, ported to rc2).
Original copyright and author attribution are retained above. Released under
Apache 2.0; full license: repository root `LICENSE`.
Source changes are imports, module visibility syntax, and namespace.
-/

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units Set
  dirichletUnitTheorem

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open DedekindZetaZeroFree.Theta
open mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

open Classical in

noncomputable def unitCoordinateShiftHom :
    ({w : InfinitePlace K // w ≠ w₀} → ℤ) →+
      mixedEmbedding.realSpace K where
  toFun := unitCoordinateShift
  map_zero' := by
    ext w
    by_cases hw : w = w₀ <;> simp [unitCoordinateShift, hw]
  map_add' z z' := by
    ext w
    by_cases hw : w = w₀ <;> simp [unitCoordinateShift, hw]

open Classical in
@[simp]
theorem unitCoordinateShiftHom_apply
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    unitCoordinateShiftHom (K := K) z = unitCoordinateShift z :=
  rfl

open Classical in

noncomputable def unitCoordinateLattice :
    AddSubgroup (mixedEmbedding.realSpace K) :=
  (unitCoordinateShiftHom (K := K)).range

open Classical in
theorem unitCoordinateShift_mem_lattice
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    unitCoordinateShift z ∈ unitCoordinateLattice (K := K) :=
  ⟨z, rfl⟩

open Classical in
noncomputable instance countable_unitCoordinateLattice :
    Countable (unitCoordinateLattice (K := K)) :=
  Function.Surjective.countable
    (f := fun z : {w : InfinitePlace K // w ≠ w₀} → ℤ ↦
      (⟨unitCoordinateShift z, unitCoordinateShift_mem_lattice z⟩ :
        unitCoordinateLattice (K := K)))
    (by
      intro g
      obtain ⟨z, hz⟩ := g.prop
      refine ⟨z, Subtype.ext ?_⟩
      simpa using hz)

open Classical in

def unitAngularParamSet (K : Type*) [Field K] [NumberField K] :
    Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
  Set.univ.pi fun _ ↦ Ico 0 1

open Classical in
theorem measurableSet_unitAngularParamSet :
    MeasurableSet (unitAngularParamSet K) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

open Classical in

def unitRadialAngularEquiv :
    mixedEmbedding.realSpace K ≃ᵐ
      (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)) where
  toFun y := (y w₀, fun w ↦ y w)
  invFun p w := if hw : w = w₀ then p.1 else p.2 ⟨w, hw⟩
  left_inv y := by
    ext w
    by_cases hw : w = w₀ <;> simp [hw]
  right_inv p := by
    rcases p with ⟨a, u⟩
    apply Prod.ext
    · simp
    · funext w
      simp [w.prop]
  measurable_toFun :=
    (measurable_pi_apply w₀).prodMk (measurable_pi_lambda fun w ↦ measurable_pi_apply w.val)
  measurable_invFun := by
    apply measurable_pi_lambda
    intro w
    change Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      if hw : w = w₀ then p.1 else p.2 ⟨w, hw⟩)
    by_cases hw : w = w₀
    · simpa [hw] using
        (measurable_fst : Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.1))
    · simpa only [dif_neg hw, Function.comp_def] using
        ((measurable_pi_apply (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
          (measurable_snd : Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.2)))

open Classical in

def unitSlabCoordinates (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedEmbedding.realSpace K :=
  (unitRadialAngularEquiv (K := K)).symm (a, u)

open Classical in
@[simp] theorem unitSlabCoordinates_apply_w₀
    (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    unitSlabCoordinates a u w₀ = a := by
  simp [unitSlabCoordinates, unitRadialAngularEquiv]

open Classical in
@[simp] theorem unitSlabCoordinates_apply_ne
    (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ)
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    unitSlabCoordinates a u w = u w := by
  simp [unitSlabCoordinates, unitRadialAngularEquiv, w.prop]

open Classical in
theorem measurePreserving_unitRadialAngularEquiv :
    MeasurePreserving (unitRadialAngularEquiv (K := K)) volume
      ((volume : Measure ℝ).prod
        (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
  letI : Fintype {w : InfinitePlace K // w = w₀} := Unique.fintype
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ)
    (fun w ↦ w = w₀)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ)
    (fun w ↦ w = w₀)
  rw [Measure.volume_eq_prod] at he
  have hf := (volume_preserving_funUnique {w : InfinitePlace K // w = w₀} ℝ).prod
    (MeasurePreserving.id (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
  have he' : MeasurePreserving e volume
      ((volume : Measure ({w : InfinitePlace K // w = w₀} → ℝ)).prod
        (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
    convert he using 1 <;> congr 4 <;> exact Subsingleton.elim _ _
  have hdefault : (default : {w : InfinitePlace K // w = w₀}).val = w₀ :=
    (default : {w : InfinitePlace K // w = w₀}).prop
  simpa [unitRadialAngularEquiv, e, Function.comp_def,
    MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique,
    MeasurableEquiv.piUnique, Equiv.piEquivPiSubtypeProd, Prod.map, hdefault] using hf.comp he'

open Classical in
theorem unitRadialAngularEquiv_image_radialSlab (s : Set ℝ) :
    (unitRadialAngularEquiv (K := K)) ''
      (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
        s ×ˢ unitAngularParamSet K := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  ext p
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_prod]
  change ((unitSlabCoordinates p.1 p.2 ∈ unitFundamentalParamSet K) ∧
    unitSlabCoordinates p.1 p.2 w₀ ∈ s) ↔ _
  rw [unitSlabCoordinates_apply_w₀, mem_unitFundamentalParamSet_iff]
  have hunit : (∀ w : InfinitePlace K, w ≠ w₀ →
      unitSlabCoordinates p.1 p.2 w ∈ Ico (0 : ℝ) 1) ↔ p.2 ∈ unitAngularParamSet K := by
    constructor
    · intro h
      change ∀ w ∈ Set.univ, p.2 w ∈ Ico (0 : ℝ) 1
      intro w _
      simpa using h w w.prop
    · intro h w hw
      have h' : ∀ i : {w : InfinitePlace K // w ≠ w₀}, p.2 i ∈ Ico (0 : ℝ) 1 := by
        simpa [unitAngularParamSet] using h
      simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using h' ⟨w, hw⟩
  rw [hunit, and_comm]

open Classical in

theorem integrableOn_radialSlab_iff
    {E : Type*} [NormedAddCommGroup E]
    (f : mixedEmbedding.realSpace K → E) (s : Set ℝ) :
    IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) ↔
      IntegrableOn (fun p ↦ unitSlabCoordinates (K := K) p.1 p.2 |> f)
        (s ×ˢ unitAngularParamSet K)
        ((volume : Measure ℝ).prod
          (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
  let e := unitRadialAngularEquiv (K := K)
  have he := measurePreserving_unitRadialAngularEquiv (K := K)
  have hpre : e.symm ⁻¹' (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
      s ×ˢ unitAngularParamSet K := by
    rw [← MeasurableEquiv.image_eq_preimage_symm]
    exact unitRadialAngularEquiv_image_radialSlab s
  have h := (he.symm e).integrableOn_comp_preimage e.symm.measurableEmbedding
    (f := f) (s := unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
  rw [hpre] at h
  exact h.symm

open Classical in

theorem setIntegral_radialSlab_eq_radialAngular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : mixedEmbedding.realSpace K → E) (s : Set ℝ)
    (hf : IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})) :
    (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f y) =
      ∫ a in s, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
  let e := unitRadialAngularEquiv (K := K)
  have he := measurePreserving_unitRadialAngularEquiv (K := K)
  have hchange := he.setIntegral_image_emb e.measurableEmbedding
    (fun p ↦ f (e.symm p)) (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
  rw [unitRadialAngularEquiv_image_radialSlab] at hchange
  change (∫ p in s ×ˢ unitAngularParamSet K, f (e.symm p)
    ∂(volume : Measure ℝ).prod (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) =
    (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f (e.symm (e y))) at hchange
  simp only [MeasurableEquiv.symm_apply_apply] at hchange
  rw [← hchange]
  exact setIntegral_prod (fun p ↦ f (e.symm p)) ((integrableOn_radialSlab_iff f s).mp hf)

open Classical in

theorem setIntegral_unitFundamentalParamSet_eq_radialAngular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : mixedEmbedding.realSpace K → E)
    (hf : IntegrableOn f (unitFundamentalParamSet K)) :
    (∫ y in unitFundamentalParamSet K, f y) =
      ∫ a : ℝ, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
  simpa using setIntegral_radialSlab_eq_radialAngular f Set.univ (by simpa using hf)

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.IdealElementDecomposition
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original sources: LeanPool/Odlyzko/CompletedZeta/IdealElementDecomposition.lean;
the signature-general prefix of ConeGaussianIntegral.lean;
the idealSetElement_injective lemma of ConeGaussianInterchange.lean; and
the idealSetIntNorm definition of FundamentalConeSeries.lean.
Modifications: renamed namespace, replaced local imports, removed rc3 module
visibility syntax, and ported decomposition proofs.
Full upstream Apache-2.0 license: LICENSE.
-/

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding mixedEmbedding.fundamentalCone

variable (K : Type*) [Field K] [NumberField K]

def idealSetIntNorm (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : ℕ :=
  intNorm (idealSetEquiv K J a).val

noncomputable def idealSetElement
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : K :=
  (preimageOfMemIntegerSet (idealSetEquiv K J a).val : 𝓞 K)

theorem idealSetElement_ne_zero
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetElement K J a ≠ 0 := by
  rw [idealSetElement]
  simp

theorem absNorm_idealSetElement
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    (((|Algebra.norm ℚ (idealSetElement K J a)| : ℚ) : ℝ)) =
      idealSetIntNorm K J a := by
  calc
    (((|Algebra.norm ℚ (idealSetElement K J a)| : ℚ) : ℝ)) =
        mixedEmbedding.norm (mixedEmbedding K (idealSetElement K J a)) := by simp
    _ = mixedEmbedding.norm (a : mixedSpace K) := by
      rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
        idealSetEquiv_apply]
    _ = idealSetIntNorm K J a := by
      rw [idealSetIntNorm, intNorm_idealSetEquiv_apply]

theorem idealSetElement_injective (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealSetElement K J) := by
  intro a b hab
  apply Subtype.ext
  calc
    (a : mixedSpace K) =
        mixedEmbedding K (idealSetElement K J a) := by
      rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
        idealSetEquiv_apply]
    _ = mixedEmbedding K (idealSetElement K J b) := congrArg _ hab
    _ = (b : mixedSpace K) := by
      rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
        idealSetEquiv_apply]

open Classical in

abbrev unitShiftIndex :=
  {w : InfinitePlace K // w ≠ w₀} → ℤ

open Classical in

abbrev nonzeroIdealElement (J : (Ideal (𝓞 K))⁰) :=
  {x : 𝓞 K // (x : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ∧ x ≠ 0}

open Classical in

noncomputable def idealSetInteger
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : 𝓞 K :=
  preimageOfMemIntegerSet (idealSetEquiv K J a).val

open Classical in
theorem idealSetInteger_mem
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetInteger K J a ∈ (J : Ideal (𝓞 K)) := by
  exact (idealSetEquiv K J a).prop

open Classical in
theorem idealSetInteger_ne_zero
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetInteger K J a ≠ 0 := by
  exact mem_nonZeroDivisors_iff_ne_zero.mp
    (preimageOfMemIntegerSet (idealSetEquiv K J a).val).2

open Classical in
theorem idealSetInteger_injective (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealSetInteger K J) := by
  intro a b hab
  apply idealSetElement_injective K J
  exact congrArg (fun x : 𝓞 K ↦ (x : K)) hab

open Classical in

noncomputable def idealElementDecompositionMap
    (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K → nonzeroIdealElement K J :=
  fun p ↦
    ⟨((fundamentalUnitForShift p.2)⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J p.1,
      (J : Ideal (𝓞 K)).mul_mem_left _
        (idealSetInteger_mem K J p.1),
      mul_ne_zero (Units.ne_zero _) (idealSetInteger_ne_zero K J p.1)⟩

open Classical in
@[simp]
theorem idealElementDecompositionMap_coe
    (J : (Ideal (𝓞 K))⁰) (p : idealSet K J × unitShiftIndex K) :
    ((idealElementDecompositionMap K J p : 𝓞 K) : K) =
      (((fundamentalUnitForShift p.2)⁻¹ : (𝓞 K)ˣ) : K) *
        idealSetElement K J p.1 := by
  rfl

open Classical in
theorem injective_idealElementDecompositionMap
    (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealElementDecompositionMap K J) := by
  rintro ⟨a, z⟩ ⟨a', z'⟩ h
  have hval := congrArg
    (fun t : nonzeroIdealElement K J ↦ (t : 𝓞 K)) h
  change
    ((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J a =
      ((fundamentalUnitForShift z')⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J a' at hval
  let v : (𝓞 K)ˣ :=
    fundamentalUnitForShift z' * (fundamentalUnitForShift z)⁻¹
  have haeq :
      (v : 𝓞 K) * idealSetInteger K J a =
        idealSetInteger K J a' := by
    calc
      (v : 𝓞 K) * idealSetInteger K J a =
          (fundamentalUnitForShift z' : 𝓞 K) *
            (((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) *
              idealSetInteger K J a) := by
        simp only [v, Units.val_mul]
        ring
      _ = (fundamentalUnitForShift z' : 𝓞 K) *
            (((fundamentalUnitForShift z')⁻¹ : (𝓞 K)ˣ) *
              idealSetInteger K J a') := congrArg _ hval
      _ = idealSetInteger K J a' := by simp
  have haembed :
      mixedEmbedding K ((idealSetInteger K J a : 𝓞 K) : K) =
        (a : mixedSpace K) := by
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
  have haembed' :
      mixedEmbedding K ((idealSetInteger K J a' : 𝓞 K) : K) =
        (a' : mixedSpace K) := by
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
  have hsmul : v • (a : mixedSpace K) = (a' : mixedSpace K) := by
    rw [unitSMul_smul]
    grind
  have hv : v ∈ torsion K :=
    (unit_smul_mem_iff_mem_torsion a.prop.1 v).mp
      (hsmul ▸ a'.prop.1)
  have hvshift :
      v = fundamentalUnitForShift (z' + -z) := by
    rw [fundamentalUnitForShift_add,
      fundamentalUnitForShift_neg]
  have hp :
      ((⟨v, hv⟩ : torsion K), (0 : unitShiftIndex K)) =
        (1, z' + -z) := by
    apply (unitDecompositionEquiv K).injective
    simp_all
  have : z' = z := by grind
  subst z'
  apply Prod.ext
  · apply idealSetInteger_injective K J
    exact mul_left_cancel₀ (Units.ne_zero _) hval
  · simp

open Classical in
theorem surjective_idealElementDecompositionMap
    (J : (Ideal (𝓞 K))⁰) :
    Function.Surjective (idealElementDecompositionMap K J) := by
  intro x
  have hxemb :
      mixedEmbedding K ((x : 𝓞 K) : K) ≠ 0 := by
    exact (map_ne_zero_iff (mixedEmbedding K)
      (mixedEmbedding_injective K)).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
  have hxnorm :
      mixedEmbedding.norm
          (mixedEmbedding K ((x : 𝓞 K) : K)) ≠ 0 :=
    (norm_eq_zero_iff'
      (Set.mem_range_self ((x : 𝓞 K) : K))).not.mpr hxemb
  obtain ⟨u, hu⟩ :=
    exists_unit_smul_mem hxnorm
  let a : idealSet K J :=
    ⟨u • mixedEmbedding K ((x : 𝓞 K) : K),
      mem_idealSet.mpr
        ⟨hu, ⟨(u : 𝓞 K) * x,
          (J : Ideal (𝓞 K)).mul_mem_left _ x.prop.1, by
            simp⟩⟩⟩
  have haInteger :
      idealSetInteger K J a = (u : 𝓞 K) * x := by
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
    change u • mixedEmbedding K ((x : 𝓞 K) : K) =
      mixedEmbedding K (((u : 𝓞 K) * x : 𝓞 K) : K)
    simp
  let p := (unitDecompositionEquiv K).symm u
  let ζ : torsion K := p.1
  let z : unitShiftIndex K := p.2
  have huDecomp :
      (ζ : (𝓞 K)ˣ) * fundamentalUnitForShift z = u := by
    have hp := (unitDecompositionEquiv K).apply_symm_apply u
    change unitDecompositionEquiv K (ζ, z) = u at hp
    simp_all
  have hζinv : ((ζ : (𝓞 K)ˣ)⁻¹) ∈ torsion K :=
    (torsion K).inv_mem ζ.prop
  let b : idealSet K J :=
    ⟨((ζ : (𝓞 K)ˣ)⁻¹) • (a : mixedSpace K),
      mem_idealSet.mpr
        ⟨torsion_smul_mem_of_mem a.prop.1 hζinv,
          ⟨(↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
              idealSetInteger K J a,
            (J : Ideal (𝓞 K)).mul_mem_left _
              (idealSetInteger_mem K J a), by
              rw [unitSMul_smul]
              push_cast
              rw [map_mul]
              rw [idealSetInteger,
                mixedEmbedding_preimageOfMemIntegerSet,
                idealSetEquiv_apply]⟩⟩⟩
  have hbInteger :
      idealSetInteger K J b =
        (↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          idealSetInteger K J a := by
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
    change ((ζ : (𝓞 K)ˣ)⁻¹) • (a : mixedSpace K) =
      mixedEmbedding K
        ((((↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          idealSetInteger K J a : 𝓞 K) : K))
    rw [unitSMul_smul]
    push_cast
    rw [map_mul]
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
  refine ⟨(b, z), ?_⟩
  apply Subtype.ext
  change
    ((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J b = x
  rw [hbInteger, haInteger, ← huDecomp]
  calc
    (↑((fundamentalUnitForShift z)⁻¹) : 𝓞 K) *
        ((↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          (((ζ : (𝓞 K)ˣ) : 𝓞 K) *
            (fundamentalUnitForShift z : 𝓞 K) * x)) =
      ((↑((fundamentalUnitForShift z)⁻¹) : 𝓞 K) *
          (↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          ((ζ : (𝓞 K)ˣ) : 𝓞 K) *
          (fundamentalUnitForShift z : 𝓞 K)) * x := by ring
    _ = x := by simp

open Classical in

noncomputable def idealElementDecompositionEquiv
    (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
  Equiv.ofBijective (idealElementDecompositionMap K J)
    ⟨injective_idealElementDecompositionMap K J,
      surjective_idealElementDecompositionMap K J⟩

open Classical in
@[simp]
theorem idealElementDecompositionEquiv_apply
    (J : (Ideal (𝓞 K))⁰)
    (p : idealSet K J × unitShiftIndex K) :
    idealElementDecompositionEquiv K J p =
      idealElementDecompositionMap K J p := by
  rfl

open Classical in

def unitShiftNegEquiv : unitShiftIndex K ≃ unitShiftIndex K where
  toFun z := -z
  invFun z := -z
  left_inv z := neg_neg z
  right_inv z := neg_neg z

open Classical in

noncomputable def idealElementMulDecompositionEquiv
    (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
  (Equiv.prodCongr (Equiv.refl _) (unitShiftNegEquiv K)).trans
    (idealElementDecompositionEquiv K J)

open Classical in
@[simp]
theorem idealElementMulDecompositionEquiv_coe
    (J : (Ideal (𝓞 K))⁰)
    (p : idealSet K J × unitShiftIndex K) :
    (((idealElementMulDecompositionEquiv K J p :
        nonzeroIdealElement K J) : 𝓞 K) : K) =
      ((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) *
        idealSetElement K J p.1 := by
  change
    (((idealElementDecompositionEquiv K J (p.1, -p.2) :
        nonzeroIdealElement K J) : 𝓞 K) : K) = _
  simp

theorem countable_idealSet (J : (Ideal (𝓞 K))⁰) : Countable (idealSet K J) := by
  haveI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  exact (idealSetInteger_injective K J).countable

theorem countable_nonzeroIdealElement (J : (Ideal (𝓞 K))⁰) :
    Countable (nonzeroIdealElement K J) := by
  haveI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  infer_instance

end DedekindZetaZeroFree.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.MixedThetaDefinitions
section








noncomputable section

open Classical MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

abbrev Angular := {v : InfinitePlace K // v ≠ w₀} → ℝ

def angularLift (u : Angular K) : mixedEmbedding.realSpace K :=
  fun v ↦ if h : v = w₀ then 0 else u ⟨v, h⟩

def radialLift (a : ℝ) : mixedEmbedding.realSpace K :=
  fun v ↦ if v = w₀ then a else 0

def angularCube : Set (Angular K) :=
  Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1)

def mixedThetaCovolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
    Real.sqrt |(discr K : ℝ)|

def mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) : InfinitePlace K → ℝ :=
  expMapBasis (angularLift K u +
    radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
      (Module.finrank ℚ K : ℝ)))

def mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) : ℂ :=
  fractionalShapeIdealTheta K I (mixedThetaShape K I t u)
    (fun v ↦ ne_of_gt (expMapBasis_pos _ v))

def mixedAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in angularCube K, mixedRadialTheta K I t u

def mixedNegAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in angularCube K, mixedRadialTheta K I t (-u)

def alpha : ℝ :=
  (2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K /
    (torsionOrder K : ℝ)

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.IdealClassConeSeries
section







/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original sources: LeanPool/Odlyzko/CompletedZeta/FundamentalConeSeries.lean and
LeanPool/Odlyzko/CompletedZeta/ClassRepresentatives.lean.
Modifications: local imports and namespace, removal of module visibility syntax,
restriction to ordinary ideal/cone counting and series, and porting of the upstream
proofs. The already landed ideal series/convergence are imported, not copied.
The upstream idealSetIntNorm definition is reused from VendorIdealElementDecomposition.
Full upstream Apache-2.0 license: LICENSE.
-/

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.Units Submodule
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding fundamentalCone
open DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

abbrev idealSetIntNorm (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : ℕ :=
  DedekindZetaZeroFree.Theta.idealSetIntNorm K J a

def principalIdealNormCount (J : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
      absNorm (I : Ideal (𝓞 K)) = n}

def fundamentalConeNormCount (J : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  Nat.card {a : idealSet K J //
    mixedEmbedding.norm (a : mixedSpace K) = n}

theorem idealSetIntNorm_eq_norm
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    ((idealSetIntNorm K J a : ℝ)) = mixedEmbedding.norm (a : mixedSpace K) :=
  intNorm_idealSetEquiv_apply a

noncomputable def idealSetIntNormFiberEquiv
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    {a : idealSet K J // idealSetIntNorm K J a = n} ≃
      {a : idealSet K J //
        mixedEmbedding.norm (a : mixedSpace K) = n} :=
  Equiv.subtypeEquivRight fun a ↦ by
    rw [← idealSetIntNorm_eq_norm K J a]
    exact_mod_cast Iff.rfl

private theorem finite_idealSetIntNorm_fiber
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Finite {a : idealSet K J // idealSetIntNorm K J a = n} := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2.2⟩
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  let : Finite
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} :=
    Finite.of_injective f hf
  exact Finite.of_equiv _
    ((idealSetEquivNorm K J n).symm.trans
      (idealSetIntNormFiberEquiv K J n).symm)

theorem fundamentalConeNormCount_eq_natCard_idealSetIntNorm
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    fundamentalConeNormCount K J n =
      Nat.card {a : idealSet K J // idealSetIntNorm K J a = n} := by
  rw [fundamentalConeNormCount]
  exact (Nat.card_congr (idealSetIntNormFiberEquiv K J n)).symm

theorem idealSetIntNorm_ne_zero
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetIntNorm K J a ≠ 0 := by
  have hpos := fundamentalCone.norm_pos_of_mem a.prop.1
  rw [← idealSetIntNorm_eq_norm K J a] at hpos
  intro h
  rw [h] at hpos
  exact absurd hpos (by norm_num)

theorem fundamentalConeNormCount_eq_torsion_mul
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    fundamentalConeNormCount K J n =
      principalIdealNormCount K J n * torsionOrder K := by
  rw [fundamentalConeNormCount, principalIdealNormCount, torsionOrder,
    ← Nat.card_prod]
  exact Nat.card_congr (idealSetEquivNorm K J n)

theorem principalIdealNormCount_le_idealNormCount
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    principalIdealNormCount K J n ≤ idealNormCount K n := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  rw [principalIdealNormCount, idealNormCount]
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2.2⟩
  exact Nat.card_le_card_of_injective f fun I I' h ↦ by
    grind

def principalIdealZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (principalIdealNormCount K J n : ℂ)) s

def fundamentalConeZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) s

theorem lSeriesSummable_principalIdealNormCount
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (principalIdealNormCount K J n : ℂ)) s := by
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded (lSeriesSummable_idealNormCount K hs).norm ?_
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn.ne', norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast principalIdealNormCount_le_idealNormCount K J n)
    (norm_nonneg _)

theorem lSeriesSummable_fundamentalConeNormCount
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) s := by
  have hcoeff :
      (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) =
        (torsionOrder K : ℂ) •
          (fun n ↦ (principalIdealNormCount K J n : ℂ)) := by
    funext n
    rw [fundamentalConeNormCount_eq_torsion_mul]
    simp [Pi.smul_apply, Nat.cast_mul, mul_comm]
  rw [hcoeff]
  exact (lSeriesSummable_principalIdealNormCount K J hs).smul _

theorem summable_idealSet_inverseNormPower
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun a : idealSet K J ↦
      ((idealSetIntNorm K J a : ℂ) ^ (-s))) := by
  let (n : ℕ) :
      Finite {a : idealSet K J // idealSetIntNorm K J a = n} :=
    finite_idealSetIntNorm_fiber K J n
  apply summable_inversePower_of_lSeriesSummable_fiberCard
    (idealSetIntNorm K J) (idealSetIntNorm_ne_zero K J)
  convert lSeriesSummable_fundamentalConeNormCount K J hs using 1
  funext n
  rw [fundamentalConeNormCount_eq_natCard_idealSetIntNorm]

theorem hasSum_idealSet_inverseNormPower
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J ↦
      ((idealSetIntNorm K J a : ℂ) ^ (-s)))
      (fundamentalConeZeta K J s) := by
  let (n : ℕ) :
      Finite {a : idealSet K J // idealSetIntNorm K J a = n} :=
    finite_idealSetIntNorm_fiber K J n
  have h := hasSum_inversePower_eq_lSeries_fiberCard
    (idealSetIntNorm K J) (idealSetIntNorm_ne_zero K J)
    (summable_idealSet_inverseNormPower K J hs)
  simpa only [fundamentalConeZeta,
    ← fundamentalConeNormCount_eq_natCard_idealSetIntNorm] using h

theorem fundamentalConeZeta_eq_torsion_mul_principalIdealZeta
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    fundamentalConeZeta K J s =
      (torsionOrder K : ℂ) * principalIdealZeta K J s := by
  have hcoeff :
      (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) =
        (torsionOrder K : ℂ) •
          (fun n ↦ (principalIdealNormCount K J n : ℂ)) := by
    funext n
    rw [fundamentalConeNormCount_eq_torsion_mul]
    simp [Pi.smul_apply, Nat.cast_mul, mul_comm]
  rw [fundamentalConeZeta, hcoeff, LSeries_smul, principalIdealZeta]

open Classical in

def classIdealNormCount (C : ClassGroup (𝓞 K)) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n}

open Classical in

def partialDedekindZeta (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (classIdealNormCount K C n : ℂ)) s

open Classical in
noncomputable def idealNormFiberEquivNonzero
    {n : ℕ} (hn : n ≠ 0) :
    {I : Ideal (𝓞 K) // absNorm I = n} ≃
      {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} where
  toFun I :=
    ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun hI ↦
      hn <| I.2.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hI)⟩, I.2⟩
  invFun I := ⟨I.1.1, I.2⟩
  left_inv I := by simp
  right_inv I := by
    simp

open Classical in

theorem sum_classIdealNormCount {n : ℕ} (hn : n ≠ 0) :
    ∑ C : ClassGroup (𝓞 K), classIdealNormCount K C n =
      idealNormCount K n := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let : Fintype {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofEquiv _ (idealNormFiberEquivNonzero K hn)
  let e := fun C : ClassGroup (𝓞 K) ↦
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ absNorm (I : Ideal (𝓞 K)) = n)
      (fun I ↦ ClassGroup.mk0 I = C)).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_comm)
  calc
    _ = ∑ C : ClassGroup (𝓞 K),
        Nat.card {I : {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) = n} //
            ClassGroup.mk0 I.1 = C} := by
      apply Finset.sum_congr rfl
      intro C _
      exact (Nat.card_congr (e C)).symm
    _ = Nat.card
        (Σ C : ClassGroup (𝓞 K),
          {I : {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) = n} //
              ClassGroup.mk0 I.1 = C}) := Nat.card_sigma.symm
    _ = Nat.card {I : (Ideal (𝓞 K))⁰ //
        absNorm (I : Ideal (𝓞 K)) = n} :=
      Nat.card_congr
        (Equiv.sigmaFiberEquiv
          (fun I : {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) = n} ↦ ClassGroup.mk0 I.1))
    _ = idealNormCount K n := by
      rw [idealNormCount]
      exact Nat.card_congr (idealNormFiberEquivNonzero K hn).symm

open Classical in

theorem classIdealNormCount_le_idealNormCount
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    classIdealNormCount K C n ≤ idealNormCount K n := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  rw [classIdealNormCount, idealNormCount]
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2⟩
  exact Nat.card_le_card_of_injective f fun I I' h ↦ by
    grind

open Classical in

theorem lSeriesSummable_classIdealNormCount
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (classIdealNormCount K C n : ℂ)) s := by
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded (lSeriesSummable_idealNormCount K hs).norm ?_
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn.ne', norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast classIdealNormCount_le_idealNormCount K C n)
    (norm_nonneg _)

open Classical in
def classIdealNormFiberEquiv
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    {I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
      absNorm (I.1 : Ideal (𝓞 K)) = n} ≃
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} :=
  Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 I = C)
    (fun I ↦ absNorm (I : Ideal (𝓞 K)) = n)

noncomputable instance finite_classIdealNormFiber
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    Finite
      {I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
        absNorm (I.1 : Ideal (𝓞 K)) = n} := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2⟩
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  let : Finite
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} :=
    Finite.of_injective f hf
  exact Finite.of_equiv _
    (classIdealNormFiberEquiv K C n).symm

open Classical in
private theorem summable_inverseNormPower_inverseIdealClass
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    Summable
      (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
        ((absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s))) :=
  by
    let f :
        {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} →
          Ideal (𝓞 K) :=
      fun I ↦ I.1.1
    have hf : Function.Injective f := fun I I' h ↦ by
      grind
    have hsum :=
      (summable_idealInverseNormPower K hs).comp_injective hf
    apply hsum.congr
    intro I
    change idealInverseNormPower K s (f I) =
      ((absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s))
    rw [idealInverseNormPower_of_ne_zero K s]
    change (I.1 : Ideal (𝓞 K)) ≠ 0
    exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2

open Classical in

theorem hasSum_inverseIdealClass_inverseNormPower
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
        ((absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (partialDedekindZeta K C s) := by
  let ν :
      {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} → ℕ :=
    fun I ↦ absNorm (I.1 : Ideal (𝓞 K))
  have hν (I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}) :
      ν I ≠ 0 :=
    absNorm_ne_zero_of_nonZeroDivisors I.1
  have h := hasSum_inversePower_eq_lSeries_fiberCard ν hν
    (summable_inverseNormPower_inverseIdealClass K C hs)
  have hcoeff :
      (fun n ↦
        (Nat.card
          {I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
            ν I = n} : ℂ)) =
        (fun n ↦ (classIdealNormCount K C n : ℂ)) := by
    funext n
    norm_cast
    exact Nat.card_congr (classIdealNormFiberEquiv K C n)
  rw [hcoeff] at h
  exact h

open Classical in

theorem sum_partialDedekindZeta {s : ℂ} (hs : 1 < s.re) :
    ∑ C : ClassGroup (𝓞 K), partialDedekindZeta K C s =
      NumberField.dedekindZeta K s := by
  simp_rw [partialDedekindZeta]
  rw [dedekindZeta_eq_LSeries_idealNormCount]
  rw [← LSeries_sum (fun C _ ↦ lSeriesSummable_classIdealNormCount K C hs)]
  apply LSeries_congr
  intro n hn
  simp only [Finset.sum_apply]
  exact_mod_cast sum_classIdealNormCount K hn

open Classical in

abbrev PrincipalIdealAbove (J : (Ideal (𝓞 K))⁰) :=
  {I : (Ideal (𝓞 K))⁰ //
    (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))}

open Classical in

abbrev InverseIdealClass (J : (Ideal (𝓞 K))⁰) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹}

open Classical in
noncomputable def inverseIdealClassEquivPrincipalIdealAbove
    (J : (Ideal (𝓞 K))⁰) :
    InverseIdealClass K J ≃ PrincipalIdealAbove K J := by
  let e₁ :
      InverseIdealClass K J ≃
        {I : {I : (Ideal (𝓞 K))⁰ // J ∣ I} //
          IsPrincipal (I.1 : Ideal (𝓞 K))} :=
    (Equiv.dvd J).subtypeEquiv fun I ↦ by
      rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
      simp only [Equiv.dvd_apply]
      change ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ↔
        ClassGroup.mk0 (J * I) = 1
      rw [_root_.map_mul]
      constructor
      · simp_all
      · exact mul_eq_one_iff_eq_inv'.mp
  let e₂ :
      {I : {I : (Ideal (𝓞 K))⁰ // J ∣ I} //
          IsPrincipal (I.1 : Ideal (𝓞 K))} ≃
        {I : (Ideal (𝓞 K))⁰ // J ∣ I ∧
          IsPrincipal (I : Ideal (𝓞 K))} :=
    Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I)
      (fun I ↦ IsPrincipal (I : Ideal (𝓞 K)))
  let e₃ :
      {I : (Ideal (𝓞 K))⁰ // J ∣ I ∧
          IsPrincipal (I : Ideal (𝓞 K))} ≃
        PrincipalIdealAbove K J :=
    Equiv.subtypeEquivRight fun I ↦ by
      rw [nonZeroDivisors_dvd_iff_dvd_coe]
  exact e₁.trans (e₂.trans e₃)

open Classical in
private theorem absNorm_inverseIdealClassEquivPrincipalIdealAbove
    (J : (Ideal (𝓞 K))⁰) (I : InverseIdealClass K J) :
    absNorm (inverseIdealClassEquivPrincipalIdealAbove K J I).1.1 =
      absNorm (J : Ideal (𝓞 K)) *
        absNorm I.1.1 := by
  simp [inverseIdealClassEquivPrincipalIdealAbove, Equiv.dvd_apply,
    map_mul]

open Classical in
def principalIdealAboveNormFiberEquiv
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    {I : PrincipalIdealAbove K J //
      absNorm I.1.1 = n} ≃
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} := by
  refine (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ ↦
      (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
    (fun I ↦ absNorm (I : Ideal (𝓞 K)) = n)).trans ?_
  exact Equiv.subtypeEquivRight fun _ ↦ by
    grind

noncomputable instance finite_principalIdealAboveNormFiber
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Finite {I : PrincipalIdealAbove K J //
      absNorm I.1.1 = n} := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2.2⟩
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  let : Finite
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} :=
    Finite.of_injective f hf
  exact Finite.of_equiv _
    (principalIdealAboveNormFiberEquiv K J n).symm

open Classical in
private theorem summable_inverseNormPower_principalIdealAbove
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable
      (fun I : PrincipalIdealAbove K J ↦
        ((absNorm I.1.1 : ℂ) ^ (-s))) := by
  let f : PrincipalIdealAbove K J → Ideal (𝓞 K) := fun I ↦ I.1.1
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  have hsum := (summable_idealInverseNormPower K hs).comp_injective hf
  apply hsum.congr
  intro I
  change idealInverseNormPower K s (f I) =
    ((absNorm I.1.1 : ℂ) ^ (-s))
  rw [idealInverseNormPower_of_ne_zero K s]
  change I.1.1 ≠ 0
  exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2

open Classical in
private theorem hasSum_principalIdealAbove_inverseNormPower
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : PrincipalIdealAbove K J ↦
        ((absNorm I.1.1 : ℂ) ^ (-s)))
      (principalIdealZeta K J s) := by
  let ν : PrincipalIdealAbove K J → ℕ :=
    fun I ↦ absNorm I.1.1
  have hν (I : PrincipalIdealAbove K J) : ν I ≠ 0 :=
    absNorm_ne_zero_of_nonZeroDivisors I.1
  have h := hasSum_inversePower_eq_lSeries_fiberCard ν hν
    (summable_inverseNormPower_principalIdealAbove K J hs)
  have hcoeff :
      (fun n ↦
        (Nat.card {I : PrincipalIdealAbove K J // ν I = n} : ℂ)) =
        (fun n ↦ (principalIdealNormCount K J n : ℂ)) := by
    funext n
    norm_cast
    exact Nat.card_congr (principalIdealAboveNormFiberEquiv K J n)
  rw [hcoeff] at h
  exact h

open Classical in

theorem principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    principalIdealZeta K J s =
      ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
        partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s := by
  let e := inverseIdealClassEquivPrincipalIdealAbove K J
  have hclass := hasSum_inverseIdealClass_inverseNormPower K
    (ClassGroup.mk0 J)⁻¹ hs
  have hscaled :
      HasSum
        (fun I : InverseIdealClass K J ↦
          ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((absNorm I.1.1 : ℂ) ^ (-s)))
        (((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s) :=
    hclass.mul_left ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have habove :
      HasSum
        (fun I : PrincipalIdealAbove K J ↦
          ((absNorm I.1.1 : ℂ) ^ (-s)))
        (((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s) := by
    apply e.hasSum_iff.mp
    change HasSum
      (fun I : InverseIdealClass K J ↦
        ((absNorm (e I).1.1 : ℂ) ^ (-s)))
      (((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
        partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s)
    have hfun :
        (fun I : InverseIdealClass K J ↦
          ((absNorm (e I).1.1 : ℂ) ^ (-s))) =
        (fun I : InverseIdealClass K J ↦
          ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((absNorm I.1.1 : ℂ) ^ (-s))) := by
      funext I
      rw [show e I = inverseIdealClassEquivPrincipalIdealAbove K J I from rfl,
        absNorm_inverseIdealClassEquivPrincipalIdealAbove]
      rw [Nat.cast_mul]
      exact Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)
    simp_all
  exact (hasSum_principalIdealAbove_inverseNormPower K J hs).unique habove

open Classical in

def inverseClassIdealRepresentative
    (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  Classical.choose
    (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

open Classical in

@[simp] theorem mk0_inverseClassIdealRepresentative
    (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (inverseClassIdealRepresentative K C) = C⁻¹ :=
  Classical.choose_spec
    (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

open Classical in

theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0
    (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta K C s =
      (torsionOrder K : ℂ)⁻¹ *
        (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
        fundamentalConeZeta K J s := by
  have hcone :=
    fundamentalConeZeta_eq_torsion_mul_principalIdealZeta K J s
  have hprincipal :=
    principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta K J hs
  have hclass : (ClassGroup.mk0 J)⁻¹ = C := by simp_all
  rw [hprincipal, hclass] at hcone
  have ht : (torsionOrder K : ℂ) ≠ 0 := by
    exact_mod_cast torsionOrder_ne_zero K
  have hnNat :
      absNorm (J : Ideal (𝓞 K)) ≠ 0 :=
    absNorm_ne_zero_of_nonZeroDivisors J
  have hn : (absNorm (J : Ideal (𝓞 K)) : ℂ) ≠ 0 := by simp_all
  have hpow :
      (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
          (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add s (-s) hn]
    simp
  grind

open Classical in

theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta K C s =
      (torsionOrder K : ℂ)⁻¹ *
        (absNorm
          (inverseClassIdealRepresentative K C : Ideal (𝓞 K)) : ℂ) ^ s *
        fundamentalConeZeta K (inverseClassIdealRepresentative K C) s :=
  partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0 K C
    (inverseClassIdealRepresentative K C)
    (mk0_inverseClassIdealRepresentative K C) hs

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TraceDualClassInvolution
section







/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Source: LeanPool/Odlyzko/CompletedZeta/TraceDualClass.lean.
-/

noncomputable section

open scoped NumberField nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

def principalTraceDualClass (F : Type) [Field F] [NumberField F] : ClassGroup (𝓞 F) :=
  ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F 1)

theorem mk_traceDualIdealUnit (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I) =
      principalTraceDualClass F * (ClassGroup.mk F I)⁻¹ := by
  have h : DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I =
      DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F 1 * I⁻¹ := by
    apply Units.ext
    simpa using
      DedekindZetaZeroFree.AbelianQuotient.Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv F I
  rw [h, map_mul, map_inv]
  rfl

def principalTraceDualClassEquiv (F : Type) [Field F] [NumberField F] :
    ClassGroup (𝓞 F) ≃ ClassGroup (𝓞 F) where
  toFun C := (principalTraceDualClass F)⁻¹ * C⁻¹
  invFun C := (principalTraceDualClass F)⁻¹ * C⁻¹
  left_inv := by
    intro C
    simp [mul_inv_rev, mul_comm, mul_left_comm]
  right_inv := by
    intro C
    simp [mul_inv_rev, mul_comm, mul_left_comm]

@[simp] theorem principalTraceDualClassEquiv_apply (F : Type) [Field F] [NumberField F]
    (C : ClassGroup (𝓞 F)) :
    principalTraceDualClassEquiv F C = (principalTraceDualClass F)⁻¹ * C⁻¹ := rfl

@[simp] theorem principalTraceDualClassEquiv_symm_apply (F : Type)
    [Field F] [NumberField F] (C : ClassGroup (𝓞 F)) :
    (principalTraceDualClassEquiv F).symm C = (principalTraceDualClass F)⁻¹ * C⁻¹ := rfl

theorem mk_traceDual_inverseClassIdealRepresentative (F : Type) [Field F] [NumberField F]
    (C : ClassGroup (𝓞 F)) :
    ClassGroup.mk F
      (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
        (FractionalIdeal.mk0 F
          (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C))) =
    ClassGroup.mk F
      (FractionalIdeal.mk0 F
        (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F
          (principalTraceDualClassEquiv F C))) := by
  rw [mk_traceDualIdealUnit, ClassGroup.mk_mk0, ClassGroup.mk_mk0]
  simp [DedekindZetaZeroFree.AbelianQuotient.Theta.mk0_inverseClassIdealRepresentative,
    mul_inv_rev, mul_comm]

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.CenteredPoissonSummation
section






noncomputable section

open Classical MeasureTheory NumberField
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

private theorem centeredCovolume_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < mixedThetaCovolume K I := by
  have hI : 0 < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  exact mul_pos (by exact_mod_cast hI) (Real.sqrt_pos.mpr hd)

private theorem centeredShape_prod (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K) :
    (∏ w : {w : InfinitePlace K // IsReal w}, mixedThetaShape K I t u w.1) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, (mixedThetaShape K I t u w.1)^2 =
        t / mixedThetaCovolume K I := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hp := prod_expMapBasis_pow (angularLift K u +
    radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
      (Module.finrank ℚ K : ℝ)))
  rw [prod_eq_prod_mul_prod] at hp
  simp only [mult_isReal, mult_isComplex, pow_one] at hp
  change _ = _ at hp
  rw [show (angularLift K u + radialLift K
      ((Real.log t - Real.log (mixedThetaCovolume K I)) /
        (Module.finrank ℚ K : ℝ))) w₀ =
      (Real.log t - Real.log (mixedThetaCovolume K I)) /
        (Module.finrank ℚ K : ℝ) by simp [angularLift, radialLift]] at hp
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn, Real.exp_sub,
    Real.exp_log ht, Real.exp_log (centeredCovolume_pos K I)] at hp
  exact hp

theorem covolume_shapeIdealLattice_mixedThetaShape
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) (u : Angular K) :
    ZLattice.covolume
      (shapeIdealLattice K I (mixedThetaShape K I t u)
        (fun v ↦ ne_of_gt (expMapBasis_pos _ v))) volume = t := by
  rw [covolume_shapeIdealLattice, centeredShape_prod K I t ht u,
    abs_of_pos (div_pos ht (centeredCovolume_pos K I))]
  exact div_mul_cancel₀ t (ne_of_gt (centeredCovolume_pos K I))

private theorem centeredCovolume_dual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    mixedThetaCovolume K (traceDualIdealUnit K I) = (mixedThetaCovolume K I)⁻¹ := by
  have hI : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
  have hd : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have hs := Real.sq_sqrt (abs_nonneg (discr K : ℝ))
  have hs0 : Real.sqrt |(discr K : ℝ)| ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)))
  unfold mixedThetaCovolume
  rw [absNorm_traceDualIdealUnit, absNorm_traceDual_one]
  push_cast
  rw [mul_inv_rev]
  field_simp
  nlinarith [hs]

private theorem centeredShape_inverse (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) :
    (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
      mixedThetaShape K (traceDualIdealUnit K I) t (-u) := by
  have hx : angularLift K (-u) + radialLift K
      ((Real.log t - Real.log (mixedThetaCovolume K (traceDualIdealUnit K I))) /
        (Module.finrank ℚ K : ℝ)) =
      -(angularLift K u + radialLift K
        ((Real.log (1 / t) - Real.log (mixedThetaCovolume K I)) /
          (Module.finrank ℚ K : ℝ))) := by
    rw [centeredCovolume_dual, one_div, Real.log_inv, Real.log_inv]
    ext w
    simp only [Pi.add_apply, Pi.neg_apply, angularLift, radialLift]
    split_ifs <;> simp <;> ring
  unfold mixedThetaShape
  rw [hx, expMapBasis_apply, expMapBasis_apply, map_neg]
  ext w
  simp [expMap_apply, Real.exp_neg]

theorem mixedRadialTheta_poisson
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) (u : Angular K) :
    mixedRadialTheta K I (1 / t) u =
      (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
  unfold mixedRadialTheta
  rw [fractionalShapeIdealTheta_poissonSummation,
    covolume_shapeIdealLattice_mixedThetaShape K I (1 / t) (one_div_pos.mpr ht) u]
  have hq := centeredShape_inverse K I t u
  simp_rw [hq]
  simp [NNReal.smul_def, Real.toNNReal_of_nonneg (le_of_lt (one_div_pos.mpr ht)),
    max_eq_left (le_of_lt (inv_pos.mpr ht)), ht.ne']

theorem mixedAngularAverage_poisson
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedAngularAverage K I (1 / t) =
      (t : ℂ) * mixedNegAngularAverage K (traceDualIdealUnit K I) t := by
  unfold mixedAngularAverage mixedNegAngularAverage
  simp_rw [mixedRadialTheta_poisson K I t ht]
  exact integral_const_mul _ _

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.UnitReindexing
section






noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

theorem tsum_fractionalIdeal_mul_unit
    (K : Type*) [Field K] [NumberField K]
    (I : FractionalIdeal (𝓞 K)⁰ K) (u : (𝓞 K)ˣ) (f : K → ℂ) :
    (∑' x : ↥(I : Submodule (𝓞 K) K),
      f ((algebraMap (𝓞 K) K (u : 𝓞 K)) * (x : K))) =
      ∑' x : ↥(I : Submodule (𝓞 K) K), f (x : K) := by

  let e : ↥(I : Submodule (𝓞 K) K) ≃ ↥(I : Submodule (𝓞 K) K) :=
    { toFun := fun x =>
        ⟨algebraMap (𝓞 K) K (u : 𝓞 K) * (x : K), by
          rw [← Algebra.smul_def]
          exact Submodule.smul_mem _ _ x.2⟩
      invFun := fun x =>
        ⟨algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (x : K), by
          rw [← Algebra.smul_def]
          exact Submodule.smul_mem _ _ x.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        show algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) *
            (algebraMap (𝓞 K) K (u : 𝓞 K) * (x : K)) = (x : K)
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      right_inv := fun x => by
        apply Subtype.ext
        show algebraMap (𝓞 K) K (u : 𝓞 K) *
            (algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (x : K)) = (x : K)
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] }

  exact Equiv.tsum_eq e (fun x : ↥(I : Submodule (𝓞 K) K) => f (x : K))

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.MixedGaussian
section









noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

def mixedGaussian (x : K) (q : InfinitePlace K → ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) *
    ((∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 : ℝ) : ℂ))

theorem norm_sq_traceRadialScale_traceEmbedding
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) (x : K) :
    ‖traceRadialScale K q hq (traceEmbedding K x)‖ ^ 2 =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 := by
  exact GaussianSchwartz.mixed_norm_sq K q hq x

theorem mixedGaussian_eq_latticeGaussian
    (x : K) (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) :
    mixedGaussian K x q =
      latticeGaussian Real.pi (traceRadialScale K q hq (traceEmbedding K x)) := by
  simp only [mixedGaussian, latticeGaussian, ← Complex.ofReal_pow,
    norm_sq_traceRadialScale_traceEmbedding K q hq]

theorem fractionalShapeIdealTheta_eq_tsum_mixedGaussian
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) :
    fractionalShapeIdealTheta K I q hq =
      ∑' x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K),
        mixedGaussian K (x : K) q := by
  unfold fractionalShapeIdealTheta latticeTheta
  rw [← (fractionalIdealElementShapeEquiv K I q hq).tsum_eq]
  apply tsum_congr
  intro x
  rw [fractionalIdealElementShapeEquiv_coe, mixedGaussian_eq_latticeGaussian]

theorem mixedGaussian_mul_unit
    (u : (𝓞 K)ˣ) (x : K) (q : InfinitePlace K → ℝ) :
    mixedGaussian K ((algebraMap (𝓞 K) K (u : 𝓞 K)) * x) q =
      mixedGaussian K x
        (fun v ↦ v (algebraMap (𝓞 K) K (u : 𝓞 K)) * q v) := by
  unfold mixedGaussian
  congr 3
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul]
  ring

theorem fractionalShapeIdealTheta_unit_invariant
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : (𝓞 K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0)
    (huq : ∀ v, v (algebraMap (𝓞 K) K (u : 𝓞 K)) * q v ≠ 0) :
    fractionalShapeIdealTheta K I
        (fun v ↦ v (algebraMap (𝓞 K) K (u : 𝓞 K)) * q v) huq =
      fractionalShapeIdealTheta K I q hq := by
  rw [fractionalShapeIdealTheta_eq_tsum_mixedGaussian,
    fractionalShapeIdealTheta_eq_tsum_mixedGaussian]
  simp_rw [← mixedGaussian_mul_unit]
  exact GaussianSchwartz.tsum_fractionalIdeal_mul_unit K
    (I : FractionalIdeal (𝓞 K)⁰ K) u (fun x ↦ mixedGaussian K x q)

theorem fractionalShapeIdealTheta_expMapBasis_add_unitCoordinateShift
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : realSpace K)
    (z : {w : InfinitePlace K // w ≠ Units.dirichletUnitTheorem.w₀} → ℤ) :
    fractionalShapeIdealTheta K I
        (expMapBasis (x + unitCoordinateShift z))
        (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) =
      fractionalShapeIdealTheta K I (expMapBasis x)
        (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) := by
  have heq : expMapBasis (x + unitCoordinateShift z) =
      (fun w ↦ w (algebraMap (𝓞 K) K
        (fundamentalUnitForShift z : 𝓞 K)) * expMapBasis x w) := by
    funext w
    exact congrFun (expMapBasis_add_unitCoordinateShift x z) w
  rw [fractionalShapeIdealTheta_eq_tsum_mixedGaussian,
    fractionalShapeIdealTheta_eq_tsum_mixedGaussian]
  simp_rw [heq, ← mixedGaussian_mul_unit]
  exact GaussianSchwartz.tsum_fractionalIdeal_mul_unit K
    (I : FractionalIdeal (𝓞 K)⁰ K) (fundamentalUnitForShift z)
    (fun y ↦ mixedGaussian K y (expMapBasis x))

def traceCoordinates :
    euclidean.mixedSpace K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (mixedEmbedding.index K) :=
  (euclidean.stdOrthonormalBasis K).repr

def traceCoordinateCLM (i : mixedEmbedding.index K) :
    euclidean.mixedSpace K →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : mixedEmbedding.index K ↦ ℝ) i).comp
    (traceCoordinates K).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem traceCoordinateCLM_apply
    (i : mixedEmbedding.index K) (x : euclidean.mixedSpace K) :
    traceCoordinateCLM K i x = traceCoordinates K x i := rfl

def traceRealCoordinateCLM (w : {v : InfinitePlace K // IsReal v}) :
    euclidean.mixedSpace K →L[ℝ] ℝ :=
  traceCoordinateCLM K (Sum.inl w)

@[simp] theorem traceRealCoordinateCLM_apply
    (w : {v : InfinitePlace K // IsReal v}) (x : euclidean.mixedSpace K) :
    traceRealCoordinateCLM K w x = traceCoordinates K x (Sum.inl w) := rfl

theorem exists_latticeGaussianSchwartz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) (ha : 0 < a) :
    ∃ f : SchwartzMap E ℂ, ∀ x, f x = latticeGaussian a x := by
  exact GaussianSchwartz.exists_gaussian a ha

theorem exists_traceGaussianSchwartz :
    ∃ f : SchwartzMap (euclidean.mixedSpace K) ℂ,
      ∀ x, f x = latticeGaussian Real.pi x :=
  exists_latticeGaussianSchwartz Real.pi Real.pi_pos

def traceGaussianSchwartz : SchwartzMap (euclidean.mixedSpace K) ℂ :=
  Classical.choose (exists_traceGaussianSchwartz K)

@[simp] theorem traceGaussianSchwartz_apply (x : euclidean.mixedSpace K) :
    traceGaussianSchwartz K x = latticeGaussian Real.pi x :=
  Classical.choose_spec (exists_traceGaussianSchwartz K) x

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end
