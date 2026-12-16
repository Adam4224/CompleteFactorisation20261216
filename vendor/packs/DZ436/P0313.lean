-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib
public import DZ436.P0311
public import DZ436.P0219
public import DZ436.P0238
public import DZ436.P0242

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.FiniteStrongApproximation
section








namespace DedekindZetaZeroFree
noncomputable section
open NumberField IsDedekindDomain

set_option backward.isDefEq.respectTransparency false in

theorem finiteAdele_dense (F : Type*) [Field F] [NumberField F] :
    DenseRange (algebraMap F (FiniteAdeleRing (𝓞 F) F)) := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨z, hz⟩ := hUne
  obtain ⟨d, hd, t, ht⟩ := finiteAdele_exists_integral_denominator_mem_range F z
  let A := FiniteAdeleRing (𝓞 F) F
  let s : ((v : HeightOneSpectrum (𝓞 F)) → v.adicCompletionIntegers F) → A :=
    RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F) Filter.cofinite
  let c : A := algebraMap F A (algebraMap (𝓞 F) F d)⁻¹
  have hdF : algebraMap (𝓞 F) F d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hd
  have hc : c * algebraMap (𝓞 F) A d = 1 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F A]
    dsimp [c]
    rw [← map_mul, inv_mul_cancel₀ hdF, map_one]
  have hs : Continuous s :=
    (RestrictedProduct.isOpenEmbedding_structureMap
      (fun v : HeightOneSpectrum (𝓞 F) => Valued.isOpen_valuationSubring
        (v.adicCompletion F))).continuous
  have hg : Continuous (fun x => c * s x) := continuous_const.mul hs
  have htz : c * s t = z := by
    have ht' : s t = algebraMap (𝓞 F) A d * z := ht
    rw [ht', ← mul_assoc, hc, one_mul]
  obtain ⟨a, ha⟩ := (denseRange_ringOfIntegers_integralDiagonal F).exists_mem_open
    (hU.preimage hg) ⟨t, by simpa only [Set.mem_preimage, htz] using hz⟩
  have hdiag : s (ringOfIntegers_integralDiagonal F a) = algebraMap (𝓞 F) A a := by
    apply FiniteAdeleRing.ext
    intro v
    rfl
  refine ⟨algebraMap F A (a / algebraMap (𝓞 F) F d), ?_,
    ⟨a / algebraMap (𝓞 F) F d, rfl⟩⟩
  change c * s (ringOfIntegers_integralDiagonal F a) ∈ U at ha
  rw [hdiag, IsScalarTower.algebraMap_apply (𝓞 F) F A] at ha
  simpa [c, div_eq_mul_inv, map_mul, mul_comm] using ha

theorem finiteAdele_strongApprox (F : Type*) [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hKopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hKcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (z : FiniteAdeleRing (𝓞 F) F) :
    ∃ lam : F, ∃ k : K, z = algebraMap F (FiniteAdeleRing (𝓞 F) F) lam + k := by
  let U := (Homeomorph.addLeft z) '' (K : Set (FiniteAdeleRing (𝓞 F) F))
  have hU : IsOpen U := (Homeomorph.addLeft z).isOpenMap _ hKopen
  have hz : z ∈ U := ⟨0, K.zero_mem, by simp⟩
  obtain ⟨lam, k', hk', heq⟩ := (finiteAdele_dense F).exists_mem_open hU ⟨z, hz⟩
  refine ⟨lam, ⟨-k', K.neg_mem hk'⟩, ?_⟩
  change z = algebraMap F (FiniteAdeleRing (𝓞 F) F) lam + -k'
  change z + k' = algebraMap F (FiniteAdeleRing (𝓞 F) F) lam at heq
  rw [← heq, add_neg_cancel_right]

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.PGL.BoundedCRT
section








open scoped Pointwise

namespace DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

abbrev Adeles (F : Type*) [Field F] [NumberField F] :=
  IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F
abbrev RationalGL (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F
abbrev AdelicGL (F : Type*) [Field F] [NumberField F] :=
  Matrix.GeneralLinearGroup (Fin 2) (Adeles F)
abbrev RationalPG (F : Type*) [Field F] := Matrix.ProjGenLinGroup (Fin 2) F
abbrev AdelicPG (F : Type*) [Field F] [NumberField F] :=
  Matrix.ProjGenLinGroup (Fin 2) (Adeles F)

noncomputable def projectiveTopology (F : Type*) [Field F] [NumberField F] :
    TopologicalSpace (AdelicPG F) := by
  unfold AdelicPG Matrix.ProjGenLinGroup
  infer_instance

noncomputable def diagonalGL (F : Type*) [Field F] [NumberField F] :
    RationalGL F →* AdelicGL F :=
  Matrix.GeneralLinearGroup.map (algebraMap F (Adeles F))
noncomputable def diagonalPG (F : Type*) [Field F] [NumberField F] :
    RationalPG F →* AdelicPG F :=
  Matrix.ProjGenLinGroup.map (algebraMap F (Adeles F))

def integralVectors (F : Type*) [Field F] [NumberField F] :
    Set (Matrix (Fin 2) (Fin 1) (Adeles F)) :=
  {x | ∀ i j v, x i j v ∈ v.adicCompletionIntegers F}
noncomputable def integralGL (F : Type*) [Field F] [NumberField F] :
    Subgroup (AdelicGL F) := MulAction.stabilizer (AdelicGL F) (integralVectors F)
noncomputable def integralPG (F : Type*) [Field F] [NumberField F] :
    Subgroup (AdelicPG F) := (integralGL F).map Matrix.ProjGenLinGroup.mk

noncomputable def diagonalVector (F : Type*) [Field F] [NumberField F] (x : F × F) :
    Matrix (Fin 2) (Fin 1) (Adeles F) :=
  fun i _ => algebraMap F (Adeles F) (if i = 0 then x.1 else x.2)

noncomputable def localVector (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (x : F × F) :
    Matrix (Fin 2) (Fin 1) (v.adicCompletion F) :=
  fun i _ => algebraMap F (v.adicCompletion F) (if i = 0 then x.1 else x.2)

noncomputable def localTranslatedLattice (F : Type*) [Field F] [NumberField F]
    (g : AdelicGL F)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    Set (Matrix (Fin 2) (Fin 1) (v.adicCompletion F)) :=
  (fun x : Matrix (Fin 2) (Fin 1) (v.adicCompletion F) =>
    (show Matrix (Fin 2) (Fin 2) (v.adicCompletion F) from
      fun i j => (g.val i j) v) * x) ''
      {x | ∀ i j, x i j ∈ v.adicCompletionIntegers F}

open IsDedekindDomain NumberField

section Topology

variable (F : Type*) [Field F] [NumberField F]

 def integralRing : Subring (Adeles F) where
  carrier := {a | ∀ v, a v ∈ v.adicCompletionIntegers F}
  zero_mem' := by intro v; exact (v.adicCompletionIntegers F).zero_mem
  one_mem' := by intro v; exact (v.adicCompletionIntegers F).one_mem
  add_mem' := by intro a b ha hb v; exact (v.adicCompletionIntegers F).toSubring.add_mem (ha v) (hb v)
  mul_mem' := by intro a b ha hb v; exact (v.adicCompletionIntegers F).toSubring.mul_mem (ha v) (hb v)
  neg_mem' := by intro a ha v; exact (v.adicCompletionIntegers F).toSubring.neg_mem (ha v)

private theorem integral_action (a : AdelicGL F)
    (ha : ∀ i j v, a.val i j v ∈ v.adicCompletionIntegers F)
    (x : Matrix (Fin 2) (Fin 1) (Adeles F)) (hx : x ∈ integralVectors F) :
    a • x ∈ integralVectors F := by
  intro i j v
  change ((a.val * x) i j) v ∈ v.adicCompletionIntegers F
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  change (a.val i 0 v * x 0 j v + a.val i 1 v * x 1 j v) ∈ v.adicCompletionIntegers F
  exact (v.adicCompletionIntegers F).toSubring.add_mem
    ((v.adicCompletionIntegers F).toSubring.mul_mem (ha i 0 v) (hx 0 j v))
    ((v.adicCompletionIntegers F).toSubring.mul_mem (ha i 1 v) (hx 1 j v))

private theorem integralGL_eq : integralGL F = (integralRing F).matrix.toSubmonoid.units := by
  ext a
  constructor
  · intro ha
    have h (b : AdelicGL F) (hb : b ∈ integralGL F) :
        ∀ i j v, b.val i j v ∈ v.adicCompletionIntegers F := by
      intro i j v
      have he : Matrix.single j (0 : Fin 1) (1 : Adeles F) ∈ integralVectors F := by
        intro k l w
        simp only [Matrix.single, Matrix.of_apply]
        split_ifs <;> first | exact (w.adicCompletionIntegers F).one_mem | exact (w.adicCompletionIntegers F).zero_mem
      have hh : b • Matrix.single j (0 : Fin 1) (1 : Adeles F) ∈ integralVectors F := by
        rw [← MulAction.mem_stabilizer_iff.mp hb]
        exact Set.smul_mem_smul_set he
      have := hh i 0 v
      fin_cases j <;> simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply,
        Matrix.single, Matrix.of_apply] using this
    exact ⟨h a ha, h a⁻¹ ((integralGL F).inv_mem ha)⟩
  · rintro ⟨ha, hi⟩
    apply MulAction.mem_stabilizer_iff.mpr
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact integral_action F a ha x hx
    · intro x hx
      exact ⟨a⁻¹ • x, integral_action F a⁻¹ hi x hx, by simp⟩
private theorem integralRing_compact : IsCompact (integralRing F : Set (Adeles F)) := by
  letI : ∀ v : HeightOneSpectrum (RingOfIntegers F), CompactSpace (v.adicCompletionIntegers F) :=
    fun v => isCompact_iff_compactSpace.mp (isCompact_iff_compactSpace.mpr
      (Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance))
  change IsCompact {a : RestrictedProduct
    (fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set _)) Filter.cofinite |
    ∀ v, a.1 v ∈ v.adicCompletionIntegers F}
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set _)) (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

private theorem integralRing_open : IsOpen (integralRing F : Set (Adeles F)) := by
  exact RestrictedProduct.isOpen_forall_mem (fun _ => Valued.isOpen_valuationSubring _)

theorem integralGL_compact_open : IsCompact (integralGL F : Set (AdelicGL F)) ∧
    IsOpen (integralGL F : Set (AdelicGL F)) := by
  letI : T2Space (Adeles F) := inferInstanceAs (T2Space (RestrictedProduct
    (fun v : HeightOneSpectrum (RingOfIntegers F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set _)) Filter.cofinite))
  rw [integralGL_eq]
  exact ⟨Submonoid.units_isCompact (integralRing_compact F).matrix,
    Submonoid.isOpen_units (integralRing_open F).matrix⟩

theorem integralPG_compact_open : (letI := projectiveTopology F
    IsCompact (integralPG F : Set (AdelicPG F)) ∧
    IsOpen (integralPG F : Set (AdelicPG F))) := by
  letI := projectiveTopology F
  change IsCompact (Matrix.ProjGenLinGroup.mk '' (integralGL F : Set (AdelicGL F))) ∧
    IsOpen (Matrix.ProjGenLinGroup.mk '' (integralGL F : Set (AdelicGL F)))
  exact ⟨(integralGL_compact_open F).1.image continuous_quot_mk,
    QuotientGroup.isOpenMap_coe _ (integralGL_compact_open F).2⟩

end Topology

section Arithmetic

variable (F : Type*) [Field F] [NumberField F]

noncomputable def integralVectorModule : Submodule (RingOfIntegers F)
    (Matrix (Fin 2) (Fin 1) (Adeles F)) where
  carrier := integralVectors F
  zero_mem' := by intro i j v; exact (v.adicCompletionIntegers F).zero_mem
  add_mem' := by intro x y hx hy i j v; exact (v.adicCompletionIntegers F).toSubring.add_mem (hx i j v) (hy i j v)
  smul_mem' := by
    intro a x hx i j v
    change (algebraMap (RingOfIntegers F) (v.adicCompletion F) a * x i j v) ∈ _
    exact (v.adicCompletionIntegers F).toSubring.mul_mem (v.coe_mem_adicCompletionIntegers a) (hx i j v)

noncomputable def diagonalVectorLinear : (F × F) →ₗ[RingOfIntegers F]
    Matrix (Fin 2) (Fin 1) (Adeles F) where
  toFun := diagonalVector F
  map_add' := by
    intro x y; ext i j; fin_cases i <;> simp [diagonalVector]
  map_smul' := by
    intro a x; ext i j; fin_cases i <;>
      simp [diagonalVector, Algebra.smul_def, IsScalarTower.algebraMap_apply (RingOfIntegers F) F (Adeles F)]

noncomputable def adelicVectorLinear (g : AdelicGL F) :
    Matrix (Fin 2) (Fin 1) (Adeles F) →ₗ[RingOfIntegers F]
      Matrix (Fin 2) (Fin 1) (Adeles F) where
  toFun := fun x => g.val * x
  map_add' := Matrix.mul_add _
  map_smul' := by intro a x; exact Matrix.mul_smul _ _ _

noncomputable def rationalIntersectionModule (g : AdelicGL F) :
    Submodule (RingOfIntegers F) (F × F) :=
  (integralVectorModule F).comap ((adelicVectorLinear F g⁻¹).comp
      (diagonalVectorLinear F))

theorem rationalIntersectionModule_mem (g : AdelicGL F) (x : F × F) :
    x ∈ rationalIntersectionModule F g ↔ diagonalVector F x ∈ g • integralVectors F := by
  change g⁻¹ • diagonalVector F x ∈ integralVectors F ↔ _
  exact Set.mem_smul_set_iff_inv_smul_mem.symm

theorem localVector_mem_translated (g : AdelicGL F) (x : F × F)
    (hx : x ∈ rationalIntersectionModule F g)
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    localVector F v x ∈ localTranslatedLattice F g v := by
  obtain ⟨y, hy, he⟩ := (rationalIntersectionModule_mem F g x).mp hx
  refine ⟨fun i j => y i j v, fun i j => hy i j v, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrArg (fun z : Matrix (Fin 2) (Fin 1) (Adeles F) => z i j v) he
  change ((g.val * y) i j) v = _ at h
  change (Matrix.of (fun k l => g.val k l v) *
    Matrix.of (fun k l => y k l v)) i j = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
  exact h

theorem localTranslatedLattice_compact (g : AdelicGL F)
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    IsCompact (localTranslatedLattice F g v) := by
  letI : CompactSpace (v.adicCompletionIntegers F) :=
    Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance
  letI : CompactSpace (Matrix (Fin 2) (Fin 1) (v.adicCompletionIntegers F)) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 1 → v.adicCompletionIntegers F))
  have hc : IsCompact {x : Matrix (Fin 2) (Fin 1) (v.adicCompletion F) |
      ∀ i j, x i j ∈ v.adicCompletionIntegers F} := by
    have hh := isCompact_range (show Continuous
        (fun x : Matrix (Fin 2) (Fin 1) (v.adicCompletionIntegers F) =>
          Matrix.of (fun i j => (x i j : v.adicCompletion F))) from
        continuous_matrix fun i j => continuous_subtype_val.comp (continuous_apply j |>.comp (continuous_apply i)))
    convert hh using 1
    ext x
    constructor
    · intro hx
      exact ⟨fun i j => ⟨x i j, hx i j⟩, rfl⟩
    · rintro ⟨y, rfl⟩; exact fun i j => (y i j).property
  exact hc.image (continuous_const.matrix_mul continuous_id)

theorem localTranslatedLattice_closed (g : AdelicGL F)
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    IsClosed (localTranslatedLattice F g v) :=
  (localTranslatedLattice_compact F g v).isClosed

theorem rationalIntersectionModule_local_closure_subset (g : AdelicGL F)
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    closure (localVector F v '' (rationalIntersectionModule F g : Set (F × F))) ⊆
      localTranslatedLattice F g v := by
  apply closure_minimal _ (localTranslatedLattice_closed F g v)
  rintro _ ⟨x, hx, rfl⟩
  exact localVector_mem_translated F g x hx v

theorem local_clear_denominator (v : HeightOneSpectrum (RingOfIntegers F))
    (a : v.adicCompletion F) :
    ∃ d : RingOfIntegers F, d ≠ 0 ∧
      algebraMap (RingOfIntegers F) (v.adicCompletion F) d * a ∈ v.adicCompletionIntegers F := by
  obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
  have hp0 : p ≠ 0 := by
    intro h
    have hh : (0 : WithZero (Multiplicative ℤ)) = WithZero.exp (-1) := by simpa [h] using hp
    exact WithZero.exp_ne_zero hh.symm
  by_cases ha : a = 0
  · exact ⟨1, one_ne_zero, by simp [ha]⟩
  have hval0 : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt (inv_ne_zero hval0)
  refine ⟨p ^ n, pow_ne_zero _ hp0, ?_⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers (RingOfIntegers F) F v, map_mul]
  have hv : Valued.v (algebraMap (RingOfIntegers F) (v.adicCompletion F) (p ^ n)) =
      v.intValuation (p ^ n) :=
    (v.valuedAdicCompletion_eq_valuation (K := F) (p ^ n)).trans (v.valuation_of_algebraMap _)
  rw [hv, map_pow, hp]
  have he : WithZero.exp (-1 : ℤ) ^ n = WithZero.exp (-(n : ℤ)) := by
    rw [← WithZero.exp_nsmul]; congr 1; simp
  rw [he]
  calc
    WithZero.exp (-(n : ℤ)) * Valued.v a ≤ (Valued.v a)⁻¹ * Valued.v a :=
      mul_le_mul_of_nonneg_right hn.le zero_le
    _ = 1 := inv_mul_cancel₀ hval0

theorem adelic_clear_denominator (a : Adeles F) :
    ∃ d : RingOfIntegers F, d ≠ 0 ∧ ∀ v,
      algebraMap (RingOfIntegers F) (v.adicCompletion F) d * a v ∈ v.adicCompletionIntegers F := by
  classical
  let T := (Filter.eventually_cofinite.mp a.cofinite_mem_adicCompletionIntegers).toFinset
  have hT : ∀ v ∉ T, a v ∈ v.adicCompletionIntegers F := by
    intro v hv
    simpa [T] using hv
  choose d hd hint using (fun v : T => local_clear_denominator F v (a v))
  refine ⟨∏ v : T, d v, Finset.prod_ne_zero_iff.mpr (fun v _ => hd v), ?_⟩
  intro v
  by_cases hv : v ∈ T
  · let w : T := ⟨v, hv⟩
    rw [← Finset.mul_prod_erase (Finset.univ (α := T)) d (Finset.mem_univ w), map_mul, mul_assoc]
    rw [mul_left_comm]
    exact (v.adicCompletionIntegers F).toSubring.mul_mem
      (v.coe_mem_adicCompletionIntegers _) (hint w)
  · exact (v.adicCompletionIntegers F).toSubring.mul_mem
      (v.coe_mem_adicCompletionIntegers _) (hT v hv)

end Arithmetic

section CRT

set_option backward.isDefEq.respectTransparency false

variable (F : Type*) [Field F] [NumberField F]

private theorem matrix_clear (g : AdelicGL F) : ∃ d : RingOfIntegers F, d ≠ 0 ∧
    ∀ i j v, algebraMap (RingOfIntegers F) (v.adicCompletion F) d * g.val i j v ∈ v.adicCompletionIntegers F := by
  classical
  choose d hd hint using (fun p : Fin 2 × Fin 2 => adelic_clear_denominator F (g.val p.1 p.2))
  refine ⟨∏ p, d p, Finset.prod_ne_zero_iff.mpr (fun p _ => hd p), ?_⟩
  intro i j v
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (i,j)), map_mul, mul_assoc, mul_left_comm]
  exact (v.adicCompletionIntegers F).toSubring.mul_mem (v.coe_mem_adicCompletionIntegers _) (hint (i,j) v)

private theorem integral_rational (x : F) (h : ∀ v : HeightOneSpectrum (RingOfIntegers F),
    algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F) :
    ∃ a : RingOfIntegers F, algebraMap (RingOfIntegers F) F a = x := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one F x
  intro v
  have hv := h v
  rw [congrFun (HeightOneSpectrum.algebraMap_adicCompletion (RingOfIntegers F) F (S := F) v) x] at hv
  simpa [HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hv

private theorem scaled_action_integral (g : AdelicGL F) (d : RingOfIntegers F)
    (hd : ∀ i j v, algebraMap (RingOfIntegers F) (v.adicCompletion F) d * g.val i j v ∈ v.adicCompletionIntegers F)
    (x : Matrix (Fin 2) (Fin 1) (Adeles F)) (hx : x ∈ integralVectors F) :
    d • (g • x) ∈ integralVectors F := by
  intro i j v
  change (algebraMap (RingOfIntegers F) (v.adicCompletion F) d * ((g.val * x) i j) v) ∈ _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change algebraMap (RingOfIntegers F) (v.adicCompletion F) d *
    (g.val i 0 v * x 0 j v + g.val i 1 v * x 1 j v) ∈ _
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact (v.adicCompletionIntegers F).toSubring.add_mem
    ((v.adicCompletionIntegers F).toSubring.mul_mem (hd i 0 v) (hx 0 j v))
    ((v.adicCompletionIntegers F).toSubring.mul_mem (hd i 1 v) (hx 1 j v))

private theorem rationalIntersection_fg (g : AdelicGL F) : (rationalIntersectionModule F g).FG := by
  obtain ⟨d, hd, hint⟩ := matrix_clear F g
  have hi (x : rationalIntersectionModule F g) : ∃ a b : RingOfIntegers F,
      (algebraMap (RingOfIntegers F) F a, algebraMap (RingOfIntegers F) F b) = d • (x : F × F) := by
    have hx := (rationalIntersectionModule_mem F g x).mp x.property
    obtain ⟨y, hy, he⟩ := hx
    have hh := scaled_action_integral F g d hint y hy
    change g • y = diagonalVector F x at he
    rw [he] at hh
    obtain ⟨a, ha⟩ := integral_rational F (d • (x : F × F)).1 (fun v => by
      have h := hh 0 0 v
      change algebraMap (RingOfIntegers F) (v.adicCompletion F) d * algebraMap F (v.adicCompletion F) (x : F × F).1 ∈ _ at h
      simpa [diagonalVector, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (RingOfIntegers F) F (v.adicCompletion F)] using h)
    obtain ⟨b, hb⟩ := integral_rational F (d • (x : F × F)).2 (fun v => by
      have h := hh 1 0 v
      change algebraMap (RingOfIntegers F) (v.adicCompletion F) d * algebraMap F (v.adicCompletion F) (x : F × F).2 ∈ _ at h
      simpa [diagonalVector, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (RingOfIntegers F) F (v.adicCompletion F)] using h)
    exact ⟨a, b, Prod.ext ha hb⟩
  let f : rationalIntersectionModule F g →ₗ[RingOfIntegers F] (RingOfIntegers F × RingOfIntegers F) :=
    { toFun := fun x => (Classical.choose (hi x), Classical.choose (Classical.choose_spec (hi x)))
      map_add' := by
        intro x y
        have hf (z : rationalIntersectionModule F g) := Classical.choose_spec (Classical.choose_spec (hi z))
        have hh : (algebraMap (RingOfIntegers F) F (Classical.choose (hi (x+y))),
            algebraMap (RingOfIntegers F) F (Classical.choose (Classical.choose_spec (hi (x+y))))) =
            (algebraMap (RingOfIntegers F) F (Classical.choose (hi x)),
            algebraMap (RingOfIntegers F) F (Classical.choose (Classical.choose_spec (hi x)))) +
            (algebraMap (RingOfIntegers F) F (Classical.choose (hi y)),
            algebraMap (RingOfIntegers F) F (Classical.choose (Classical.choose_spec (hi y)))) := by
          rw [hf, hf, hf, Submodule.coe_add, smul_add]
        apply Prod.ext <;> apply (IsFractionRing.injective (RingOfIntegers F) F)
        · simpa using congrArg Prod.fst hh
        · simpa using congrArg Prod.snd hh
      map_smul' := by
        intro a x
        have hf (z : rationalIntersectionModule F g) := Classical.choose_spec (Classical.choose_spec (hi z))
        have hh : (algebraMap (RingOfIntegers F) F (Classical.choose (hi (a • x))),
            algebraMap (RingOfIntegers F) F (Classical.choose (Classical.choose_spec (hi (a • x))))) =
            a • (algebraMap (RingOfIntegers F) F (Classical.choose (hi x)),
            algebraMap (RingOfIntegers F) F (Classical.choose (Classical.choose_spec (hi x)))) := by
          rw [hf, hf, Submodule.coe_smul, smul_comm d a]
        apply Prod.ext <;> apply (IsFractionRing.injective (RingOfIntegers F) F)
        · simpa [Algebra.smul_def] using congrArg Prod.fst hh
        · simpa [Algebra.smul_def] using congrArg Prod.snd hh }
  have hfi : Function.Injective f := by
    intro x y h
    have hf (z : rationalIntersectionModule F g) := Classical.choose_spec (Classical.choose_spec (hi z))
    have hh : d • (x : F × F) = d • (y : F × F) := by
      rw [← hf x, ← hf y]
      exact congrArg (fun p : RingOfIntegers F × RingOfIntegers F =>
        (algebraMap (RingOfIntegers F) F p.1, algebraMap (RingOfIntegers F) F p.2)) h
    apply Subtype.ext
    exact smul_right_injective _ hd hh
  haveI := isNoetherian_of_injective f hfi
  exact (Module.Finite.iff_fg).mp inferInstance

private theorem rationalIntersection_span (g : AdelicGL F) :
    Submodule.span F (rationalIntersectionModule F g : Set (F × F)) = ⊤ := by
  obtain ⟨d, hd, hint⟩ := matrix_clear F g⁻¹
  have hm (x : F × F) (hx : diagonalVector F x ∈ integralVectors F) : d • x ∈ rationalIntersectionModule F g := by
    change g⁻¹ • diagonalVector F (d • x) ∈ integralVectors F
    have hh := scaled_action_integral F g⁻¹ d hint (diagonalVector F x) hx
    have he : diagonalVector F (d • x) = d • diagonalVector F x := (diagonalVectorLinear F).map_smul d x
    rw [he]
    change g⁻¹.val * (d • diagonalVector F x) ∈ _
    rw [Matrix.mul_smul]
    exact hh
  have h1 := hm (1,0) (by intro i j v; change (algebraMap F (v.adicCompletion F) (if i = 0 then _ else _)) ∈ _; split_ifs <;> simp only [map_zero, map_one] <;> first | exact (v.adicCompletionIntegers F).one_mem | exact (v.adicCompletionIntegers F).zero_mem)
  have h2 := hm (0,1) (by intro i j v; change (algebraMap F (v.adicCompletion F) (if i = 0 then _ else _)) ∈ _; split_ifs <;> simp only [map_zero, map_one] <;> first | exact (v.adicCompletionIntegers F).one_mem | exact (v.adicCompletionIntegers F).zero_mem)
  have hdF : algebraMap (RingOfIntegers F) F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (RingOfIntegers F) F)).mpr hd
  apply top_unique
  intro x _
  have hx := (Submodule.span F (rationalIntersectionModule F g : Set (F × F))).add_mem
    (Submodule.smul_mem _ (x.1 / algebraMap (RingOfIntegers F) F d) (Submodule.subset_span h1))
    (Submodule.smul_mem _ (x.2 / algebraMap (RingOfIntegers F) F d) (Submodule.subset_span h2))
  simpa [Algebra.smul_def, div_mul_cancel₀ _ hdF] using hx

private theorem integralVectors_open : IsOpen (integralVectors F) := by
  have h : IsOpen {a : Adeles F | ∀ v, a v ∈ v.adicCompletionIntegers F} :=
    RestrictedProduct.isOpen_forall_mem (fun _ => Valued.isOpen_valuationSubring _)
  have he : integralVectors F = (Set.pi Set.univ (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 1 => {a : Adeles F | ∀ v, a v ∈ v.adicCompletionIntegers F}))) := by
    ext x
    change (∀ i j v, x i j v ∈ v.adicCompletionIntegers F) ↔ _
    constructor
    · intro hx i _ j _; exact hx i j
    · intro hx i j; exact hx i (Set.mem_univ _) j (Set.mem_univ _)
  rw [he]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_set_pi Set.finite_univ (fun _ _ => h))

private theorem translated_open (g : AdelicGL F) : IsOpen (g • integralVectors F) := by
  have he : g • integralVectors F = (fun x : Matrix (Fin 2) (Fin 1) (Adeles F) => g⁻¹.val * x) ⁻¹' integralVectors F := by
    ext x
    exact Set.mem_smul_set_iff_inv_smul_mem
  rw [he]
  exact (integralVectors_open F).preimage (continuous_const.matrix_mul continuous_id)

private theorem diagonalVector_dense : DenseRange (diagonalVector F) := by
  have hd : DenseRange (fun x : Fin 2 → Fin 1 → F => fun i j => algebraMap F (Adeles F) (x i j)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => finiteAdele_dense F
  apply hd.mono
  rintro _ ⟨x, rfl⟩
  exact ⟨(x 0 0, x 1 0), by ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalVector]⟩

private theorem local_closure (g : AdelicGL F) (v : HeightOneSpectrum (RingOfIntegers F)) :
    closure (localVector F v '' (rationalIntersectionModule F g : Set (F × F))) = localTranslatedLattice F g v := by
  classical
  apply Set.Subset.antisymm (rationalIntersectionModule_local_closure_subset F g v)
  let ev : Matrix (Fin 2) (Fin 1) (Adeles F) → Matrix (Fin 2) (Fin 1) (v.adicCompletion F) := fun x i j => x i j v
  have hev : Continuous ev := continuous_matrix fun i j => (RestrictedProduct.continuous_eval v).comp (continuous_apply j |>.comp (continuous_apply i))
  have hden := (diagonalVector_dense F).open_subset_closure_inter (translated_open F g)
  have hi : ev '' ((g • integralVectors F) ∩ Set.range (diagonalVector F)) =
      localVector F v '' (rationalIntersectionModule F g : Set (F × F)) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, a, rfl⟩, rfl⟩
      exact ⟨a, (rationalIntersectionModule_mem F g a).mpr hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨diagonalVector F a, ⟨(rationalIntersectionModule_mem F g a).mp ha, a, rfl⟩, rfl⟩
  rintro z ⟨x, hx, rfl⟩
  let y : Matrix (Fin 2) (Fin 1) (Adeles F) := fun i j =>
    RestrictedProduct.structureMap (fun w : HeightOneSpectrum (RingOfIntegers F) => w.adicCompletion F)
      (fun w => w.adicCompletionIntegers F) Filter.cofinite (fun w => if h : w = v then (show w.adicCompletionIntegers F from ⟨h.symm ▸ x i j, by subst w; exact hx i j⟩) else 0)
  have hy : y ∈ integralVectors F := by intro i j w; exact (if h : w = v then (show w.adicCompletionIntegers F from ⟨h.symm ▸ x i j, by subst w; exact hx i j⟩) else (0 : w.adicCompletionIntegers F)).property
  have hey : ev (g • y) = (Matrix.of (fun i j => g.val i j v)) * x := by
    apply Matrix.ext
    intro i j
    change ((g.val * y) i j) v = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    change g.val i 0 v * y 0 j v + g.val i 1 v * y 1 j v = _
    have hyv (i : Fin 2) : y i j v = x i j := by
      dsimp only [y]
      rw [RestrictedProduct.structureMap_apply]
      simp
    rw [hyv, hyv]
    rfl
  change ((Matrix.of (fun i j => g.val i j v)) * x) ∈ _
  rw [← hey, ← hi]
  exact image_closure_subset_closure_image hev ⟨g • y, hden (Set.smul_mem_smul_set hy), rfl⟩

end CRT

theorem bounded_crt_lattice_and_projective_compact
    (F : Type*) [Field F] [NumberField F] :
    (letI := projectiveTopology F
     IsCompact (integralPG F : Set (AdelicPG F)) ∧
       IsOpen (integralPG F : Set (AdelicPG F))) ∧
    ∀ g : AdelicGL F,
      ∃ M : FullLattice (NumberField.RingOfIntegers F) F,
        (∀ x : F × F, x ∈ M.val ↔ diagonalVector F x ∈ g • integralVectors F) ∧
        (∀ v, closure (localVector F v '' (M.val : Set (F × F))) =
          localTranslatedLattice F g v) := by
  refine ⟨integralPG_compact_open F, ?_⟩
  intro g
  have : Submodule.IsLattice F (rationalIntersectionModule F g) :=
    Submodule.IsLattice.of_fg F (rationalIntersection_fg F g)
  refine ⟨⟨rationalIntersectionModule F g, ⟨rationalIntersection_span F g⟩⟩, ?_, ?_⟩
  · exact rationalIntersectionModule_mem F g
  · exact local_closure F g

noncomputable def intersectionLattice (F : Type*) [Field F] [NumberField F]
    (g : AdelicGL F) : FullLattice (NumberField.RingOfIntegers F) F :=
  Classical.choose ((bounded_crt_lattice_and_projective_compact F).2 g)

end DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.CompactOpenLevelLattices
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

def integralFiniteAdeles (F : Type*) [Field F] [NumberField F] :
    AddSubgroup (FiniteAdeleRing (𝓞 F) F) where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers F}
  zero_mem' := by intro v; exact (v.adicCompletionIntegers F).zero_mem
  add_mem' := by intro x y hx hy v; exact (v.adicCompletionIntegers F).toSubring.add_mem (hx v) (hy v)
  neg_mem' := by intro x hx v; exact (v.adicCompletionIntegers F).toSubring.neg_mem (hx v)

def integerScaleHom {A : Type*} [AddCommGroup A] (n : ℤ) : A →+ A where
  toFun x := n • x
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]

def integerScaledSubgroup {A : Type*} [AddCommGroup A] (n : ℤ) (H : AddSubgroup A) :
    AddSubgroup A := H.map (integerScaleHom n)

def integerFieldSubgroup (F : Type*) [Field F] [NumberField F] : AddSubgroup F :=
  (algebraMap (𝓞 F) F).toAddMonoidHom.range

def finiteLevelFieldSubgroup {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) : AddSubgroup F :=
  K.comap (algebraMap F (FiniteAdeleRing (𝓞 F) F)).toAddMonoidHom

def finiteLevelLattice {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) :
    Submodule ℤ (NumberField.mixedEmbedding.mixedSpace F) :=
  (finiteLevelFieldSubgroup K).toIntSubmodule.map
    (NumberField.mixedEmbedding F).toIntAlgHom.toLinearMap

theorem mem_finiteLevelLattice_iff {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (x : NumberField.mixedEmbedding.mixedSpace F) :
    x ∈ finiteLevelLattice K ↔ ∃ lam : F,
      algebraMap F (FiniteAdeleRing (𝓞 F) F) lam ∈ K ∧ NumberField.mixedEmbedding F lam = x := by
  rfl

def finiteLevelDiagonal {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F)) : finiteLevelFieldSubgroup K →+ K where
  toFun x := ⟨algebraMap F (FiniteAdeleRing (𝓞 F) F) x, x.property⟩
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

namespace FiniteLevelHelpers

theorem integral_diagonal_iff {F : Type*} [Field F] [NumberField F] (x : F) :
    algebraMap F (FiniteAdeleRing (𝓞 F) F) x ∈ integralFiniteAdeles F ↔
      x ∈ integerFieldSubgroup F := by
  constructor
  · intro hx
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one F x
    intro v
    have hv := hx v
    simpa only [FiniteAdeleRing.algebraMap_apply,
      HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hv
  · rintro ⟨z, rfl⟩ v
    change ((algebraMap (𝓞 F) F z : F) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v z

theorem scaled_integral_diagonal_iff {F : Type*} [Field F] [NumberField F]
    (a : ℕ) (ha : 0 < a) (x : F) :
    algebraMap F (FiniteAdeleRing (𝓞 F) F) x ∈
        integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ↔
      x ∈ integerScaledSubgroup (a : ℤ) (integerFieldSubgroup F) := by
  constructor
  · rintro ⟨y, hy, heq⟩
    let z : F := (a : F)⁻¹ * x
    have hz : (a : ℤ) • z = x := by
      simp [z, zsmul_eq_mul, show (a : F) ≠ 0 by exact_mod_cast ha.ne']
    have hdiag : algebraMap F (FiniteAdeleRing (𝓞 F) F) z = y := by
      apply smul_right_injective (FiniteAdeleRing (𝓞 F) F)
        (show (a : F) ≠ 0 by exact_mod_cast ha.ne')
      have h : (a : ℤ) • algebraMap F (FiniteAdeleRing (𝓞 F) F) z = (a : ℤ) • y := by
        rw [← map_zsmul, hz]
        exact heq.symm
      simpa only [natCast_zsmul, ← Nat.cast_smul_eq_nsmul F] using h
    exact ⟨z, (integral_diagonal_iff z).mp (hdiag ▸ hy), hz⟩
  · rintro ⟨z, hz, heq⟩
    refine ⟨algebraMap F (FiniteAdeleRing (𝓞 F) F) z, (integral_diagonal_iff z).mpr hz, ?_⟩
    change (a : ℤ) • algebraMap F (FiniteAdeleRing (𝓞 F) F) z = _
    rw [← map_zsmul]
    exact congrArg (algebraMap F (FiniteAdeleRing (𝓞 F) F)) heq

 theorem compact_open_bound {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (H K : AddSubgroup A)
    (hH : IsCompact (H : Set A)) (hK : IsOpen (K : Set A)) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ H, (n : ℤ) • x ∈ K := by
  let q := QuotientAddGroup.mk' K
  letI : DiscreteTopology (A ⧸ K) := QuotientAddGroup.discreteTopology hK
  have hc : IsCompact (H.map q : Set (A ⧸ K)) := by
    change IsCompact (q '' (H : Set A))
    exact hH.image QuotientAddGroup.continuous_mk
  letI : Finite (H.map q) := hc.finite_of_discrete.to_subtype
  refine ⟨Nat.card (H.map q), Nat.card_pos, ?_⟩
  intro x hx
  have hh : Nat.card (H.map q) • (⟨q x, ⟨x, hx, rfl⟩⟩ : H.map q) = 0 := card_nsmul_eq_zero'
  have hh' : Nat.card (H.map q) • q x = 0 := congrArg Subtype.val hh
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q ((Nat.card (H.map q) : ℤ) • x) = 0
  simpa only [map_zsmul, natCast_zsmul, map_nsmul] using hh'

 theorem integral_isOpen (F : Type*) [Field F] [NumberField F] :
    IsOpen (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  exact RestrictedProduct.isOpen_forall_mem (fun _ => Valued.isOpen_valuationSubring _)

set_option backward.isDefEq.respectTransparency false in
 theorem integral_isCompact (F : Type*) [Field F] [NumberField F] :
    IsCompact (integralFiniteAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  letI : ∀ v : HeightOneSpectrum (𝓞 F), CompactSpace (v.adicCompletionIntegers F) :=
    fun v => by
      apply isCompact_iff_compactSpace.mp
      change IsCompact ((Valued.integer (v.adicCompletion F)) : Set (v.adicCompletion F))
      exact isCompact_iff_compactSpace.mpr
        (Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance)
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set _)) (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

 theorem scaled_integral_isOpen {F : Type*} [Field F] [NumberField F] (a : ℕ) (ha : 0 < a) :
    IsOpen (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) :
      Set (FiniteAdeleRing (𝓞 F) F)) := by
  let A := FiniteAdeleRing (𝓞 F) F
  let u : Aˣ := (Units.mk0 (a : F) (by exact_mod_cast ha.ne')).map (algebraMap F A)
  have hu (x : A) : ContinuousAddEquiv.mulLeft u x = (a : ℤ) • x := by
    simp [u, zsmul_eq_mul]
  have heq : (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) : Set A) =
      (ContinuousAddEquiv.mulLeft u).toHomeomorph '' (integralFiniteAdeles F : Set A) := by
    ext x
    change (∃ y ∈ integralFiniteAdeles F, integerScaleHom (a : ℤ) y = x) ↔ _
    change (∃ y ∈ integralFiniteAdeles F, (a : ℤ) • y = x) ↔
      (∃ y ∈ integralFiniteAdeles F, ContinuousAddEquiv.mulLeft u y = x)
    simp only [hu]
  rw [heq]
  exact (ContinuousAddEquiv.mulLeft u).toHomeomorph.isOpenMap _ (integral_isOpen F)

end FiniteLevelHelpers

open FiniteLevelHelpers in

theorem finiteLevel_integer_bounds {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ≤ K ∧
      K ≤ (integralFiniteAdeles F).comap (integerScaleHom (b : ℤ)) ∧
      integerScaledSubgroup (a : ℤ) (integerFieldSubgroup F) ≤ finiteLevelFieldSubgroup K ∧
      finiteLevelFieldSubgroup K ≤ (integerFieldSubgroup F).comap (integerScaleHom (b : ℤ)) := by
  obtain ⟨a, ha, hlow⟩ := compact_open_bound (integralFiniteAdeles F) K (integral_isCompact F) hopen
  obtain ⟨b, hb, hupp⟩ := compact_open_bound K (integralFiniteAdeles F) hcompact (integral_isOpen F)
  have hl : integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ≤ K := by
    rintro x ⟨y, hy, rfl⟩
    exact hlow y hy
  refine ⟨a, b, ha, hb, hl, hupp, ?_, ?_⟩
  · intro x hx
    exact hl ((scaled_integral_diagonal_iff a ha x).mpr hx)
  · intro x hx
    apply (integral_diagonal_iff _).mp
    change algebraMap F (FiniteAdeleRing (𝓞 F) F) ((b : ℤ) • x) ∈ _
    rw [map_zsmul]
    exact hupp _ hx

theorem finiteLevelLattice_discrete {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    DiscreteTopology (finiteLevelLattice K) := by
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩ := finiteLevel_integer_bounds K hcompact hopen
  let g : finiteLevelLattice K → mixedEmbedding.integerLattice F := fun x =>
    ⟨(b : ℤ) • x.val, by
      obtain ⟨lam, hlam, heq⟩ := (mem_finiteLevelLattice_iff K x.val).mp x.property
      rw [← heq]
      obtain ⟨z, hz⟩ := h₄ hlam
      refine ⟨z, ?_⟩
      change mixedEmbedding F (algebraMap (𝓞 F) F z) = (b : ℤ) • mixedEmbedding F lam
      change algebraMap (𝓞 F) F z = (b : ℤ) • lam at hz
      rw [hz]
      exact (mixedEmbedding F).map_zsmul (b : ℤ) lam⟩
  apply DiscreteTopology.of_continuous_injective (f := g)
  · exact (continuous_subtype_val.zsmul (b : ℤ)).subtype_mk _
  · intro x y hxy
    apply Subtype.ext
    exact smul_right_injective (mixedEmbedding.mixedSpace F)
      (show (b : ℤ) ≠ 0 by exact_mod_cast hb.ne') (congrArg Subtype.val hxy)

theorem finiteLevelLattice_full_rank {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F))) :
    letI := finiteLevelLattice_discrete K hcompact hopen
    IsZLattice ℝ (finiteLevelLattice K) ∧
      Module.finrank ℤ (finiteLevelLattice K) = Module.finrank ℚ F := by
  letI := finiteLevelLattice_discrete K hcompact hopen
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩ := finiteLevel_integer_bounds K hcompact hopen
  have hspan : Submodule.span ℝ (mixedEmbedding.integerLattice F : Set (mixedEmbedding.mixedSpace F)) ≤
      Submodule.span ℝ (finiteLevelLattice K : Set (mixedEmbedding.mixedSpace F)) := by
    apply Submodule.span_le.mpr
    intro x hx
    change x ∈ Submodule.span ℝ (finiteLevelLattice K : Set (mixedEmbedding.mixedSpace F))
    obtain ⟨z, hz⟩ := hx
    change mixedEmbedding F (algebraMap (𝓞 F) F z) = x at hz
    have hax : (a : ℤ) • x ∈ finiteLevelLattice K := by
      apply (mem_finiteLevelLattice_iff K _).mpr
      refine ⟨(a : ℤ) • algebraMap (𝓞 F) F z, h₃ ?_, ?_⟩
      · exact ⟨algebraMap (𝓞 F) F z, ⟨z, rfl⟩, rfl⟩
      · rw [map_zsmul, hz]
    have hs := (Submodule.span ℝ (finiteLevelLattice K : Set (mixedEmbedding.mixedSpace F))).smul_mem
      ((a : ℝ)⁻¹) (Submodule.subset_span hax)
    simpa only [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ a x,
      smul_smul, inv_mul_cancel₀ (show (a : ℝ) ≠ 0 by exact_mod_cast ha.ne'), one_smul] using hs
  letI : IsZLattice ℝ (finiteLevelLattice K) := ⟨by
    apply top_unique
    rw [← IsZLattice.span_top (L := mixedEmbedding.integerLattice F)]
    exact hspan⟩
  exact ⟨inferInstance, (ZLattice.rank ℝ (finiteLevelLattice K)).trans
    (mixedEmbedding.finrank F)⟩

open FiniteLevelHelpers in

theorem finiteLevel_quotient_comparison {F : Type*} [Field F] [NumberField F]
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hcompact : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (hopen : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)))
    (a : ℕ) (ha : 0 < a)
    (hlevel : integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) ≤ K) :
    let H := (integerScaledSubgroup (a : ℤ) (integerFieldSubgroup F)).comap
      (finiteLevelFieldSubgroup K).subtype
    let U := (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)).comap K.subtype
    Finite (finiteLevelFieldSubgroup K ⧸ H) ∧ Finite (K ⧸ U) ∧
      ∃ e : (finiteLevelFieldSubgroup K ⧸ H) ≃+ (K ⧸ U),
        ∀ x : finiteLevelFieldSubgroup K,
          e (QuotientAddGroup.mk x) = QuotientAddGroup.mk (finiteLevelDiagonal K x) := by
  let H := (integerScaledSubgroup (a : ℤ) (integerFieldSubgroup F)).comap
      (finiteLevelFieldSubgroup K).subtype
  let U := (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)).comap K.subtype
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  letI : DiscreteTopology (K ⧸ U) := QuotientAddGroup.discreteTopology
    ((scaled_integral_isOpen a ha).preimage continuous_subtype_val)
  letI : Finite (K ⧸ U) := finite_of_compact_of_discrete
  let φ : finiteLevelFieldSubgroup K →+ (K ⧸ U) :=
    (QuotientAddGroup.mk' U).comp (finiteLevelDiagonal K)
  have hker : H = φ.ker := by
    ext x
    change ((x : F) ∈ integerScaledSubgroup (a : ℤ) (integerFieldSubgroup F)) ↔
      QuotientAddGroup.mk (finiteLevelDiagonal K x) = (0 : K ⧸ U)
    rw [QuotientAddGroup.eq_zero_iff]
    exact (scaled_integral_diagonal_iff a ha (x : F)).symm
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let V := {y : FiniteAdeleRing (𝓞 F) F |
      y - x.val ∈ integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)}
    have hV : IsOpen V := (scaled_integral_isOpen a ha).preimage (continuous_id.sub continuous_const)
    have hxV : x.val ∈ V := by
      change x.val - x.val ∈ integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)
      simp
    obtain ⟨lam, hlam⟩ := (finiteAdele_dense F).exists_mem_open hV ⟨x.val, hxV⟩
    have hlamK : algebraMap F (FiniteAdeleRing (𝓞 F) F) lam ∈ K := by
      have ht := K.add_mem (hlevel hlam) x.property
      simpa only [sub_add_cancel] using ht
    refine ⟨⟨lam, hlamK⟩, ?_⟩
    change QuotientAddGroup.mk (finiteLevelDiagonal K ⟨lam, hlamK⟩) = QuotientAddGroup.mk x
    apply QuotientAddGroup.eq.mpr
    change -algebraMap F (FiniteAdeleRing (𝓞 F) F) lam + x.val ∈
      integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)
    have ht : -(algebraMap F (FiniteAdeleRing (𝓞 F) F) lam - x.val) ∈
        integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F) :=
      (integerScaledSubgroup (a : ℤ) (integralFiniteAdeles F)).neg_mem hlam
    simpa only [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm] using ht
  let e : (finiteLevelFieldSubgroup K ⧸ H) ≃+ (K ⧸ U) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  have hfin : Finite (finiteLevelFieldSubgroup K ⧸ H) := Finite.of_equiv _ e.symm.toEquiv
  refine ⟨hfin, inferInstance, e, ?_⟩
  intro x
  change QuotientAddGroup.kerLift φ
    (QuotientAddGroup.quotientAddEquivOfEq hker (QuotientAddGroup.mk x)) = _
  rw [QuotientAddGroup.quotientAddEquivOfEq_mk, QuotientAddGroup.kerLift_mk]
  rfl

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.RankTwo.LocalIntegralOrbits
section






open scoped Pointwise

namespace DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

 abbrev Place (F : Type*) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)

 def evaluation (F : Type*) [Field F] [NumberField F] (v : Place F) :
    Adeles F →+* v.adicCompletion F where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

 def evaluatedVector (F : Type*) [Field F] [NumberField F] (v : Place F)
    (x : Matrix (Fin 2) (Fin 1) (Adeles F)) :
    Matrix (Fin 2) (Fin 1) (v.adicCompletion F) := fun i j => x i j v

 def localIntegralVectors (F : Type*) [Field F] [NumberField F] (v : Place F) :
    Set (Matrix (Fin 2) (Fin 1) (v.adicCompletion F)) :=
  {x | ∀ i j, x i j ∈ v.adicCompletionIntegers F}

private lemma evaluatedVector_smul (F : Type*) [Field F] [NumberField F]
    (v : Place F) (g : AdelicGL F)
    (x : Matrix (Fin 2) (Fin 1) (Adeles F)) :
    evaluatedVector F v (g • x) =
      Matrix.GeneralLinearGroup.map (evaluation F v) g • evaluatedVector F v x := by
  change (g.val * x).map (evaluation F v) =
    g.val.map (evaluation F v) * x.map (evaluation F v)
  exact Matrix.map_mul (f := evaluation F v)

private lemma localTranslatedLattice_eq_smul (F : Type*) [Field F] [NumberField F]
    (v : Place F) (g : AdelicGL F) :
    localTranslatedLattice F g v =
      Matrix.GeneralLinearGroup.map (evaluation F v) g • localIntegralVectors F v := rfl

theorem local_lattice_right_orbit (F : Type*) [Field F] [NumberField F] :
    ∀ g g' : AdelicGL F,
      (∀ v, localTranslatedLattice F g v = localTranslatedLattice F g' v) →
        ∃ k : integralGL F, g' = g * k := by
  intro g g' h
  let k : AdelicGL F := g⁻¹ * g'
  have hkLocal (v : Place F) :
      Matrix.GeneralLinearGroup.map (evaluation F v) k • localIntegralVectors F v =
        localIntegralVectors F v := by
    have hv := h v
    rw [localTranslatedLattice_eq_smul, localTranslatedLattice_eq_smul] at hv
    dsimp [k]
    rw [map_mul, map_inv, mul_smul, ← hv, inv_smul_smul]
  have hk : k ∈ integralGL F := by
    change k ∈ MulAction.stabilizer (AdelicGL F) (integralVectors F)
    rw [MulAction.mem_stabilizer_iff]
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change (∀ i j v, (k⁻¹ • x) i j v ∈ v.adicCompletionIntegers F) ↔
      (∀ i j v, x i j v ∈ v.adicCompletionIntegers F)
    have hv (v : Place F) :
        evaluatedVector F v (k⁻¹ • x) ∈ localIntegralVectors F v ↔
          evaluatedVector F v x ∈ localIntegralVectors F v := by
      rw [evaluatedVector_smul, map_inv,
        ← Set.mem_smul_set_iff_inv_smul_mem, hkLocal]
    constructor
    · intro hx i j v
      exact (hv v).mp (fun i j => hx i j v) i j
    · intro hx i j v
      exact (hv v).mpr (fun i j => hx i j v) i j
  refine ⟨⟨k, hk⟩, ?_⟩
  simp [k]

end DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.RankTwo.RationalIntersectionRealization
section







open scoped Pointwise nonZeroDivisors NumberField

open IsDedekindDomain NumberField

namespace DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

private theorem counts_nonneg_integral (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0)
    (h : ∀ v, 0 ≤ FractionalIdeal.count F v I) : I ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hI]
  apply finprod_induction (fun J : FractionalIdeal (RingOfIntegers F)⁰ F => J ≤ 1)
  · exact le_rfl
  · intro J J' hJ hJ'
    simpa using mul_le_mul' hJ hJ'
  · intro v
    exact zpow_le_one₀ (bot_lt_iff_ne_bot.mpr
      (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))
      FractionalIdeal.coeIdeal_le_one (h v)
private theorem ideal_le_of_counts (F : Type*) [Field F] [NumberField F]
    (I J : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, FractionalIdeal.count F v J ≤ FractionalIdeal.count F v I) : I ≤ J := by
  have hi := counts_nonneg_integral F (I * J⁻¹) (mul_ne_zero hI (inv_ne_zero hJ)) (by
    intro v
    rw [FractionalIdeal.count_mul F v hI (inv_ne_zero hJ), FractionalIdeal.count_inv]
    exact sub_nonneg.mpr (h v))
  have hh := mul_le_mul_right hi J
  rw [mul_comm J (I * J⁻¹), mul_assoc, inv_mul_cancel₀ hJ, mul_one] at hh
  simpa only [mul_one] using hh

private theorem ideal_mem_counts (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) (x : F) (hx : x ≠ 0) :
    x ∈ I ↔ ∀ v, FractionalIdeal.count F v I ≤
      -WithZero.log (v.valuation F x) := by
  have hc (v : HeightOneSpectrum (RingOfIntegers F)) :
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (RingOfIntegers F)⁰ x) =
      -WithZero.log (v.valuation F x) := by
    simpa [coe_toPrincipalIdeal] using IdeleGroup.count_toPrincipalIdeal (Units.mk0 x hx) v
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  constructor
  · intro h v
    rw [← hc]
    exact FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) h
  · intro h
    apply ideal_le_of_counts F _ _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) hI
    intro v
    simpa [hc] using h v

private theorem scalar_intersection (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0)
    (a : FiniteIdeleGroup F) (ha : FiniteIdeleGroup.fractionalIdeal a = Units.mk0 I hI)
    (x : F) :
    x ∈ I ↔ ∀ v, (a v)⁻¹.val * algebraMap F (v.adicCompletion F) x ∈
      v.adicCompletionIntegers F := by
  by_cases hx : x = 0
  · subst x; simp [FractionalIdeal.zero_mem]
  rw [ideal_mem_counts F I hI x hx]
  have hc (v : HeightOneSpectrum (RingOfIntegers F)) :
      FractionalIdeal.count F v I = -WithZero.log (Valued.v (a v).val) := by
    have h := FractionalIdealGroup.count_factorization (FiniteIdeleGroup.valuationVector a) v
    change FractionalIdeal.count F v (FiniteIdeleGroup.fractionalIdeal a).val = _ at h
    simpa [ha, FiniteIdeleGroup.valuationVector_apply, FiniteIdeleGroup.localOrder_apply] using h
  apply forall_congr'
  intro v
  rw [hc, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul]
  rw [show Valued.v (a v)⁻¹.val = (Valued.v (a v).val)⁻¹ by simp]
  change -(Valued.v (a v).val).log ≤ -(v.valuation F x).log ↔
    (Valued.v (a v).val)⁻¹ * Valued.v (WithVal.toVal (v.valuation F) x : v.adicCompletion F) ≤ 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hv : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  have hav : Valued.v (a v).val ≠ 0 := by simp
  rw [← WithZero.log_le_log (by simp [hav, hv]) one_ne_zero,
    WithZero.log_mul (inv_ne_zero hav) hv, WithZero.log_inv]
  simp only [WithZero.log_one]
  omega

 noncomputable def rankTwoDiagonal (F : Type*) [Field F] [NumberField F]
    (u : (Adeles F)ˣ) : AdelicGL F where
  val := Matrix.diagonal (fun i => if i = 0 then 1 else u.val)
  inv := Matrix.diagonal (fun i => if i = 0 then 1 else u.inv)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j; simp only [Matrix.diagonal_apply_eq, Pi.mul_apply]
      split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij, hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j; simp only [Matrix.diagonal_apply_eq, Pi.mul_apply]
      split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij, hij]

private theorem coordinate_realization (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) :
    ∃ g : AdelicGL F, ∀ x : F × F,
      x ∈ coordinateLattice (RingOfIntegers F) F 1 I ↔
        diagonalVector F x ∈ g • integralVectors F := by
  obtain ⟨a, ha⟩ := FiniteIdeleGroup.fractionalIdeal_surjective (Units.mk0 I hI)
  let u := IdeleGroup.finiteEquivFiniteAdeleUnits a
  refine ⟨rankTwoDiagonal F u, ?_⟩
  intro x
  change x ∈ coordinateLattice (RingOfIntegers F) F 1 I ↔
    diagonalVector F x ∈ rankTwoDiagonal F u • integralVectors F
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have hd (i : Fin 2) (j : Fin 1) (v : HeightOneSpectrum (RingOfIntegers F)) :
      (((rankTwoDiagonal F u)⁻¹ • diagonalVector F x) i j) v =
      if i = 0 then algebraMap F (v.adicCompletion F) x.1
      else (a v)⁻¹.val * algebraMap F (v.adicCompletion F) x.2 := by
    change ((Matrix.diagonal (fun i : Fin 2 => if i = 0 then 1 else u.inv) * diagonalVector F x) i j) v = _
    rw [Matrix.diagonal_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ite_true, one_mul, diagonalVector]
      rfl
    · simp only [Fin.isValue, Fin.reduceEq, ite_false, diagonalVector]
      change u.inv v * algebraMap F (v.adicCompletion F) x.2 = _
      rfl
  have hfirst : x.1 ∈ (1 : FractionalIdeal (RingOfIntegers F)⁰ F) ↔
      ∀ v : HeightOneSpectrum (RingOfIntegers F),
        algebraMap F (v.adicCompletion F) x.1 ∈ v.adicCompletionIntegers F := by

    simpa using scalar_intersection F 1 one_ne_zero (1 : FiniteIdeleGroup F) (by simp) x.1
  change (x.1 ∈ (1 : FractionalIdeal (RingOfIntegers F)⁰ F) ∧ x.2 ∈ I) ↔ _
  rw [hfirst, scalar_intersection F I hI a ha x.2]
  constructor
  · rintro ⟨h1, h2⟩ i j v
    rw [hd]
    split_ifs
    · exact h1 v
    · exact h2 v
  · intro h
    change (∀ i j v, (((rankTwoDiagonal F u)⁻¹ • diagonalVector F x) i j) v ∈
      v.adicCompletionIntegers F) at h
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have hh := h 0 0 v
      rw [hd] at hh
      simpa using hh
    · have hh := h 1 0 v
      rw [hd] at hh
      simpa only [Fin.reduceEq, if_false] using hh

 noncomputable def rationalAction (F : Type*) [Field F] (h : RationalGL F) :
    (F × F) ≃ₗ[F] (F × F) :=
  (LinearEquiv.finTwoArrow F F).symm.trans
    ((Matrix.GeneralLinearGroup.toLin h).toLinearEquiv.trans
      (LinearEquiv.finTwoArrow F F))

private theorem diagonal_action (F : Type*) [Field F] [NumberField F]
    (h : RationalGL F) (x : F × F) :
    diagonalVector F (rationalAction F h x) = diagonalGL F h • diagonalVector F x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalVector, rationalAction, diagonalGL,
      Matrix.GeneralLinearGroup.smul_def, Matrix.GeneralLinearGroup.toLin_apply,
      Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, LinearEquiv.finTwoArrow, finTwoArrowEquiv]

private theorem rationalAction_surjective (F : Type*) [Field F]
    (e : (F × F) ≃ₗ[F] (F × F)) : ∃ h : RationalGL F, rationalAction F h = e := by
  let t := LinearEquiv.finTwoArrow F F
  let u := t.trans (e.trans t.symm)
  let h := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv u)
  refine ⟨h, ?_⟩
  apply LinearEquiv.ext
  intro x
  change t (((Matrix.GeneralLinearGroup.toLin h).toLinearEquiv) (t.symm x)) = e x
  dsimp only [h]
  rw [MulEquiv.apply_symm_apply]
  change t (u (t.symm x)) = e x
  simp [u]

theorem full_lattice_adelic_realization (F : Type*) [Field F] [NumberField F] :
    ∀ M : FullLattice (NumberField.RingOfIntegers F) F,
      ∃ g : AdelicGL F, ∀ x : F × F,
        x ∈ M.val ↔ diagonalVector F x ∈ g • integralVectors F := by
  intro M
  obtain ⟨I, hI, e, he, _⟩ := kp_cusp_rank_two_normal_form (RingOfIntegers F) F M
  obtain ⟨h, hh⟩ := rationalAction_surjective F e
  obtain ⟨g, hg⟩ := coordinate_realization F I hI
  refine ⟨(diagonalGL F h)⁻¹ * g, ?_⟩
  intro x
  have hm : x ∈ M.val ↔ e x ∈ coordinateLattice (RingOfIntegers F) F 1 I := by
    rw [← he]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      exact e.injective heq ▸ hy
  rw [hm, hg]
  rw [← hh, diagonal_action, mul_smul]
  conv_rhs => rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]

end DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.PGL.SteinitzClassObstruction
section







section

open scoped Pointwise

namespace DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

private theorem intersection_mem (F : Type*) [Field F] [NumberField F]
    (g : AdelicGL F) (x : F × F) :
    x ∈ (intersectionLattice F g).val ↔ diagonalVector F x ∈ g • integralVectors F :=
  (Classical.choose_spec ((bounded_crt_lattice_and_projective_compact F).2 g)).1 x

theorem intersectionLattice_mul_integral (F : Type*) [Field F] [NumberField F]
    (g : AdelicGL F) (k : integralGL F) :
    intersectionLattice F (g * k) = intersectionLattice F g := by
  apply Subtype.ext
  apply Submodule.ext
  intro x
  rw [intersection_mem, intersection_mem, mul_smul]
  have hk : (k : AdelicGL F) • integralVectors F = integralVectors F :=
    MulAction.mem_stabilizer_iff.mp k.property
  rw [hk]

 noncomputable def rationalVectorAction (F : Type*) [Field F] (h : RationalGL F) :
    (F × F) ≃ₗ[F] (F × F) :=
  (LinearEquiv.finTwoArrow F F).symm.trans
    ((Matrix.GeneralLinearGroup.toLin h).toLinearEquiv.trans
      (LinearEquiv.finTwoArrow F F))

private theorem diagonalVector_action (F : Type*) [Field F] [NumberField F]
    (h : RationalGL F) (x : F × F) :
    diagonalVector F (rationalVectorAction F h x) = diagonalGL F h • diagonalVector F x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalVector, rationalVectorAction, diagonalGL,
      Matrix.GeneralLinearGroup.smul_def, Matrix.GeneralLinearGroup.toLin_apply,
      Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, LinearEquiv.finTwoArrow, finTwoArrowEquiv]

private theorem intersectionLattice_diagonal_map (F : Type*) [Field F] [NumberField F]
    (h : RationalGL F) (g : AdelicGL F) :
    Submodule.map ((rationalVectorAction F h).toLinearMap.restrictScalars
      (NumberField.RingOfIntegers F)) (intersectionLattice F g).val =
        (intersectionLattice F (diagonalGL F h * g)).val := by
  let e := rationalVectorAction F h
  apply Submodule.ext
  intro x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [intersection_mem, mul_smul]
    change diagonalVector F (rationalVectorAction F h y) ∈ _
    rw [diagonalVector_action]
    exact Set.smul_mem_smul_set (intersection_mem F g y |>.mp hy)
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    rw [intersection_mem]
    have he : diagonalVector F x = diagonalGL F h • diagonalVector F (e.symm x) := by
      simpa only [← show e = rationalVectorAction F h from rfl, e.apply_symm_apply] using
        diagonalVector_action F h (e.symm x)
    rw [intersection_mem, mul_smul, he] at hx
    exact (Set.smul_mem_smul_set_iff).mp hx

theorem intersectionLattice_diagonal_equivalent (F : Type*) [Field F] [NumberField F]
    (h : RationalGL F) (g : AdelicGL F) :
    latticeEquivalent (NumberField.RingOfIntegers F) F
      (intersectionLattice F g).val (intersectionLattice F (diagonalGL F h * g)).val :=
  ⟨rationalVectorAction F h, intersectionLattice_diagonal_map F h g⟩

theorem intersectionLattice_doubleCoset_rel (F : Type*) [Field F] [NumberField F]
    {g g' : AdelicGL F}
    (hrel : DoubleCoset.setoid ((diagonalGL F).range : Set (AdelicGL F))
      (integralGL F : Set (AdelicGL F)) g g') :
    latticeSetoid (NumberField.RingOfIntegers F) F
      (intersectionLattice F g) (intersectionLattice F g') := by
  obtain ⟨h, ⟨a, rfl⟩, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
  rw [show intersectionLattice F (diagonalGL F a * g * k) =
      intersectionLattice F (diagonalGL F a * g) from
    intersectionLattice_mul_integral F _ ⟨k, hk⟩]
  exact intersectionLattice_diagonal_equivalent F a g

noncomputable def glLatticeMap (F : Type*) [Field F] [NumberField F] :
    DoubleCoset.Quotient ((diagonalGL F).range : Set (AdelicGL F))
      (integralGL F : Set (AdelicGL F)) →
      Quotient (latticeSetoid (NumberField.RingOfIntegers F) F) :=
  Quotient.map (intersectionLattice F) (fun {_ _} h => intersectionLattice_doubleCoset_rel F h)

@[simp] theorem glLatticeMap_mk (F : Type*) [Field F] [NumberField F] (g : AdelicGL F) :
    glLatticeMap F (DoubleCoset.mk (diagonalGL F).range (integralGL F) g) =
      Quotient.mk (latticeSetoid (NumberField.RingOfIntegers F) F) (intersectionLattice F g) := rfl

private theorem rationalVectorAction_surjective (F : Type*) [Field F] :
    Function.Surjective (rationalVectorAction F) := by
  intro e
  let t := LinearEquiv.finTwoArrow F F
  let l := t.trans (e.trans t.symm)
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv l), ?_⟩
  apply LinearEquiv.ext
  intro x
  simp [rationalVectorAction, l, t]

theorem glLatticeMap_injective_of_local_detection (F : Type*) [Field F] [NumberField F]
    (hlocal : ∀ g g' : AdelicGL F,
      (∀ v, localTranslatedLattice F g v = localTranslatedLattice F g' v) →
        ∃ k : integralGL F, g' = g * k) :
    Function.Injective (glLatticeMap F) := by
  intro q q' heq
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  obtain ⟨g', rfl⟩ := Quotient.exists_rep q'
  obtain ⟨e, he⟩ := Quotient.eq.mp heq
  obtain ⟨a, rfl⟩ := rationalVectorAction_surjective F e
  have hm : intersectionLattice F (diagonalGL F a * g) = intersectionLattice F g' := by
    apply Subtype.ext
    exact (intersectionLattice_diagonal_map F a g).symm.trans he
  have hl : ∀ v, localTranslatedLattice F (diagonalGL F a * g) v =
      localTranslatedLattice F g' v := by
    intro v
    have h₁ := (Classical.choose_spec
      ((bounded_crt_lattice_and_projective_compact F).2 (diagonalGL F a * g))).2 v
    have h₂ := (Classical.choose_spec
      ((bounded_crt_lattice_and_projective_compact F).2 g')).2 v
    change closure (localVector F v '' ((intersectionLattice F (diagonalGL F a * g)).val :
      Set (F × F))) = _ at h₁
    change closure (localVector F v '' ((intersectionLattice F g').val : Set (F × F))) = _ at h₂
    rw [hm] at h₁
    exact h₁.symm.trans h₂
  obtain ⟨k, hk⟩ := hlocal _ _ hl
  exact DoubleCoset.eq.mpr ⟨diagonalGL F a, ⟨a, rfl⟩, k, k.property, hk⟩

theorem glLatticeMap_surjective_of_trivializations (F : Type*) [Field F] [NumberField F]
    (htriv : ∀ M : FullLattice (NumberField.RingOfIntegers F) F,
      ∃ g : AdelicGL F, ∀ x : F × F,
        x ∈ M.val ↔ diagonalVector F x ∈ g • integralVectors F) :
    Function.Surjective (glLatticeMap F) := by
  intro q
  obtain ⟨M, rfl⟩ := Quotient.exists_rep q
  obtain ⟨g, hg⟩ := htriv M
  refine ⟨DoubleCoset.mk (diagonalGL F).range (integralGL F) g, ?_⟩
  rw [glLatticeMap_mk]
  have hm : intersectionLattice F g = M := by
    apply Subtype.ext
    apply Submodule.ext
    intro x
    exact (intersection_mem F g x).trans (hg x).symm
  rw [hm]

theorem gl_lattice_equivalence_of_local_inputs (F : Type*) [Field F] [NumberField F]
    (hlocal : ∀ g g' : AdelicGL F,
      (∀ v, localTranslatedLattice F g v = localTranslatedLattice F g' v) →
        ∃ k : integralGL F, g' = g * k)
    (htriv : ∀ M : FullLattice (NumberField.RingOfIntegers F) F,
      ∃ g : AdelicGL F, ∀ x : F × F,
        x ∈ M.val ↔ diagonalVector F x ∈ g • integralVectors F) :
    ∃ e : DoubleCoset.Quotient ((diagonalGL F).range : Set (AdelicGL F))
        (integralGL F : Set (AdelicGL F)) ≃
        Quotient (latticeSetoid (NumberField.RingOfIntegers F) F),
      ∀ g : AdelicGL F,
        e (DoubleCoset.mk (diagonalGL F).range (integralGL F) g) =
          Quotient.mk (latticeSetoid (NumberField.RingOfIntegers F) F)
            (intersectionLattice F g) := by
  refine ⟨Equiv.ofBijective (glLatticeMap F)
    ⟨glLatticeMap_injective_of_local_detection F hlocal,
      glLatticeMap_surjective_of_trivializations F htriv⟩, ?_⟩
  intro g
  rfl

theorem gl_lattice_equivalence (F : Type*) [Field F] [NumberField F] :
    ∃ e : DoubleCoset.Quotient
        ((diagonalGL F).range : Set (AdelicGL F))
        (integralGL F : Set (AdelicGL F)) ≃
        Quotient (latticeSetoid (NumberField.RingOfIntegers F) F),
      ∀ g : AdelicGL F,
        e (DoubleCoset.mk (diagonalGL F).range (integralGL F) g) =
          Quotient.mk (latticeSetoid (NumberField.RingOfIntegers F) F)
            (intersectionLattice F g) := by
  exact gl_lattice_equivalence_of_local_inputs F
    (local_lattice_right_orbit F) (full_lattice_adelic_realization F)

end DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

end

section

open scoped Pointwise

namespace DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

theorem projective_class_finiteness (F : Type*) [Field F] [NumberField F] :
    Finite (DoubleCoset.Quotient
      ((diagonalPG F).range : Set (AdelicPG F))
      (integralPG F : Set (AdelicPG F))) := by
  classical
  obtain ⟨e, _⟩ := gl_lattice_equivalence F
  letI := kp_cusp_numberField_lattice_quotient_finite F
  letI : Finite (DoubleCoset.Quotient
      ((diagonalGL F).range : Set (AdelicGL F))
      (integralGL F : Set (AdelicGL F))) := Finite.of_injective e e.injective
  let q : DoubleCoset.Quotient
      ((diagonalGL F).range : Set (AdelicGL F))
      (integralGL F : Set (AdelicGL F)) →
      DoubleCoset.Quotient ((diagonalPG F).range : Set (AdelicPG F))
        (integralPG F : Set (AdelicPG F)) :=
    Quotient.lift (fun g => DoubleCoset.mk (diagonalPG F).range (integralPG F)
      (Matrix.ProjGenLinGroup.mk g)) (by
        intro a b hab
        obtain ⟨h, hh, k, hk, he⟩ := DoubleCoset.rel_iff.mp hab
        apply DoubleCoset.eq.mpr
        refine ⟨Matrix.ProjGenLinGroup.mk h, ?_,
          Matrix.ProjGenLinGroup.mk k, ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := hh
          exact ⟨Matrix.ProjGenLinGroup.mk r, rfl⟩
        · exact Subgroup.mem_map.mpr ⟨k, hk, rfl⟩
        · simpa only [map_mul] using congrArg Matrix.ProjGenLinGroup.mk he)
  apply Finite.of_surjective q
  intro z
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  exact ⟨DoubleCoset.mk (diagonalGL F).range (integralGL F) a, rfl⟩

theorem projective_topological_group (F : Type*) [Field F] [NumberField F] :
    letI := projectiveTopology F; IsTopologicalGroup (AdelicPG F) := by
  letI := projectiveTopology F
  letI : IsTopologicalGroup (AdelicGL F) := by
    unfold AdelicGL Matrix.GeneralLinearGroup
    infer_instance
  change IsTopologicalGroup (AdelicGL F ⧸ Subgroup.center (AdelicGL F))
  infer_instance

theorem finite_doubleCoset_refine_open
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H K U : Subgroup G) (hK : IsCompact (K : Set G))
    (hU : IsOpen (U : Set G))
    (hfinite : Finite (DoubleCoset.Quotient (H : Set G) (K : Set G))) :
    Finite (DoubleCoset.Quotient (H : Set G) (U : Set G)) := by
  classical
  letI := hfinite
  let S : Set G := ⋃ q : DoubleCoset.Quotient (H : Set G) (K : Set G),
    (fun k => q.out * k) '' (K : Set G)
  have hS : IsCompact S := isCompact_iUnion fun q =>
    hK.image (continuous_const_mul q.out)
  let O : G → Set G := fun a => (fun u => a * u) '' (U : Set G)
  have hopen : ∀ a, IsOpen (O a) := fun a => isOpenMap_mul_left a _ hU
  have hcover : S ⊆ ⋃ a, O a := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, 1, U.one_mem, mul_one x⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover O hopen hcover
  apply Finite.of_surjective (fun a : t => DoubleCoset.mk H U a.val)
  intro z
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  let q := DoubleCoset.mk H K g
  obtain ⟨h, hh, k, hk, hg⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' q)
  have hx : q.out * k ∈ S := Set.mem_iUnion.mpr ⟨q, k, hk, rfl⟩
  obtain ⟨a, ha, u, hu, he⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine ⟨⟨a, ha⟩, DoubleCoset.eq.mpr ⟨h, hh, u, hu, ?_⟩⟩
  calc
    g = h * q.out * k := hg
    _ = h * (q.out * k) := mul_assoc _ _ _
    _ = h * (a * u) := congrArg (h * ·) he.symm
    _ = h * a * u := (mul_assoc _ _ _).symm

theorem finite_doubleCoset_at_open_level
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H K U : Subgroup G) (hKcompact : IsCompact (K : Set G))
    (hKopen : IsOpen (K : Set G)) (hUopen : IsOpen (U : Set G))
    (hfinite : Finite (DoubleCoset.Quotient (H : Set G) (K : Set G))) :
    Finite (DoubleCoset.Quotient (H : Set G) (U : Set G)) := by
  have hV := finite_doubleCoset_refine_open H K (K ⊓ U) hKcompact
    (hKopen.inter hUopen) hfinite
  let q : DoubleCoset.Quotient (H : Set G) ((K ⊓ U : Subgroup G) : Set G) →
      DoubleCoset.Quotient (H : Set G) (U : Set G) :=
    Quotient.lift (DoubleCoset.mk H U) (by
      intro a b hab
      obtain ⟨h, hh, v, hv, he⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.eq.mpr ⟨h, hh, v, hv.2, he⟩)
  letI := hV
  apply Finite.of_surjective q
  intro z
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  exact ⟨DoubleCoset.mk H (K ⊓ U) g, rfl⟩

end DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

end

section

open scoped Pointwise

namespace DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

def idealVectors (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    Set (Matrix (Fin 2) (Fin 1) F) :=
  {x | (∃ a : NumberField.RingOfIntegers F, algebraMap _ F a = x 0 0) ∧ x 1 0 ∈ I}

noncomputable def idealProjectiveAut (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    Subgroup (RationalPG F) :=
  (MulAction.stabilizer (RationalGL F) (idealVectors F I)).map Matrix.ProjGenLinGroup.mk

noncomputable def levelStabilizer (F : Type*) [Field F] [NumberField F]
    (U : Subgroup (AdelicPG F)) (g : AdelicPG F) : Subgroup (RationalPG F) :=
  (U.map (MulAut.conj g).toMonoidHom).comap (diagonalPG F)

theorem open_finite_relative_index_compact
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K U : Subgroup G) (hK : IsCompact (K : Set G)) (hU : IsOpen (U : Set G)) :
    U.IsFiniteRelIndex K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hopen := K.subgroupOf_isOpen U hU
  letI := (U.subgroupOf K).quotient_finite_of_isOpen hopen
  exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
    (Subgroup.finiteIndex_of_finite_quotient)

theorem compact_open_commensurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U K : Subgroup G) (hUcompact : IsCompact (U : Set G))
    (hUopen : IsOpen (U : Set G)) (hKcompact : IsCompact (K : Set G))
    (hKopen : IsOpen (K : Set G)) : U.Commensurable K :=
  ⟨open_finite_relative_index_compact K U hKcompact hUopen,
    open_finite_relative_index_compact U K hUcompact hKopen⟩

theorem level_stabilizers_commensurable_standard
    (F : Type*) [Field F] [NumberField F]
    (U : Subgroup (AdelicPG F))
    (hUcompact : letI := projectiveTopology F; IsCompact (U : Set (AdelicPG F)))
    (hUopen : letI := projectiveTopology F; IsOpen (U : Set (AdelicPG F)))
    (g : AdelicPG F) :
    (levelStabilizer F U g).Commensurable (levelStabilizer F (integralPG F) g) ∧
    (levelStabilizer F (U ⊓ integralPG F) g).Commensurable
      (levelStabilizer F (integralPG F) g) := by
  letI := projectiveTopology F
  letI := projective_topological_group F
  obtain ⟨hKcompact, hKopen⟩ := integralPG_compact_open F
  have hUK := compact_open_commensurable U (integralPG F)
    hUcompact hUopen hKcompact hKopen
  constructor
  · exact (hUK.map (MulAut.conj g).toMonoidHom).comap (diagonalPG F)
  · exact ((hUK.inf_left (.refl (integralPG F))).map
      (MulAut.conj g).toMonoidHom).comap (diagonalPG F)

theorem standard_stabilizers_commensurable_identity
    (F : Type*) [Field F] [NumberField F] (g : AdelicPG F) :
    (levelStabilizer F (integralPG F) g).Commensurable
      (levelStabilizer F (integralPG F) 1) := by
  letI := projectiveTopology F
  letI := projective_topological_group F
  obtain ⟨hc, ho⟩ := integralPG_compact_open F
  have hc' : IsCompact
      ((integralPG F).map (MulAut.conj g).toMonoidHom : Set (AdelicPG F)) := by
    rw [Subgroup.coe_map]
    exact hc.image ((continuous_const_mul g).mul_const g⁻¹)
  have ho' : IsOpen
      ((integralPG F).map (MulAut.conj g).toMonoidHom : Set (AdelicPG F)) := by
    rw [Subgroup.coe_map]
    change IsOpen ((fun x => g * x * g⁻¹) '' (integralPG F : Set (AdelicPG F)))
    rw [show (fun x => g * x * g⁻¹) =
      (fun x => x * g⁻¹) ∘ (fun x => g * x) from rfl, Set.image_comp]
    exact isOpenMap_mul_right g⁻¹ _ (isOpenMap_mul_left g _ ho)
  have h := compact_open_commensurable
    ((integralPG F).map (MulAut.conj g).toMonoidHom) (integralPG F) hc' ho' hc ho
  have h1 : (MulAut.conj (1 : AdelicPG F)).toMonoidHom = MonoidHom.id _ := by
    ext x
    simp
  simpa only [levelStabilizer, h1, Subgroup.map_id] using h.comap (diagonalPG F)

theorem standard_stabilizer_class_obstruction_of_identity
    (F : Type*) [Field F] [NumberField F]
    (h : (levelStabilizer F (integralPG F) 1).Commensurable
      (idealProjectiveAut F 1)) (g : AdelicPG F) :
    ∃ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
      (a : RationalPG F), I ≠ 0 ∧
      (levelStabilizer F (integralPG F) g).Commensurable
        ((idealProjectiveAut F I).map (MulAut.conj a).toMonoidHom) := by
  refine ⟨1, 1, one_ne_zero, ?_⟩
  have h1 : (MulAut.conj (1 : RationalPG F)).toMonoidHom = MonoidHom.id _ := by
    ext x
    simp
  rw [h1, Subgroup.map_id]
  exact (standard_stabilizers_commensurable_identity F g).trans h

theorem idealVectors_one_mem (F : Type*) [Field F] [NumberField F]
    (x : Matrix (Fin 2) (Fin 1) F) :
    x ∈ idealVectors F 1 ↔ ∀ i j, ∃ a : NumberField.RingOfIntegers F,
      algebraMap _ F a = x i j := by
  simp only [idealVectors, Set.mem_setOf_eq, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨h0, h1⟩ i j
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1
  · intro h
    exact ⟨h 0 0, h 1 0⟩

theorem rational_stabilizer_entries (F : Type*) [Field F] [NumberField F]
    (A : RationalGL F)
    (hA : A ∈ MulAction.stabilizer (RationalGL F) (idealVectors F 1)) :
    ∀ i j, ∃ a : NumberField.RingOfIntegers F, algebraMap _ F a = A.val i j := by
  intro i j
  have he : Matrix.single j (0 : Fin 1) (1 : F) ∈ idealVectors F 1 := by
    rw [idealVectors_one_mem]
    intro k l
    simp only [Matrix.single, Matrix.of_apply]
    split_ifs
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  have hh : A • Matrix.single j (0 : Fin 1) (1 : F) ∈ idealVectors F 1 := by
    rw [← MulAction.mem_stabilizer_iff.mp hA]
    exact Set.smul_mem_smul_set he
  have h := (idealVectors_one_mem F _).mp hh i 0
  fin_cases j <;> simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply,
    Matrix.single, Matrix.of_apply] using h

theorem diagonalGL_integral_of_rational_stabilizer (F : Type*) [Field F] [NumberField F]
    (A : RationalGL F)
    (hA : A ∈ MulAction.stabilizer (RationalGL F) (idealVectors F 1)) :
    diagonalGL F A ∈ integralGL F := by
  have entries (B : RationalGL F)
      (hB : B ∈ MulAction.stabilizer (RationalGL F) (idealVectors F 1)) :
      ∀ i j v, (diagonalGL F B).val i j v ∈ v.adicCompletionIntegers F := by
    intro i j v
    obtain ⟨a, ha⟩ := rational_stabilizer_entries F B hB i j
    change (algebraMap F (Adeles F) (B.val i j)) v ∈ v.adicCompletionIntegers F
    rw [← ha, IsDedekindDomain.FiniteAdeleRing.algebraMap_apply]
    exact IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem _ F v a
  have act (B : AdelicGL F)
      (hB : ∀ i j v, B.val i j v ∈ v.adicCompletionIntegers F)
      (x : Matrix (Fin 2) (Fin 1) (Adeles F)) (hx : x ∈ integralVectors F) :
      B • x ∈ integralVectors F := by
    intro i j v
    change ((B.val * x) i j) v ∈ v.adicCompletionIntegers F
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (B.val i 0 v * x 0 j v + B.val i 1 v * x 1 j v) ∈ v.adicCompletionIntegers F
    exact (v.adicCompletionIntegers F).toSubring.add_mem
      ((v.adicCompletionIntegers F).toSubring.mul_mem (hB i 0 v) (hx 0 j v))
      ((v.adicCompletionIntegers F).toSubring.mul_mem (hB i 1 v) (hx 1 j v))
  have hi := entries A⁻¹ ((MulAction.stabilizer (RationalGL F) (idealVectors F 1)).inv_mem hA)
  rw [map_inv] at hi
  apply MulAction.mem_stabilizer_iff.mpr
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact act _ (entries A hA) x hx
  · intro x hx
    exact ⟨(diagonalGL F A)⁻¹ • x, act _ hi x hx, by simp⟩

theorem idealProjectiveAut_le_identity (F : Type*) [Field F] [NumberField F] :
    idealProjectiveAut F 1 ≤ levelStabilizer F (integralPG F) 1 := by
  rintro q hq
  obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hq
  have h1 : (MulAut.conj (1 : AdelicPG F)).toMonoidHom = MonoidHom.id _ := by
    ext x; simp
  simp only [levelStabilizer, h1, Subgroup.map_id, Subgroup.mem_comap]
  change Matrix.ProjGenLinGroup.mk (diagonalGL F A) ∈ integralPG F
  exact Subgroup.mem_map.mpr ⟨_, diagonalGL_integral_of_rational_stabilizer F A hA, rfl⟩

theorem rational_integral_detection (F : Type*) [Field F] [NumberField F]
    (x : F) :
    (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      (algebraMap F (Adeles F) x) v ∈ v.adicCompletionIntegers F) ↔
      ∃ a : NumberField.RingOfIntegers F, algebraMap _ F a = x := by
  constructor
  · intro h
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have hv := h v
    rw [IsDedekindDomain.FiniteAdeleRing.algebraMap_apply,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
    exact hv
  · rintro ⟨a, rfl⟩ v
    rw [IsDedekindDomain.FiniteAdeleRing.algebraMap_apply]
    exact IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem _ F v a

theorem rational_action_integral (F : Type*) [Field F] [NumberField F]
    (A : RationalGL F)
    (hA : ∀ i j, ∃ a : NumberField.RingOfIntegers F, algebraMap _ F a = A.val i j)
    (x : Matrix (Fin 2) (Fin 1) F) (hx : x ∈ idealVectors F 1) :
    A • x ∈ idealVectors F 1 := by
  rw [idealVectors_one_mem] at hx ⊢
  intro i j
  obtain ⟨a0, ha0⟩ := hA i 0
  obtain ⟨a1, ha1⟩ := hA i 1
  obtain ⟨x0, hx0⟩ := hx 0 j
  obtain ⟨x1, hx1⟩ := hx 1 j
  refine ⟨a0 * x0 + a1 * x1, ?_⟩
  simp only [map_add, map_mul, ha0, ha1, hx0, hx1,
    Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply, Fin.sum_univ_two]

theorem rational_stabilizer_of_integralGL (F : Type*) [Field F] [NumberField F]
    (A : RationalGL F)
    (hA : diagonalGL F A ∈ integralGL F) :
    A ∈ MulAction.stabilizer (RationalGL F) (idealVectors F 1) := by
  have entries (B : RationalGL F) (hB : diagonalGL F B ∈ integralGL F) :
      ∀ i j, ∃ a : NumberField.RingOfIntegers F, algebraMap _ F a = B.val i j := by
    intro i j
    apply (rational_integral_detection F (B.val i j)).mp
    intro v
    have he : Matrix.single j (0 : Fin 1) (1 : Adeles F) ∈ integralVectors F := by
      intro k l w
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs <;> first | exact (w.adicCompletionIntegers F).one_mem | exact (w.adicCompletionIntegers F).zero_mem
    have hh : diagonalGL F B • Matrix.single j (0 : Fin 1) (1 : Adeles F) ∈ integralVectors F := by
      rw [← MulAction.mem_stabilizer_iff.mp hB]
      exact Set.smul_mem_smul_set he
    have h := hh i 0 v
    fin_cases j <;> simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply,
      Matrix.single, Matrix.of_apply, diagonalGL, Matrix.GeneralLinearGroup.map] using h
  have hi : diagonalGL F A⁻¹ ∈ integralGL F := by
    rw [map_inv]
    exact (integralGL F).inv_mem hA
  apply MulAction.mem_stabilizer_iff.mpr
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact rational_action_integral F A (entries A hA) x hx
  · intro x hx
    exact ⟨A⁻¹ • x, rational_action_integral F A⁻¹ (entries A⁻¹ hi) x hx, by simp⟩

theorem standard_stabilizer_class_obstruction_of_finite_index
    (F : Type*) [Field F] [NumberField F]
    (h : (idealProjectiveAut F 1).IsFiniteRelIndex (levelStabilizer F (integralPG F) 1))
    (g : AdelicPG F) :
    ∃ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
      (a : RationalPG F), I ≠ 0 ∧
      (levelStabilizer F (integralPG F) g).Commensurable
        ((idealProjectiveAut F I).map (MulAut.conj a).toMonoidHom) := by
  apply standard_stabilizer_class_obstruction_of_identity F ?_ g
  refine ⟨?_, h⟩
  exact Subgroup.isFiniteRelIndex_of_le_left (idealProjectiveAut F 1)
    (idealProjectiveAut_le_identity F)

theorem projective_standard_mem_iff_scalar (F : Type*) [Field F] [NumberField F]
    (A : RationalGL F) :
    Matrix.ProjGenLinGroup.mk A ∈ levelStabilizer F (integralPG F) 1 ↔
      ∃ u : (Adeles F)ˣ,
        Matrix.GeneralLinearGroup.scalar (Fin 2) u * diagonalGL F A ∈ integralGL F := by
  have h1 : (MulAut.conj (1 : AdelicPG F)).toMonoidHom = MonoidHom.id _ := by
    ext x; simp
  simp only [levelStabilizer, h1, Subgroup.map_id, Subgroup.mem_comap,
    diagonalPG, Matrix.ProjGenLinGroup.map_mk, integralPG, Subgroup.mem_map]
  constructor
  · rintro ⟨B, hB, he⟩
    have hc : B⁻¹ * diagonalGL F A ∈ Subgroup.center (AdelicGL F) :=
      QuotientGroup.eq.mp he
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨u, hu⟩ := hc
    refine ⟨u⁻¹, ?_⟩
    have hEq : Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * diagonalGL F A = B := by
      apply (mul_right_cancel_iff).mp
      show Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * diagonalGL F A *
          Matrix.GeneralLinearGroup.scalar (Fin 2) u = B * Matrix.GeneralLinearGroup.scalar (Fin 2) u
      rw [mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute u (diagonalGL F A),
        ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, hu]
      group
    rwa [hEq]
  · rintro ⟨u, hu⟩
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u * diagonalGL F A, hu, ?_⟩
    apply QuotientGroup.eq.mpr
    have hEq : (Matrix.GeneralLinearGroup.scalar (Fin 2) u * diagonalGL F A)⁻¹ *
        diagonalGL F A = Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by
      have hc := Matrix.GeneralLinearGroup.scalar_commute u⁻¹ (diagonalGL F A)
      simp only [map_inv] at hc
      rw [mul_inv_rev, mul_assoc, hc, ← mul_assoc]
      simp
    change (Matrix.GeneralLinearGroup.scalar (Fin 2) u * diagonalGL F A)⁻¹ *
      diagonalGL F A ∈ Subgroup.center (AdelicGL F)
    rw [hEq, Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨u⁻¹, rfl⟩

theorem scalar_mem_integralGL_iff (F : Type*) [Field F] [NumberField F]
    (u : (Adeles F)ˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ integralGL F ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
        (u.val v ∈ v.adicCompletionIntegers F ∧ u.inv v ∈ v.adicCompletionIntegers F) := by
  have act (w : (Adeles F)ˣ)
      (hw : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
        w.val v ∈ v.adicCompletionIntegers F)
      (x : Matrix (Fin 2) (Fin 1) (Adeles F)) (hx : x ∈ integralVectors F) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) w • x ∈ integralVectors F := by
    intro i j v
    have he : (Matrix.GeneralLinearGroup.scalar (Fin 2) w • x) i j = w.val * x i j := by
      fin_cases i <;> simp [Matrix.GeneralLinearGroup.smul_def, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal, Matrix.mul_apply]
    rw [he]
    exact (v.adicCompletionIntegers F).toSubring.mul_mem (hw v) (hx i j v)
  have detect (w : (Adeles F)ˣ)
      (hw : Matrix.GeneralLinearGroup.scalar (Fin 2) w ∈ integralGL F) :
      ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
        w.val v ∈ v.adicCompletionIntegers F := by
    intro v
    have he : Matrix.single (0 : Fin 2) (0 : Fin 1) (1 : Adeles F) ∈ integralVectors F := by
      intro k l w
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs <;> first | exact (w.adicCompletionIntegers F).one_mem | exact (w.adicCompletionIntegers F).zero_mem
    have hh : Matrix.GeneralLinearGroup.scalar (Fin 2) w •
        Matrix.single (0 : Fin 2) (0 : Fin 1) (1 : Adeles F) ∈ integralVectors F := by
      rw [← MulAction.mem_stabilizer_iff.mp hw]
      exact Set.smul_mem_smul_set he
    have h := hh 0 0 v
    simpa [Matrix.GeneralLinearGroup.smul_def, Matrix.mul_apply,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.single, Matrix.of_apply] using h
  constructor
  · intro hu v
    refine ⟨detect u hu v, ?_⟩
    have hi : Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ ∈ integralGL F := by
      rw [map_inv]
      exact (integralGL F).inv_mem hu
    exact detect u⁻¹ hi v
  · intro h
    apply MulAction.mem_stabilizer_iff.mpr
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact act u (fun v => (h v).1) x hx
    · intro x hx
      refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ • x,
        act u⁻¹ (fun v => (h v).2) x hx, ?_⟩
      simp only [map_inv, smul_inv_smul]

namespace StabilizerClassRaw

variable (F : Type*) [Field F] [NumberField F]

noncomputable def scalarFinite : IdeleGroup F →* AdelicGL F :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2)).comp
    ((IdeleGroup.finiteEquivFiniteAdeleUnits (K := F)).toMonoidHom.comp (MonoidHom.snd _ _))

theorem scalarFinite_integral (a : IdeleGroup F)
    (ha : a ∈ IdeleGroup.integralAtFinitePlaces (K := F)) :
    scalarFinite F a ∈ integralGL F := by
  change Matrix.GeneralLinearGroup.scalar (Fin 2) _ ∈ integralGL F
  rw [scalar_mem_integralGL_iff]
  intro v
  have h := ha v
  change a.2 v ∈ (v.adicCompletionIntegers F).units at h
  exact h

noncomputable def pairedIntegralHom : RationalGL F × IdeleGroup F →* AdelicGL F where
  toFun p := scalarFinite F p.2 * diagonalGL F p.1
  map_one' := by simp
  map_mul' := by
    rintro ⟨A, a⟩ ⟨B, b⟩
    change scalarFinite F (a * b) * diagonalGL F (A * B) =
      (scalarFinite F a * diagonalGL F A) * (scalarFinite F b * diagonalGL F B)
    simp only [map_mul]
    have hc : scalarFinite F b * diagonalGL F A = diagonalGL F A * scalarFinite F b :=
      Matrix.GeneralLinearGroup.scalar_commute _ _
    calc
      _ = scalarFinite F a * (scalarFinite F b * diagonalGL F A) * diagonalGL F B := by group
      _ = scalarFinite F a * (diagonalGL F A * scalarFinite F b) * diagonalGL F B := by rw [hc]
      _ = _ := by group

noncomputable def pairedIntegral : Subgroup (RationalGL F × IdeleGroup F) :=
  (integralGL F).comap (pairedIntegralHom F)

noncomputable def pairedProjective : pairedIntegral F →* RationalPG F :=
  Matrix.ProjGenLinGroup.mk.comp ((MonoidHom.fst _ _).comp (pairedIntegral F).subtype)

noncomputable def pairedClass : pairedIntegral F →* ClassGroup (NumberField.RingOfIntegers F) :=
  (IdeleGroup.idealClass (K := F)).comp ((MonoidHom.snd _ _).comp (pairedIntegral F).subtype)

theorem scalarFinite_principal (x : Fˣ) :
    scalarFinite F (IdeleGroup.principalIdele F x) =
      diagonalGL F (Matrix.GeneralLinearGroup.scalar (Fin 2) x) := by
  change Matrix.GeneralLinearGroup.scalar (Fin 2) _ =
    Matrix.GeneralLinearGroup.map (algebraMap F (Adeles F)) (Matrix.GeneralLinearGroup.scalar (Fin 2) x)
  rw [Matrix.GeneralLinearGroup.map_scalar]
  congr 1

theorem pairedProjective_range : (pairedProjective F).range =
    levelStabilizer F (integralPG F) 1 := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    apply (projective_standard_mem_iff_scalar F p.val.1).mpr
    exact ⟨IdeleGroup.finiteEquivFiniteAdeleUnits p.val.2.2, p.property⟩
  · intro hq
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective q
    obtain ⟨u, hu⟩ := (projective_standard_mem_iff_scalar F A).mp hq
    exact ⟨⟨(A, (1, (IdeleGroup.finiteEquivFiniteAdeleUnits (K := F)).symm u)),
      by simpa [pairedIntegral, pairedIntegralHom, scalarFinite] using hu⟩, rfl⟩

theorem pairedClass_ker_image_le : (pairedClass F).ker.map (pairedProjective F) ≤
    idealProjectiveAut F 1 := by
  rintro q ⟨p, hp, rfl⟩
  have ha : p.val.2 ∈ IdeleGroup.ordinaryIdealClassSubgroup (K := F) := by
    rw [IdeleGroup.ordinaryIdealClassSubgroup_eq_ker]
    exact hp
  rw [IdeleGroup.ordinaryIdealClassSubgroup, Subgroup.mem_sup] at ha
  obtain ⟨u, hu, s, hs, he⟩ := ha
  obtain ⟨x, hx⟩ := hs
  have hint : diagonalGL F (Matrix.GeneralLinearGroup.scalar (Fin 2) x * p.val.1) ∈ integralGL F := by
    have hpp := p.property
    change scalarFinite F p.val.2 * diagonalGL F p.val.1 ∈ integralGL F at hpp
    rw [← he, ← hx, map_mul, scalarFinite_principal, mul_assoc] at hpp
    have h := (integralGL F).mul_mem ((integralGL F).inv_mem (scalarFinite_integral F u hu)) hpp
    simpa only [inv_mul_cancel_left, map_mul] using h
  apply Subgroup.mem_map.mpr
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) x * p.val.1,
    rational_stabilizer_of_integralGL F _ hint, ?_⟩
  apply QuotientGroup.eq.mpr
  have hc := Matrix.GeneralLinearGroup.scalar_commute x⁻¹ p.val.1
  simp only [map_inv] at hc
  change (Matrix.GeneralLinearGroup.scalar (Fin 2) x * p.val.1)⁻¹ * p.val.1 ∈
    Subgroup.center (RationalGL F)
  rw [mul_inv_rev, mul_assoc, hc, ← mul_assoc, inv_mul_cancel, one_mul,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨x⁻¹, map_inv _ _⟩

theorem standard_stabilizer_identity_finite_index :
    (idealProjectiveAut F 1).IsFiniteRelIndex (levelStabilizer F (integralPG F) 1) := by
  letI : Finite (ClassGroup (NumberField.RingOfIntegers F)) := inferInstance
  letI : (pairedClass F).ker.FiniteIndex := Subgroup.finiteIndex_ker _
  have hc : ((pairedClass F).ker).Commensurable ⊤ := Subgroup.Commensurable.top_right_iff.mpr inferInstance
  have hm := (hc.map (pairedProjective F)).1
  rw [Subgroup.map_top, pairedProjective_range] at hm
  letI := hm
  exact Subgroup.isFiniteRelIndex_of_le_left _ (pairedClass_ker_image_le F)

end StabilizerClassRaw

theorem standard_stabilizer_class_obstruction
    (F : Type*) [Field F] [NumberField F] (g : AdelicPG F) :
    ∃ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
      (a : RationalPG F), I ≠ 0 ∧
      (levelStabilizer F (integralPG F) g).Commensurable
        ((idealProjectiveAut F I).map (MulAut.conj a).toMonoidHom) := by
  exact standard_stabilizer_class_obstruction_of_finite_index F
    (StabilizerClassRaw.standard_stabilizer_identity_finite_index F) g

end DedekindZetaZeroFree.KPFiniteAdelicLatticeStabilizers

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.FinitePGL2AndCubicCoverComponents
section






open scoped Pointwise

namespace DedekindZetaZeroFree

namespace KPFiniteComponents

abbrev FiniteAdeles (F : Type*) [Field F] [NumberField F] :=
  IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F

abbrev FinitePGL2 (F : Type*) [Field F] [NumberField F] :=
  Matrix.ProjGenLinGroup (Fin 2) (FiniteAdeles F)

noncomputable instance (F : Type*) [Field F] [NumberField F] :
    TopologicalSpace (FinitePGL2 F) := by
  unfold FinitePGL2 Matrix.ProjGenLinGroup
  infer_instance

end KPFiniteComponents

end DedekindZetaZeroFree

section

open scoped Pointwise

namespace DedekindZetaZeroFree
namespace KPFiniteComponents

abbrev RationalPGL2 (F : Type*) [Field F] := Matrix.ProjGenLinGroup (Fin 2) F

noncomputable def diagonal (F : Type*) [Field F] [NumberField F] :
    RationalPGL2 F →* FinitePGL2 F :=
  Matrix.ProjGenLinGroup.map (algebraMap F (FiniteAdeles F))

def integralLattice (F : Type*) [Field F] [NumberField F] :
    Set (Matrix (Fin 2) (Fin 1) (FiniteAdeles F)) :=
  {x | ∀ i j v, x i j v ∈ v.adicCompletionIntegers F}

noncomputable def integralCompact (F : Type*) [Field F] [NumberField F] :
    Subgroup (FinitePGL2 F) :=
  (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) (FiniteAdeles F))
    (integralLattice F)).map Matrix.ProjGenLinGroup.mk

def idealLattice (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    Set (Matrix (Fin 2) (Fin 1) F) :=
  {x | (∃ a : NumberField.RingOfIntegers F, algebraMap _ F a = x 0 0) ∧ x 1 0 ∈ I}

noncomputable def projectiveIdealAut (F : Type*) [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) :
    Subgroup (RationalPGL2 F) :=
  (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) F)
    (idealLattice F I)).map Matrix.ProjGenLinGroup.mk

noncomputable def arithmeticStabilizer (F : Type*) [Field F] [NumberField F]
    (U : Subgroup (FinitePGL2 F)) (g : FinitePGL2 F) :
    Subgroup (RationalPGL2 F) :=
  (U.map (MulAut.conj g).toMonoidHom).comap (diagonal F)

end KPFiniteComponents

theorem kp_cusp_finite_adelic_components
    (F : Type*) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUcompact : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUopen : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F))) :
    Finite (DoubleCoset.Quotient
      ((KPFiniteComponents.diagonal F).range : Set (KPFiniteComponents.FinitePGL2 F))
      (U : Set (KPFiniteComponents.FinitePGL2 F))) := by
  letI : IsTopologicalGroup (KPFiniteComponents.FinitePGL2 F) :=
    KPFiniteAdelicLatticeStabilizers.projective_topological_group F
  obtain ⟨hKcompact, hKopen⟩ :=
    (KPFiniteAdelicLatticeStabilizers.bounded_crt_lattice_and_projective_compact F).1
  exact KPFiniteAdelicLatticeStabilizers.finite_doubleCoset_at_open_level
    (KPFiniteComponents.diagonal F).range (KPFiniteComponents.integralCompact F) U
    hKcompact hKopen hUopen (KPFiniteAdelicLatticeStabilizers.projective_class_finiteness F)

theorem kp_cusp_finite_adelic_arithmetic_stabilizers
    (F : Type*) [Field F] [NumberField F]
    (U : Subgroup (KPFiniteComponents.FinitePGL2 F))
    (hUcompact : IsCompact (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (hUopen : IsOpen (U : Set (KPFiniteComponents.FinitePGL2 F)))
    (g : KPFiniteComponents.FinitePGL2 F) :
    ∃ (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)
      (a : KPFiniteComponents.RationalPGL2 F), I ≠ 0 ∧
      (KPFiniteComponents.arithmeticStabilizer F U g).Commensurable
        ((KPFiniteComponents.projectiveIdealAut F I).map (MulAut.conj a).toMonoidHom) ∧
      (KPFiniteComponents.arithmeticStabilizer F
        (U ⊓ KPFiniteComponents.integralCompact F) g).Commensurable
        ((KPFiniteComponents.projectiveIdealAut F I).map (MulAut.conj a).toMonoidHom) := by
  obtain ⟨I, a, hI, hstandard⟩ :=
    KPFiniteAdelicLatticeStabilizers.standard_stabilizer_class_obstruction F g
  obtain ⟨hlevel, hintersection⟩ :=
    KPFiniteAdelicLatticeStabilizers.level_stabilizers_commensurable_standard F U hUcompact hUopen g
  exact ⟨I, a, hI, hlevel.trans hstandard, hintersection.trans hstandard⟩

namespace KPFiniteComponentCover
variable {C G R : Type*} [Group C] [Group G] [Group R]
variable (π : C →* G) (s : R →* C) (d : R →* G) (hs : π.comp s = d)
variable (U : Subgroup C)
private def q : DoubleCoset.Quotient (s.range : Set C) (U : Set C) →
    DoubleCoset.Quotient (d.range : Set G) (U.map π : Set G) :=
  Quotient.lift (fun x : C => DoubleCoset.mk d.range (U.map π) (π x)) (by
    intro a b h
    change DoubleCoset.setoid (s.range : Set C) (U : Set C) a b at h
    obtain ⟨t, ⟨r, rfl⟩, u, hu, rfl⟩ := DoubleCoset.rel_iff.mp h
    apply (DoubleCoset.eq).2
    refine ⟨d r, ⟨r, rfl⟩, π u, ⟨u, hu, rfl⟩, ?_⟩
    simp [← hs, map_mul])

private theorem q_surjective (hπ : Function.Surjective π) : Function.Surjective (q π s d hs U) := by
  intro b
  induction b using Quotient.inductionOn with
  | h g =>
    obtain ⟨c, rfl⟩ := hπ g
    exact ⟨DoubleCoset.mk s.range U c, rfl⟩

private theorem fiber_surjective (hcentral : π.ker ≤ Subgroup.center C) (c : C) :
    Function.Surjective (fun z : π.ker =>
      (⟨DoubleCoset.mk s.range U (z.val * c), show q π s d hs U
        (DoubleCoset.mk s.range U (z.val * c)) = q π s d hs U
          (DoubleCoset.mk s.range U c) from by
        change DoubleCoset.mk d.range (U.map π) (π (z.val * c)) =
          DoubleCoset.mk d.range (U.map π) (π c)
        simp only [map_mul, (MonoidHom.mem_ker.mp z.property), one_mul]⟩ :
      {a // q π s d hs U a = q π s d hs U (DoubleCoset.mk s.range U c)})) := by
  rintro ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  change DoubleCoset.mk d.range (U.map π) (π x) =
    DoubleCoset.mk d.range (U.map π) (π c) at ha
  obtain ⟨t, ⟨r, rfl⟩, v, ⟨u, hu, rfl⟩, hx⟩ := DoubleCoset.eq.mp ha.symm
  have hsr : π (s r) = d r := DFunLike.congr_fun hs r
  let z : π.ker := ⟨x * (s r * c * u)⁻¹, by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, hsr, hx, mul_inv_cancel]⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  change DoubleCoset.mk s.range U (z.val * c) = DoubleCoset.mk s.range U x
  apply DoubleCoset.eq.mpr
  refine ⟨s r, ⟨r, rfl⟩, u, hu, ?_⟩
  have hz : s r * z.val = z.val * s r := Subgroup.mem_center_iff.mp (hcentral z.property) (s r)
  rw [← mul_assoc (s r) z.val c, hz]
  dsimp [z]
  group

private theorem fiber_finite (hπ : Function.Surjective π)
    (hcentral : π.ker ≤ Subgroup.center C) [Finite π.ker]
    (b : DoubleCoset.Quotient (d.range : Set G) (U.map π : Set G)) :
    Finite {a // q π s d hs U a = b} := by
  obtain ⟨a, rfl⟩ := q_surjective π s d hs U hπ b
  obtain ⟨c, rfl⟩ := Quotient.exists_rep a
  exact Finite.of_surjective _ (fiber_surjective π s d hs U hcentral c)

private theorem fiber_card (hπ : Function.Surjective π)
    (hcentral : π.ker ≤ Subgroup.center C) [Finite π.ker]
    (b : DoubleCoset.Quotient (d.range : Set G) (U.map π : Set G)) :
    Nat.card {a // q π s d hs U a = b} ≤ Nat.card π.ker := by
  obtain ⟨a, rfl⟩ := q_surjective π s d hs U hπ b
  obtain ⟨c, rfl⟩ := Quotient.exists_rep a
  exact Nat.card_le_card_of_surjective _ (fiber_surjective π s d hs U hcentral c)

include hs in
private theorem total_finite (hπ : Function.Surjective π)
    (hcentral : π.ker ≤ Subgroup.center C) [Finite π.ker]
    [Finite (DoubleCoset.Quotient (d.range : Set G) (U.map π : Set G))] :
    Finite (DoubleCoset.Quotient (s.range : Set C) (U : Set C)) := by
  letI (b : DoubleCoset.Quotient (d.range : Set G) (U.map π : Set G)) :=
    fiber_finite π s d hs U hπ hcentral b
  exact Finite.of_injective
    (fun a => (⟨q π s d hs U a, ⟨a, rfl⟩⟩ :
      Sigma fun b => {a // q π s d hs U a = b})) (by
        intro a b h
        exact congrArg (fun x => x.2.val) h)
include hs in

theorem finite_doubleCoset_of_finite_central_kernel
    (hπ : Function.Surjective π) (hcentral : π.ker ≤ Subgroup.center C)
    [Finite π.ker]
    (hbase : Finite (DoubleCoset.Quotient (d.range : Set G) (U.map π : Set G))) :
    Finite (DoubleCoset.Quotient (s.range : Set C) (U : Set C)) ∧
    ∃ q : DoubleCoset.Quotient (s.range : Set C) (U : Set C) →
        DoubleCoset.Quotient (d.range : Set G) (U.map π : Set G),
      (∀ c, q (DoubleCoset.mk s.range U c) =
        DoubleCoset.mk d.range (U.map π) (π c)) ∧
      Function.Surjective q ∧
      (∀ b, Nat.card {a // q a = b} ≤ Nat.card π.ker) := by
  letI := hbase
  refine ⟨total_finite π s d hs U hπ hcentral, q π s d hs U,
    fun _ => rfl, q_surjective π s d hs U hπ, ?_⟩
  exact fiber_card π s d hs U hπ hcentral
end KPFiniteComponentCover

theorem kp_cusp_cubic_cover_finite_components
    (F : Type*) [Field F] [NumberField F]
    (C : Type*) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    (π : C →* KPFiniteComponents.FinitePGL2 F)
    (hπcontinuous : Continuous π) (hπopen : IsOpenMap π)
    (hπsurjective : Function.Surjective π)
    (hcentral : π.ker ≤ Subgroup.center C)
    (hkernelFinite : Finite π.ker) (hkernelCard : Nat.card π.ker ≤ 3)
    (s : KPFiniteComponents.RationalPGL2 F →* C)
    (hs : π.comp s = KPFiniteComponents.diagonal F)
    (U : Subgroup C) (hUcompact : IsCompact (U : Set C))
    (hUopen : IsOpen (U : Set C)) :
    Finite (DoubleCoset.Quotient
      ((KPFiniteComponents.diagonal F).range : Set (KPFiniteComponents.FinitePGL2 F))
      (U.map π : Set (KPFiniteComponents.FinitePGL2 F))) ∧
    Finite (DoubleCoset.Quotient (s.range : Set C) (U : Set C)) ∧
    ∃ q : DoubleCoset.Quotient (s.range : Set C) (U : Set C) →
        DoubleCoset.Quotient
      ((KPFiniteComponents.diagonal F).range : Set (KPFiniteComponents.FinitePGL2 F))
      (U.map π : Set (KPFiniteComponents.FinitePGL2 F)),
      (∀ c : C, q (DoubleCoset.mk s.range U c) =
        DoubleCoset.mk (KPFiniteComponents.diagonal F).range (U.map π) (π c)) ∧
      Function.Surjective q ∧
      (∀ b, Nat.card {a // q a = b} ≤ 3) := by
  classical
  letI : Finite π.ker := hkernelFinite
  have hbase := kp_cusp_finite_adelic_components F (U.map π)
    (by simpa only [Subgroup.coe_map] using hUcompact.image hπcontinuous)
    (by simpa only [Subgroup.coe_map] using hπopen _ hUopen)
  letI := hbase
  refine ⟨hbase, KPFiniteComponentCover.total_finite π s
    (KPFiniteComponents.diagonal F) hs U hπsurjective hcentral, ?_⟩
  refine ⟨KPFiniteComponentCover.q π s (KPFiniteComponents.diagonal F) hs U,
    fun _ => rfl, KPFiniteComponentCover.q_surjective π s
      (KPFiniteComponents.diagonal F) hs U hπsurjective, ?_⟩
  intro b
  exact (KPFiniteComponentCover.fiber_card π s (KPFiniteComponents.diagonal F)
    hs U hπsurjective hcentral b).trans hkernelCard

end DedekindZetaZeroFree

end

end
