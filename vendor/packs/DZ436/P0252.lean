-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0250
public import DZ436.P0251
public import DZ436.P0245
public import DZ436.P0244
public import DZ436.P0246
public import Mathlib
public import DZ436.P0204

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Borel.RootLiftRigidity
section






noncomputable section

namespace DedekindZetaZeroFree.FiniteCentralBorel

theorem finite_character_trivial
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {C : Type*} [CommGroup C] [Finite C]
    (χ : Multiplicative V →* C) (x : V) :
    χ (Multiplicative.ofAdd x) = 1 := by
  letI := Fintype.ofFinite C
  let m : ℕ := Fintype.card C
  have hm : (m : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card C ≠ 0)
  have hx : m • ((m : ℚ)⁻¹ • x) = x := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hm, one_smul]
  rw [← hx, ofAdd_nsmul, map_pow]
  exact pow_card_eq_one

private lemma correction_trivial {V : Type*} [AddCommGroup V] [Module ℚ V]
    {G H : Type*} [Group G] [Group H] (π : G →* H) [Finite π.ker]
    (hc : π.ker ≤ Subgroup.center G)
    (f g : Multiplicative V →* G) (hfg : ∀ x, π (f x) = π (g x)) (x : Multiplicative V) :
    f x = g x := by
  letI : CommGroup π.ker :=
    { (inferInstance : Group π.ker) with
      mul_comm := by
        intro a b
        apply Subtype.ext
        exact (Subgroup.mem_center_iff.mp (hc a.property) b.val).symm }
  have hker (y : Multiplicative V) : f y * (g y)⁻¹ ∈ π.ker := by
    change π (f y * (g y)⁻¹) = 1
    simp [hfg y]
  let d : Multiplicative V →* π.ker :=
    { toFun := fun y => ⟨f y * (g y)⁻¹, hker y⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        change f (a * b) * (g (a * b))⁻¹ = (f a * (g a)⁻¹) * (f b * (g b)⁻¹)
        have hcomm := Subgroup.mem_center_iff.mp (hc (hker b)) (g a)⁻¹
        simp only [map_mul, mul_inv_rev]
        calc
          f a * f b * ((g b)⁻¹ * (g a)⁻¹) = f a * (f b * (g b)⁻¹) * (g a)⁻¹ := by group
          _ = f a * (g a)⁻¹ * (f b * (g b)⁻¹) := by rw [mul_assoc, ← hcomm, ← mul_assoc] }
  have hd := finite_character_trivial d (Multiplicative.toAdd x)
  have hdone : f x * (g x)⁻¹ = 1 := congrArg Subtype.val hd
  exact mul_inv_eq_one.mp hdone

open KPRankOneInductionRaw
open IsDedekindDomain NumberField
open scoped Matrix

variable (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))

private lemma ordinary_borel_conjugates (b : upperBorel F v) (x : LocalField F v) :
    b.val * ordinaryUpperRootHom F v (Multiplicative.ofAdd x) * b.val⁻¹ =
      ordinaryUpperRootHom F v (Multiplicative.ofAdd ((borelRatio F v b : LocalField F v) * x)) := by
  obtain ⟨A, hA, hu⟩ := b.property
  have hne : A 1 1 ≠ 0 := by
    have hd := Matrix.GeneralLinearGroup.det_ne_zero A
    rw [Matrix.det_fin_two] at hd
    simpa [hu] using (mul_ne_zero_iff.mp (by simpa [hu] using hd : A 0 0 * A 1 1 ≠ 0)).2
  have heq : A * upperRootMatrix F v x =
      upperRootMatrix F v ((borelRatio F v b : LocalField F v) * x) * A := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change ((A : Matrix (Fin 2) (Fin 2) (LocalField F v)) * !![1, x; 0, 1]) i j =
      (!![1, (borelRatio F v b : LocalField F v) * x; 0, 1] *
        (A : Matrix (Fin 2) (Fin 2) (LocalField F v))) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
    rw [borelRatio_eq F v b A hA hu]
    field_simp
    <;> ring
  change b.val * upperRootElement F v x * b.val⁻¹ = upperRootElement F v _
  rw [← hA]
  change Matrix.ProjGenLinGroup.mk A * Matrix.ProjGenLinGroup.mk (upperRootMatrix F v x) *
    (Matrix.ProjGenLinGroup.mk A)⁻¹ = Matrix.ProjGenLinGroup.mk (upperRootMatrix F v _)
  have hp := congrArg (Matrix.ProjGenLinGroup.mk) heq
  simp only [map_mul, upperRootElement] at hp
  rw [hp, mul_assoc, mul_inv_cancel, mul_one]
  rfl

theorem torusLift_conjugates_root
    {G : Type*} [Group G] (π : G →* PGL2 F v) [Finite π.ker]
    (hcentral : π.ker ≤ Subgroup.center G)
    (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x)
    (t : G) (ht : π t ∈ diagonalTorus F v)
    (htB : π t ∈ upperBorel F v) (x : LocalField F v) :
    t * n (Multiplicative.ofAdd x) * t⁻¹ =
      n (Multiplicative.ofAdd
        ((borelRatio F v ⟨π t, htB⟩ : LocalField F v) * x)) := by
  let r : LocalField F v := (borelRatio F v ⟨π t, htB⟩ : LocalField F v)
  let f : Multiplicative (LocalField F v) →* G := (MulAut.conj t).toMonoidHom.comp n
  let g : Multiplicative (LocalField F v) →* G :=
    n.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft r))
  have hfg (y : Multiplicative (LocalField F v)) : π (f y) = π (g y) := by
    change π (t * n y * t⁻¹) = π (n (Multiplicative.ofAdd (r * Multiplicative.toAdd y)))
    simp only [map_mul, map_inv, hn]
    exact ordinary_borel_conjugates F v ⟨π t, htB⟩ (Multiplicative.toAdd y)
  exact correction_trivial π hcentral f g hfg (Multiplicative.ofAdd x)

end DedekindZetaZeroFree.FiniteCentralBorel

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Borel.LiftedFactorization
section






noncomputable section

namespace DedekindZetaZeroFree.FiniteCentralBorel

open KPRankOneInductionRaw
open IsDedekindDomain NumberField

variable (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))

open scoped Matrix

private lemma diag_ne_zero {A : GL2 F v} (hu : A 1 0 = 0) : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero A
  rw [Matrix.det_fin_two] at hdet
  rw [show (A : Matrix (Fin 2) (Fin 2) (LocalField F v)) 1 0 = 0 from hu,
    mul_zero, sub_zero] at hdet
  exact mul_ne_zero_iff.mp hdet
private lemma diagonal_mem (y : (LocalField F v)ˣ) : diagonalElement F v y ∈ diagonalTorus F v := by
  refine ⟨diagonalMatrix F v y, rfl, ?_, ?_⟩ <;>
    simp [diagonalMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]
private lemma ordinary_factor (b : upperBorel F v) :
    ∃ a : LocalField F v, (b : PGL2 F v) = upperRootElement F v a *
      diagonalElement F v (borelRatio F v b) := by
  obtain ⟨A, hA, hu⟩ := b.property
  have h11 := (diag_ne_zero F v hu).2
  let u : (LocalField F v)ˣ := Units.mk0 (A 1 1) h11
  refine ⟨A 0 1 / A 1 1, ?_⟩
  have heq : (upperRootMatrix F v (A 0 1 / A 1 1) *
      diagonalMatrix F v (borelRatio F v b)) * Matrix.GeneralLinearGroup.scalar (Fin 2) u = A := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul]
    simp only [Matrix.GeneralLinearGroup.coe_scalar]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [upperRootMatrix, diagonalMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply,
        u, borelRatio_eq F v b A hA hu, hu, h11]
  rw [← hA]
  unfold upperRootElement diagonalElement
  rw [← map_mul]
  exact (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr ⟨u, heq⟩ |>.symm
private lemma root_in_torus_zero (x : LocalField F v)
    (h : upperRootElement F v x ∈ diagonalTorus F v) : x = 0 := by
  obtain ⟨A, hA, hu, hv⟩ := h
  obtain ⟨u, heq⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hA
  have he := congrArg (fun B : GL2 F v => B 0 1) heq
  simp [upperRootMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.diagonal_apply, hv] at he
  exact he.symm

theorem exists_unique_lifted_factorization
    {G : Type*} [Group G] (π : G →* PGL2 F v)
    (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x)
    (b : G) (hb : π b ∈ upperBorel F v) :
    ∃ (a : LocalField F v) (t : G),
      π t ∈ diagonalTorus F v ∧
      b = n (Multiplicative.ofAdd a) * t ∧
      t = n (Multiplicative.ofAdd (-a)) * b ∧
      π t = diagonalElement F v (borelRatio F v ⟨π b, hb⟩) ∧
      (∀ (a' : LocalField F v) (t' : G),
        π t' ∈ diagonalTorus F v →
        b = n (Multiplicative.ofAdd a') * t' → a' = a ∧ t' = t) := by
  obtain ⟨a, ha⟩ := ordinary_factor F v ⟨π b, hb⟩
  change π b = upperRootElement F v a * diagonalElement F v (borelRatio F v ⟨π b, hb⟩) at ha
  let t := n (Multiplicative.ofAdd (-a)) * b
  have hfac : b = n (Multiplicative.ofAdd a) * t := by
    simp [t, ← mul_assoc, ← map_mul]
  have hproj : π t = diagonalElement F v (borelRatio F v ⟨π b, hb⟩) := by
    change π (n (Multiplicative.ofAdd (-a)) * b) = _
    rw [map_mul, hn]
    conv_lhs => rw [ha]
    change ordinaryUpperRootHom F v (Multiplicative.ofAdd (-a)) *
      (ordinaryUpperRootHom F v (Multiplicative.ofAdd a) * _) = _
    simp [← mul_assoc, ← map_mul]
  have ht : π t ∈ diagonalTorus F v := by
    rw [hproj]
    exact diagonal_mem F v _
  refine ⟨a, t, ht, hfac, rfl, hproj, ?_⟩
  intro a' t' ht' hfac'
  have heq : n (Multiplicative.ofAdd (-a')) * n (Multiplicative.ofAdd a) = t' * t⁻¹ := by
    calc
      _ = n (Multiplicative.ofAdd (-a')) * (n (Multiplicative.ofAdd a) * t) * t⁻¹ := by
        simp [mul_assoc]
      _ = n (Multiplicative.ofAdd (-a')) * (n (Multiplicative.ofAdd a') * t') * t⁻¹ := by
        rw [← hfac, hfac']
      _ = _ := by simp [← mul_assoc, ← map_mul]
  have hroot : upperRootElement F v (-a' + a) ∈ diagonalTorus F v := by
    have hm := (diagonalTorus F v).mul_mem ht' ((diagonalTorus F v).inv_mem ht)
    rw [← map_inv, ← map_mul, ← heq, ← map_mul, hn] at hm
    exact hm
  have heqa : a' = a := by
    have hz := root_in_torus_zero F v (-a' + a) hroot
    exact neg_add_eq_zero.mp hz
  refine ⟨heqa, ?_⟩
  subst a'
  exact mul_left_cancel (hfac'.symm.trans hfac)

end DedekindZetaZeroFree.FiniteCentralBorel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CoveredBorelRetractionAndInduction
section






section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneInductionRaw

open scoped Topology NNReal Matrix OnePoint Classical
open IsDedekindDomain NumberField MeasureTheory
variable (F : Type*) [Field F] [NumberField F]
  (v : HeightOneSpectrum (RingOfIntegers F))

section CoverProjection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* PGL2 F v)

def coveredBorel : Subgroup G := (upperBorel F v).comap π

def coveredTorus : Subgroup G := (diagonalTorus F v).comap π

def borelProjection : coveredBorel F v π →* upperBorel F v :=
  (π.comp (coveredBorel F v π).subtype).codRestrict (upperBorel F v) (fun b => b.property)

def deltaB : coveredBorel F v π →* (ℝ≥0)ˣ :=
  (ordinaryDelta F v).comp (borelProjection F v π)

def dB : coveredBorel F v π →* (ℝ≥0)ˣ := halfModulus (deltaB F v π)

theorem deltaB_eq (b : coveredBorel F v π) (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A = π b.val) (hupper : A 1 0 = 0) :
    ((deltaB F v π b : ℝ≥0) : ℝ) = ‖A 0 0 / A 1 1‖ := by
  exact ordinaryDelta_eq F v (borelProjection F v π b) A hA hupper

theorem deltaB_locallyConstant (hπ : Continuous π) :
    IsLocallyConstant (deltaB F v π) := by
  exact (ordinaryDelta_locallyConstant F v).comp_continuous
    ((hπ.comp continuous_subtype_val).subtype_mk (fun b => b.property))

theorem dB_locallyConstant (hπ : Continuous π) :
    IsLocallyConstant (dB F v π) := by
  exact halfModulus_locallyConstant _ (deltaB_locallyConstant F v π hπ)

theorem deltaB_upperRoot (x : LocalField F v) (b : coveredBorel F v π)
    (hb : π b.val = upperRootElement F v x) : deltaB F v π b = 1 := by
  change ordinaryDelta F v (borelProjection F v π b) = _
  have he : borelProjection F v π b =
      ⟨upperRootElement F v x, upperRootElement_mem F v x⟩ := Subtype.ext hb
  rw [he]
  exact ordinaryDelta_upperRoot F v x

theorem coveredBorel_closed (hπ : Continuous π) :
    IsClosed (coveredBorel F v π : Set G) := by
  exact (upperBorel_closed F v).preimage hπ

 def coveredFlagMap : SectionCosetSpace (coveredBorel F v π) → SectionCosetSpace (upperBorel F v) :=
  Quotient.map π (by
    intro a b hab
    apply (QuotientGroup.rightRel_apply).mpr
    have h := (QuotientGroup.rightRel_apply).mp hab
    change π (b * a⁻¹) ∈ upperBorel F v at h
    simpa only [map_mul, map_inv] using h)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
 theorem coveredFlagMap_bijective (hsurj : Function.Surjective π) : Function.Bijective (coveredFlagMap F v π) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    intro hab
    apply Quotient.sound
    apply (QuotientGroup.rightRel_apply).mpr
    have h := (QuotientGroup.rightRel_apply).mp (Quotient.eq.mp hab)
    change π (b * a⁻¹) ∈ upperBorel F v
    simpa only [map_mul, map_inv] using h
  · intro a
    induction a using Quotient.inductionOn with | h a =>
    obtain ⟨b, rfl⟩ := hsurj a
    exact ⟨Quotient.mk _ b, rfl⟩

omit [IsTopologicalGroup G] in
 theorem coveredFlagMap_quotient (hπ : Continuous π) (hopen : IsOpenMap π)
    (hsurj : Function.Surjective π) : Topology.IsQuotientMap (coveredFlagMap F v π) := by
  have hq : Topology.IsQuotientMap
      (Quotient.mk (QuotientGroup.rightRel (upperBorel F v))) := by
    exact MulAction.isOpenQuotientMap_quotientMk.isQuotientMap
  have hc : Topology.IsQuotientMap (coveredFlagMap F v π ∘
      Quotient.mk (QuotientGroup.rightRel (coveredBorel F v π))) :=
    hq.comp (hopen.isQuotientMap hπ hsurj)
  exact hc.of_comp_of_isCoinducing isQuotientMap_quot_mk.isCoinducing

def coveredFlagHomeomorph (hπ : Continuous π) (hopen : IsOpenMap π)
    (hsurj : Function.Surjective π) :
    SectionCosetSpace (coveredBorel F v π) ≃ₜ OnePoint (LocalField F v) := by
  let e := Equiv.ofBijective (coveredFlagMap F v π) (coveredFlagMap_bijective F v π hsurj)
  have hq := coveredFlagMap_quotient F v π hπ hopen hsurj
  have hi : Continuous e.symm := by
    apply hq.continuous_iff.mpr
    change Continuous (e.symm ∘ e)
    simpa using (continuous_id : Continuous (id : SectionCosetSpace (coveredBorel F v π) → _))
  let he : SectionCosetSpace (coveredBorel F v π) ≃ₜ SectionCosetSpace (upperBorel F v) :=
    { toEquiv := e
      continuous_toFun := hq.continuous
      continuous_invFun := hi }
  exact he.trans (ordinaryFlagHomeomorph F v)

theorem coveredFlag_compact (hπ : Continuous π) (hopen : IsOpenMap π)
    (hsurj : Function.Surjective π) :
    IsCompact (Set.univ : Set (SectionCosetSpace (coveredBorel F v π))) := by
  simpa using (coveredFlagHomeomorph F v π hπ hopen hsurj).isCompact_preimage.mpr
    (isCompact_univ : IsCompact (Set.univ : Set (OnePoint (LocalField F v))))

def coveredUpperRoot (n : Multiplicative (LocalField F v) →* G) : Subgroup G := n.range

theorem coveredTorus_le_Borel : coveredTorus F v π ≤ coveredBorel F v π := by
  intro g hg
  obtain ⟨A, hA, h10, h01⟩ := hg
  exact ⟨A, hA, h10⟩

theorem rootLift_mem_Borel (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x)
    (x : Multiplicative (LocalField F v)) : n x ∈ coveredBorel F v π := by
  change π (n x) ∈ upperBorel F v
  rw [hn]
  exact upperRootElement_mem F v (Multiplicative.toAdd x)

 theorem uniqueTorusFactor
    (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x)
    (b : coveredBorel F v π) :
    ∃! t : coveredTorus F v π,
      ∃ a : LocalField F v, b.val = n (Multiplicative.ofAdd a) * t.val := by
  obtain ⟨a, t, ht, hfac, _, _, hu⟩ :=
    FiniteCentralBorel.exists_unique_lifted_factorization F v π n hn b.val b.property
  refine ⟨⟨t, ht⟩, ⟨a, hfac⟩, ?_⟩
  rintro t' ⟨a', hfac'⟩
  exact Subtype.ext (hu a' t'.val t'.property hfac').2

 def torusFactor
    (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x)
    (b : coveredBorel F v π) : coveredTorus F v π :=
  Classical.choose (uniqueTorusFactor F v π n hn b)

private theorem torusFactor_spec
    (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x)
    (b : coveredBorel F v π) :
    (∃ a : LocalField F v, b.val = n (Multiplicative.ofAdd a) *
      (torusFactor F v π n hn b).val) ∧
    (∀ t : coveredTorus F v π, (∃ a : LocalField F v,
      b.val = n (Multiplicative.ofAdd a) * t.val) →
      t = torusFactor F v π n hn b) :=
  Classical.choose_spec (uniqueTorusFactor F v π n hn b)

theorem exists_canonicalBorelRetraction [Finite π.ker]
    (hcentral : π.ker ≤ Subgroup.center G)
    (hπ : Function.Surjective π) (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x) :
    ∃ q : coveredBorel F v π →* coveredTorus F v π,
      (∀ h : coveredTorus F v π,
        q ⟨h.val, coveredTorus_le_Borel F v π h.property⟩ = h) ∧
      (∀ x : Multiplicative (LocalField F v),
        q ⟨n x, rootLift_mem_Borel F v π n hn x⟩ = 1) ∧
      (∀ b : coveredBorel F v π,
        b.val * (q b : G)⁻¹ ∈ coveredUpperRoot F v n) := by
  let t := torusFactor F v π n hn
  have hfac (b : coveredBorel F v π) :
      ∃ a : LocalField F v, b.val = n (Multiplicative.ofAdd a) * (t b).val :=
    (torusFactor_spec F v π n hn b).1
  have huniq (b : coveredBorel F v π) (s : coveredTorus F v π)
      (hs : ∃ a : LocalField F v, b.val = n (Multiplicative.ofAdd a) * s.val) :
      s = t b := (torusFactor_spec F v π n hn b).2 s hs
  let q : coveredBorel F v π →* coveredTorus F v π :=
    { toFun := t
      map_one' := by
        apply Eq.symm
        apply huniq
        exact ⟨0, by simp⟩
      map_mul' := by
        intro b c
        apply Eq.symm
        apply huniq
        obtain ⟨a, ha⟩ := hfac b
        obtain ⟨d, hd⟩ := hfac c
        let r : LocalField F v :=
          borelRatio F v ⟨π (t b).val, coveredTorus_le_Borel F v π (t b).property⟩
        have hc := FiniteCentralBorel.torusLift_conjugates_root F v π hcentral n hn
          (t b).val (t b).property
          (coveredTorus_le_Borel F v π (t b).property) d
        have hmove : (t b).val * n (Multiplicative.ofAdd d) =
            n (Multiplicative.ofAdd (r * d)) * (t b).val := by
          exact (mul_inv_eq_iff_eq_mul).mp hc
        refine ⟨a + r * d, ?_⟩
        change b.val * c.val = n (Multiplicative.ofAdd (a + r * d)) *
          ((t b).val * (t c).val)
        rw [ha, hd]
        calc
          _ = n (Multiplicative.ofAdd a) * ((t b).val * n (Multiplicative.ofAdd d)) *
              (t c).val := by group
          _ = n (Multiplicative.ofAdd a) *
              (n (Multiplicative.ofAdd (r * d)) * (t b).val) * (t c).val := by
            rw [hmove]
          _ = _ := by simp [← map_mul, ← mul_assoc] }
  refine ⟨q, ?_, ?_, ?_⟩
  · intro h
    change t _ = h
    apply Eq.symm
    apply huniq
    exact ⟨0, by simp⟩
  · intro x
    change t _ = 1
    apply Eq.symm
    apply huniq
    exact ⟨Multiplicative.toAdd x, by simp⟩
  · intro b
    obtain ⟨a, ha⟩ := hfac b
    refine ⟨Multiplicative.ofAdd a, ?_⟩
    change n (Multiplicative.ofAdd a) = b.val * (t b).val⁻¹
    rw [ha]
    simp [mul_assoc]

end CoverProjection

end DedekindZetaZeroFree.KPRankOneInductionRaw

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RankOne.NormalizedInduction
section






noncomputable section

set_option maxHeartbeats 1200000

namespace DedekindZetaZeroFree.KPRankOneInduction

open scoped Topology NNReal Matrix OnePoint Classical
open IsDedekindDomain NumberField MeasureTheory

variable (F : Type*) [Field F] [NumberField F]
  (v : HeightOneSpectrum (RingOfIntegers F))

abbrev LocalField := v.adicCompletion F
abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) (LocalField F v)
abbrev PGL2 := Matrix.ProjGenLinGroup (Fin 2) (LocalField F v)

instance pglTopology : TopologicalSpace (PGL2 F v) := by
  unfold PGL2 Matrix.ProjGenLinGroup
  infer_instance

instance pglTopologicalGroup : IsTopologicalGroup (PGL2 F v) := by
  letI : IsTopologicalGroup (GL2 F v) := by
    change IsTopologicalGroup (Matrix (Fin 2) (Fin 2) (LocalField F v))ˣ
    infer_instance
  unfold PGL2 Matrix.ProjGenLinGroup
  exact QuotientGroup.instIsTopologicalGroup (Subgroup.center (GL2 F v))

def upperBorel : Subgroup (PGL2 F v) where
  carrier := {g | ∃ A : GL2 F v, Matrix.ProjGenLinGroup.mk A = g ∧ A 1 0 = 0}
  one_mem' := by exact (KPRankOneInductionRaw.upperBorel F v).one_mem
  mul_mem' := by exact (KPRankOneInductionRaw.upperBorel F v).mul_mem
  inv_mem' := by exact (KPRankOneInductionRaw.upperBorel F v).inv_mem

def diagonalTorus : Subgroup (PGL2 F v) where
  carrier := {g | ∃ A : GL2 F v,
    Matrix.ProjGenLinGroup.mk A = g ∧ A 1 0 = 0 ∧ A 0 1 = 0}
  one_mem' := by exact (KPRankOneInductionRaw.diagonalTorus F v).one_mem
  mul_mem' := by exact (KPRankOneInductionRaw.diagonalTorus F v).mul_mem
  inv_mem' := by exact (KPRankOneInductionRaw.diagonalTorus F v).inv_mem

def borelRatio : upperBorel F v →* (LocalField F v)ˣ where
  toFun b :=
    let A := Classical.choose b.property
    Units.mk0 (A 0 0 / A 1 1) (by exact Units.ne_zero (KPRankOneInductionRaw.borelRatio F v b))
  map_one' := by exact (KPRankOneInductionRaw.borelRatio F v).map_one
  map_mul' := by exact (KPRankOneInductionRaw.borelRatio F v).map_mul

theorem borelRatio_eq (b : upperBorel F v) (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A = b.val) (hupper : A 1 0 = 0) :
    (borelRatio F v b : LocalField F v) = A 0 0 / A 1 1 := by
  exact KPRankOneInductionRaw.borelRatio_eq F v b A hA hupper

def localAbs : (LocalField F v)ˣ →* (ℝ≥0)ˣ where
  toFun y := Units.mk0 ‖(y : LocalField F v)‖₊ (by exact Units.ne_zero (KPRankOneInductionRaw.localAbs F v y))
  map_one' := by exact (KPRankOneInductionRaw.localAbs F v).map_one
  map_mul' := by exact (KPRankOneInductionRaw.localAbs F v).map_mul

def ordinaryDelta : upperBorel F v →* (ℝ≥0)ˣ :=
  (localAbs F v).comp (borelRatio F v)

def diagonalMatrix (y : (LocalField F v)ˣ) : GL2 F v :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(y : LocalField F v), 0; 0, 1] (by exact KPRankOneInductionRaw.diagonalMatrix_det_ne_zero F v y)

def upperRootMatrix (x : LocalField F v) : GL2 F v :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by exact KPRankOneInductionRaw.upperRootMatrix_det_ne_zero F v x)

def diagonalElement (y : (LocalField F v)ˣ) : PGL2 F v :=
  Matrix.ProjGenLinGroup.mk (diagonalMatrix F v y)

def upperRootElement (x : LocalField F v) : PGL2 F v :=
  Matrix.ProjGenLinGroup.mk (upperRootMatrix F v x)

theorem diagonalElement_mem (y : (LocalField F v)ˣ) :
    diagonalElement F v y ∈ upperBorel F v := by
  exact KPRankOneInductionRaw.diagonalElement_mem F v y

theorem upperRootElement_mem (x : LocalField F v) :
    upperRootElement F v x ∈ upperBorel F v := by
  exact KPRankOneInductionRaw.upperRootElement_mem F v x

def halfModulus {B : Type*} [Group B] (δ : B →* (ℝ≥0)ˣ) : B →* (ℝ≥0)ˣ where
  toFun b := Units.mk0 (NNReal.sqrt (δ b : ℝ≥0)) (by exact Units.ne_zero (KPRankOneInductionRaw.halfModulus δ b))
  map_one' := by exact (KPRankOneInductionRaw.halfModulus δ).map_one
  map_mul' := by exact (KPRankOneInductionRaw.halfModulus δ).map_mul

theorem halfModulus_eq {B : Type*} [Group B] (δ : B →* (ℝ≥0)ˣ) (b : B) :
    ((halfModulus δ b : ℝ≥0) : ℝ) = Real.sqrt ((δ b : ℝ≥0) : ℝ) := by
  exact KPRankOneInductionRaw.halfModulus_eq δ b

section CoverProjection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* PGL2 F v)

def coveredBorel : Subgroup G := (upperBorel F v).comap π

def coveredTorus : Subgroup G := (diagonalTorus F v).comap π

def borelProjection : coveredBorel F v π →* upperBorel F v :=
  (π.comp (coveredBorel F v π).subtype).codRestrict (upperBorel F v) (fun b => b.property)

def deltaB : coveredBorel F v π →* (ℝ≥0)ˣ :=
  (ordinaryDelta F v).comp (borelProjection F v π)

def dB : coveredBorel F v π →* (ℝ≥0)ˣ := halfModulus (deltaB F v π)

theorem deltaB_eq (b : coveredBorel F v π) (A : GL2 F v)
    (hA : Matrix.ProjGenLinGroup.mk A = π b.val) (hupper : A 1 0 = 0) :
    ((deltaB F v π b : ℝ≥0) : ℝ) = ‖A 0 0 / A 1 1‖ := by
  exact KPRankOneInductionRaw.deltaB_eq F v π b A hA hupper

theorem dB_locallyConstant (hπ : Continuous π) :
    IsLocallyConstant (dB F v π) := by
  exact KPRankOneInductionRaw.dB_locallyConstant F v π hπ

theorem deltaB_upperRoot (x : LocalField F v) (b : coveredBorel F v π)
    (hb : π b.val = upperRootElement F v x) : deltaB F v π b = 1 := by
  exact KPRankOneInductionRaw.deltaB_upperRoot F v π x b hb

theorem coveredBorel_closed (hπ : Continuous π) :
    IsClosed (coveredBorel F v π : Set G) := by
  exact KPRankOneInductionRaw.coveredBorel_closed F v π hπ

theorem coveredFlag_compact (hπ : Continuous π) (hopen : IsOpenMap π)
    (hsurj : Function.Surjective π) :
    IsCompact (Set.univ : Set (SectionCosetSpace (coveredBorel F v π))) := by
  exact KPRankOneInductionRaw.coveredFlag_compact F v π hπ hopen hsurj

def ordinaryUpperRootHom : Multiplicative (LocalField F v) →* PGL2 F v where
  toFun x := upperRootElement F v (Multiplicative.toAdd x)
  map_one' := by exact (KPRankOneInductionRaw.ordinaryUpperRootHom F v).map_one
  map_mul' := by exact (KPRankOneInductionRaw.ordinaryUpperRootHom F v).map_mul

def coveredUpperRoot (n : Multiplicative (LocalField F v) →* G) : Subgroup G := n.range

theorem coveredTorus_le_Borel : coveredTorus F v π ≤ coveredBorel F v π := by
  exact KPRankOneInductionRaw.coveredTorus_le_Borel F v π

theorem rootLift_mem_Borel (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x)
    (x : Multiplicative (LocalField F v)) : n x ∈ coveredBorel F v π := by
  exact KPRankOneInductionRaw.rootLift_mem_Borel F v π n hn x

theorem exists_canonicalBorelRetraction [Finite π.ker]
    (hcentral : π.ker ≤ Subgroup.center G)
    (hπ : Function.Surjective π) (n : Multiplicative (LocalField F v) →* G)
    (hn : ∀ x, π (n x) = ordinaryUpperRootHom F v x) :
    ∃ q : coveredBorel F v π →* coveredTorus F v π,
      (∀ h : coveredTorus F v π,
        q ⟨h.val, coveredTorus_le_Borel F v π h.property⟩ = h) ∧
      (∀ x : Multiplicative (LocalField F v),
        q ⟨n x, rootLift_mem_Borel F v π n hn x⟩ = 1) ∧
      (∀ b : coveredBorel F v π,
        b.val * (q b : G)⁻¹ ∈ coveredUpperRoot F v n) := by
  exact KPRankOneInductionRaw.exists_canonicalBorelRetraction F v π hcentral hπ n hn

end CoverProjection

section PrincipalSeries

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℂ E] (π : G →* PGL2 F v)
    (q : coveredBorel F v π →* coveredTorus F v π)
    (τ : Representation ℂ (coveredTorus F v π) E)

def inflatedTorusRepresentation : Representation ℂ (coveredBorel F v π) E := τ.comp q

end PrincipalSeries

end DedekindZetaZeroFree.KPRankOneInduction

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGL.BorelModularCharacter
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneInduction

namespace OrdinaryModularProof
open MeasureTheory TopologicalSpace
open scoped Matrix NNReal ENNReal Matrix.Norms.Operator
variable (F : Type) [Field F] [NumberField F]
 (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))

set_option maxHeartbeats 1200000
 instance fieldSC : SecondCountableTopology (LocalField F w) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : SeparableSpace (LocalField F w) :=
    SeparableSpace.of_denseRange _ (w.denseRange_algebraMap F)
  infer_instance

private theorem diag_nz (A : GL2 F w) (hA : A 1 0 = 0) : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  have hd := Matrix.GeneralLinearGroup.det_ne_zero A
  rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hd
  exact mul_ne_zero_iff.mp hd

private theorem representative_upper (A : GL2 F w)
    (hA : Matrix.ProjGenLinGroup.mk A ∈ upperBorel F w) : A 1 0 = 0 := by
  obtain ⟨B, hB, hu⟩ := hA
  obtain ⟨t, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hB
  simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.mul_diagonal, hu] using hu

def rootCoord (b : upperBorel F w) : LocalField F w :=
  let A := Classical.choose b.property
  A 0 1 / A 0 0

private theorem rootCoord_eq (b : upperBorel F w) (A : GL2 F w)
    (hA : Matrix.ProjGenLinGroup.mk A = b.val) :
    rootCoord F w b = A 0 1 / A 0 0 := by
  obtain ⟨u, heq⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp
    (hA.trans (Classical.choose_spec b.property).1.symm)
  unfold rootCoord
  rw [← heq]
  have hs (i j : Fin 2) : (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) i j =
      A i j * (u : LocalField F w) := by
    simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_diagonal]
  dsimp only
  rw [hs, hs]
  exact mul_div_mul_right _ _ u.ne_zero

def affineMatrix (p : (LocalField F w)ˣ × LocalField F w) : GL2 F w :=
  diagonalMatrix F w p.1 * upperRootMatrix F w p.2

theorem affineMatrix_entries (p : (LocalField F w)ˣ × LocalField F w) :
    (affineMatrix F w p : Matrix (Fin 2) (Fin 2) (LocalField F w)) =
      !![(p.1 : LocalField F w), (p.1 : LocalField F w) * p.2; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineMatrix, diagonalMatrix, upperRootMatrix,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.mul_apply, Fin.sum_univ_two]

def affine (p : (LocalField F w)ˣ × LocalField F w) : upperBorel F w :=
  ⟨Matrix.ProjGenLinGroup.mk (affineMatrix F w p),
    ⟨affineMatrix F w p, rfl, by rw [affineMatrix_entries]; simp⟩⟩

theorem affine_ratio (p : (LocalField F w)ˣ × LocalField F w) :
    borelRatio F w (affine F w p) = p.1 := by
  apply Units.ext
  rw [borelRatio_eq F w _ (affineMatrix F w p) rfl]
  · rw [affineMatrix_entries]; simp
  · rw [affineMatrix_entries]; simp

theorem affine_root (p : (LocalField F w)ˣ × LocalField F w) :
    rootCoord F w (affine F w p) = p.2 := by
  rw [rootCoord_eq F w _ (affineMatrix F w p) rfl, affineMatrix_entries]
  simp [p.1.ne_zero]

theorem affine_inverse (b : upperBorel F w) :
    affine F w (borelRatio F w b, rootCoord F w b) = b := by
  obtain ⟨A, hA, h10⟩ := b.property
  have h00 := (diag_nz F w A h10).1
  have h11 := (diag_nz F w A h10).2
  apply Subtype.ext
  change Matrix.ProjGenLinGroup.mk _ = b.val
  rw [← hA]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (A 1 1) h11, ?_⟩
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    affineMatrix_entries, borelRatio_eq F w b A hA h10, rootCoord_eq F w b A hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal, h10, h11, h00]

theorem coords_continuous :
    Continuous (fun b : upperBorel F w => (borelRatio F w b, rootCoord F w b)) := by
  let S : Set (PGL2 F w) := upperBorel F w
  let p : GL2 F w → PGL2 F w := Matrix.ProjGenLinGroup.mk
  let f := S.restrictPreimage p
  have hq : Topology.IsQuotientMap f :=
    (QuotientGroup.isOpenQuotientMap_mk.restrictPreimage S).isQuotientMap
  apply hq.continuous_iff.mpr
  have hu (A : p ⁻¹' S) : (A.val : GL2 F w) 1 0 = 0 :=
    representative_upper F w A.val A.property
  have hn (A : p ⁻¹' S) := diag_nz F w A.val (hu A)
  have hentry (i j : Fin 2) : Continuous (fun A : p ⁻¹' S => (A.val : GL2 F w) i j) :=
    (continuous_apply_apply i j).comp ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (LocalField F w))).comp continuous_subtype_val)
  have hy : Continuous (fun A : p ⁻¹' S => borelRatio F w (f A)) := by
    apply Units.continuous_iff.mpr
    constructor
    · have he : (fun A : p ⁻¹' S => (borelRatio F w (f A) : LocalField F w)) =
          fun A => (A.val : GL2 F w) 0 0 / (A.val : GL2 F w) 1 1 := by
        funext A
        exact borelRatio_eq F w (f A) A.val rfl (hu A)
      change Continuous (fun A : p ⁻¹' S => (borelRatio F w (f A) : LocalField F w))
      rw [he]
      exact (hentry 0 0).div (hentry 1 1) (fun A => (hn A).2)
    · have he : (fun A : p ⁻¹' S => ((borelRatio F w (f A))⁻¹ : LocalField F w)) =
          fun A => (A.val : GL2 F w) 1 1 / (A.val : GL2 F w) 0 0 := by
        funext A
        change (borelRatio F w (f A) : LocalField F w)⁻¹ = _
        rw [borelRatio_eq F w (f A) A.val rfl (hu A), inv_div]
      change Continuous (fun A : p ⁻¹' S => (borelRatio F w (f A) : LocalField F w)⁻¹)
      rw [he]
      exact (hentry 1 1).div (hentry 0 0) (fun A => (hn A).1)
  have hx : Continuous (fun A : p ⁻¹' S => rootCoord F w (f A)) := by
    have he : (fun A : p ⁻¹' S => rootCoord F w (f A)) =
        fun A => (A.val : GL2 F w) 0 1 / (A.val : GL2 F w) 0 0 := by
      funext A
      exact rootCoord_eq F w (f A) A.val rfl
    rw [he]
    exact (hentry 0 1).div (hentry 0 0) (fun A => (hn A).1)
  exact hy.prodMk hx

theorem affine_continuous : Continuous (affine F w) := by
  have hmat : Continuous (affineMatrix F w) := by
    apply Units.continuous_iff.mpr
    constructor
    · have he : (fun p => (affineMatrix F w p : Matrix (Fin 2) (Fin 2) (LocalField F w))) =
          fun p => !![(p.1 : LocalField F w), (p.1 : LocalField F w) * p.2; 0, 1] := by
        funext p; exact affineMatrix_entries F w p
      change Continuous (fun p => (affineMatrix F w p : Matrix (Fin 2) (Fin 2) (LocalField F w)))
      rw [he]
      fun_prop
    · have he : (fun p => Units.val ((affineMatrix F w p)⁻¹)) =
          fun p => !![Units.val (p.1⁻¹), -p.2; 0, 1] := by
        funext p
        have hh : (affineMatrix F w p)⁻¹ = affineMatrix F w (p.1⁻¹, -(p.1 : LocalField F w) * p.2) := by
          apply inv_eq_of_mul_eq_one_left
          apply Units.ext
          rw [Matrix.GeneralLinearGroup.coe_mul, affineMatrix_entries, affineMatrix_entries]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, p.1.ne_zero]
        rw [hh, affineMatrix_entries]
        simp [p.1.ne_zero]
      rw [he]
      fun_prop
  exact (QuotientGroup.continuous_mk.comp hmat).subtype_mk _

def affineHomeomorph : (LocalField F w)ˣ × LocalField F w ≃ₜ upperBorel F w where
  toFun := affine F w
  invFun b := (borelRatio F w b, rootCoord F w b)
  left_inv p := by simp only [affine_ratio, affine_root]
  right_inv := affine_inverse F w
  continuous_toFun := affine_continuous F w
  continuous_invFun := coords_continuous F w

instance unitsLC : LocallyCompactSpace (LocalField F w)ˣ :=
  (Units.isOpenEmbedding_val (R := LocalField F w)).locallyCompactSpace

instance unitsSC : SecondCountableTopology (LocalField F w)ˣ :=
  (Units.isOpenEmbedding_val (R := LocalField F w)).isEmbedding.secondCountableTopology

instance borelLC : LocallyCompactSpace (upperBorel F w) :=
  (affineHomeomorph F w).symm.isOpenEmbedding.locallyCompactSpace

instance borelSC : SecondCountableTopology (upperBorel F w) :=
  (affineHomeomorph F w).symm.isEmbedding.secondCountableTopology

instance borelT2 : T2Space (upperBorel F w) :=
  (affineHomeomorph F w).symm.isEmbedding.t2Space

end OrdinaryModularProof

end DedekindZetaZeroFree.KPRankOneInduction

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicRationalSplitting
section








open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.KPRationalAdelicSplitting

noncomputable section
set_option autoImplicit false

open KPAdelicCoverRestrictedProduct

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rationalScalars : Subgroup (KubotaRankTwo.GL2 F) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2) : Fˣ →* KubotaRankTwo.GL2 F).range

theorem rationalScalars_central :
    rationalScalars F ≤ Subgroup.center (KubotaRankTwo.GL2 F) := by
  rintro g ⟨z, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro h
  exact (Matrix.GeneralLinearGroup.scalar_commute z h).symm

instance rationalScalars_normal : (rationalScalars F).Normal :=
  Subgroup.normal_of_le_center (rationalScalars_central F)

abbrev RationalPGL2 := KubotaRankTwo.GL2 F ⧸ rationalScalars F

theorem rationalScalars_le_ker : rationalScalars F ≤
    ((scalarQuotient F ζ hζ).comp (rationalHom F ζ hζ)).ker := by
  rintro g ⟨z, rfl⟩
  change scalarQuotient F ζ hζ (rationalSection F ζ hζ _) = 1
  rw [rationalSection_scalar]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩

def rationalPGLHom : RationalPGL2 F →* CubicPGL2Adelic F ζ hζ :=
  QuotientGroup.lift (rationalScalars F)
    ((scalarQuotient F ζ hζ).comp (rationalHom F ζ hζ))
    (rationalScalars_le_ker F ζ hζ)

def NCoordinates (x : Adeles F) (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v x)

def ACoordinates (y : Ideles F) (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPStandardLocalRootLifts.A F ζ hζ v (Units.map (adeleEval F v) y)

def WCoordinates (v : KPHilbert.Place F) : KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPStandardLocalRootLifts.W F ζ hζ v

theorem integral_iff (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (x : q.adicCompletion F) : x ∈ KPTameCompact.O F q ↔ x ∈ q.adicCompletionIntegers F := by
  letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  change (ValuativeRel.valuation (q.adicCompletion F)) x ≤ 1 ↔ Valued.v x ≤ 1
  rw [← Valuation.vle_one_iff]
  letI : Valued.v.Compatible := Valuation.Compatible.ofValuation (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))
  exact Valuation.vle_one_iff Valued.v

private theorem finite_eventually {P : KPHilbert.Place F → Prop}
    (h : ∀ᶠ q in Filter.cofinite, P (Sum.inr q)) : ∀ᶠ v in Filter.cofinite, P v := by
  simp only [Filter.eventually_cofinite] at h ⊢
  apply Set.finite_preimage_inl_and_inr.mp
  exact ⟨Set.toFinite _, h⟩

private theorem good_N (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hq : ¬ Bad F q) (t : KPTameCompact.O F q) :
    KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) t ∈ compact F ζ hζ (Sum.inr q) := by
  simp only [compact, finiteCompact, dif_neg hq]
  refine ⟨KPStandardLocalRootLifts.integralN F q t, ?_⟩
  change KPLocalCover.CubicGL2Raw.mk _ _ = _
  exact (KPStandardLocalRootLifts.N_eq_compact F ζ hζ q (fun h3 => hq (Or.inr h3)) t).symm

theorem good_A (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hq : ¬ Bad F q) (y : (KPTameCompact.O F q)ˣ) :
    KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q)
      (Units.map (KPTameCompact.O F q).subtype y) ∈ compact F ζ hζ (Sum.inr q) := by
  simp only [compact, finiteCompact, dif_neg hq]
  refine ⟨KPStandardLocalRootLifts.integralA F q y, ?_⟩
  change KPLocalCover.CubicGL2Raw.mk _ _ = _
  exact (KPStandardLocalRootLifts.A_eq_compact F ζ hζ q (fun h3 => hq (Or.inr h3)) y).symm

theorem NCoordinates_restricted (x : Adeles F) :
    ∀ᶠ v in Filter.cofinite, NCoordinates F ζ hζ x v ∈ (compact F ζ hζ v : Set _) := by
  apply finite_eventually F
  have hg : ∀ᶠ q in Filter.cofinite, ¬ Bad F q := by
    simpa [Filter.mem_cofinite] using bad_finite F
  filter_upwards [x.2.2, hg] with q hx hq
  exact good_N F ζ hζ q hq ⟨x.2 q, (integral_iff F q _).mpr hx⟩

theorem ACoordinates_restricted (y : Ideles F) :
    ∀ᶠ v in Filter.cofinite, ACoordinates F ζ hζ y v ∈ (compact F ζ hζ v : Set _) := by
  apply finite_eventually F
  have hg : ∀ᶠ q in Filter.cofinite, ¬ Bad F q := by
    simpa [Filter.mem_cofinite] using bad_finite F
  filter_upwards [(y : Adeles F).2.2, (↑y⁻¹ : Adeles F).2.2, hg] with q hy hi hq
  let u : (KPTameCompact.O F q)ˣ :=
    { val := ⟨(y : Adeles F).2 q, (integral_iff F q _).mpr hy⟩
      inv := ⟨(↑y⁻¹ : Adeles F).2 q, (integral_iff F q _).mpr hi⟩
      val_inv := by apply Subtype.ext; exact congrArg (fun z : Adeles F => z.2 q) y.val_inv
      inv_val := by apply Subtype.ext; exact congrArg (fun z : Adeles F => z.2 q) y.inv_val }
  have he : Units.map (KPTameCompact.O F q).subtype u = Units.map (adeleEval F (Sum.inr q)).toMonoidHom y := by
    apply Units.ext
    rfl
  have hh := good_A F ζ hζ q hq u
  rw [he] at hh
  exact hh

theorem WCoordinates_restricted :
    ∀ᶠ v in Filter.cofinite, WCoordinates F ζ hζ v ∈ (compact F ζ hζ v : Set _) := by
  simpa only [WCoordinates, rationalCoordinates_W] using
    rationalCoordinates_restricted F ζ hζ (KPStandardLocalRootLifts.weylSwap F)

def NTuple (x : Adeles F) : RestrictedCover F ζ hζ :=
  ⟨NCoordinates F ζ hζ x, NCoordinates_restricted F ζ hζ x⟩

def ATuple (y : Ideles F) : RestrictedCover F ζ hζ :=
  ⟨ACoordinates F ζ hζ y, ACoordinates_restricted F ζ hζ y⟩

def WTuple : RestrictedCover F ζ hζ :=
  ⟨WCoordinates F ζ hζ, WCoordinates_restricted F ζ hζ⟩

def N (x : Adeles F) : CubicGL2Adelic F ζ hζ :=
  amalgamation F ζ hζ (NTuple F ζ hζ x)

def A (y : Ideles F) : CubicGL2Adelic F ζ hζ :=
  amalgamation F ζ hζ (ATuple F ζ hζ y)

def W : CubicGL2Adelic F ζ hζ :=
  amalgamation F ζ hζ (WTuple F ζ hζ)

def localAdele (v : KPHilbert.Place F) (x : KPHilbert.Completion F v) : Adeles F :=
  match v with
  | Sum.inl w => (Pi.single w x, 0)
  | Sum.inr q => (0, RestrictedProduct.single
      (fun q : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => q.adicCompletionIntegers F) q x)

def localIdele (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) : Ideles F :=
  match v with
  | Sum.inl w => Units.map (NumberField.AdeleRing.ofCompletion (𝓞 F) F w) y
  | Sum.inr q => Units.map (NumberField.AdeleRing.ofAdicCompletion (𝓞 F) F q) y

theorem eval_localAdele (v w : KPHilbert.Place F) (x : KPHilbert.Completion F v) :
    adeleEval F w (localAdele F v x) = Pi.single v x w := by
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      change Pi.single (M := fun u : NumberField.InfinitePlace F => u.Completion) v x w =
        Pi.single (M := KPHilbert.Completion F) (Sum.inl v) x (Sum.inl w)
      by_cases h : w = v
      · subst w; simp
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inl_injective.ne h)]
    | inr w => change 0 = _; simp
  | inr v =>
    cases w with
    | inl w => change 0 = _; simp
    | inr w =>
      change Pi.single v x w = Pi.single (Sum.inr v) x (Sum.inr w)
      by_cases h : w = v
      · subst w; simp
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inr_injective.ne h)]

theorem eval_localIdele (v w : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) :
    Units.map (adeleEval F w).toMonoidHom (localIdele F v y) =
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) v y w := by
  apply Units.ext
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      change Pi.mulSingle (M := fun u : NumberField.InfinitePlace F => u.Completion) v y.val w =
        ↑(Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inl v) y (Sum.inl w))
      by_cases h : w = v
      · subst w; simp
      · simp [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne (Sum.inl_injective.ne h)]
    | inr w => change (1 : KPHilbert.Completion F (Sum.inr w)) = _; simp
  | inr v =>
    cases w with
    | inl w => change (1 : KPHilbert.Completion F (Sum.inl w)) = _; simp
    | inr w =>
      change Pi.mulSingle v (↑y : KPHilbert.Completion F (Sum.inr v)) w =
        ↑(Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) (Sum.inr v) y (Sum.inr w))
      by_cases h : w = v
      · subst w; simp
      · simp [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne h)]

theorem N_local (v : KPHilbert.Place F) (x : KPHilbert.Completion F v) :
    N F ζ hζ (localAdele F v x) =
      localInjection F ζ hζ v (KPStandardLocalRootLifts.N F ζ hζ v x) := by
  unfold N localInjection
  simp only [MonoidHom.comp_apply]
  congr 1
  apply RestrictedProduct.ext
  intro w
  change KPStandardLocalRootLifts.N F ζ hζ w (adeleEval F w (localAdele F v x)) =
    Pi.mulSingle v (KPStandardLocalRootLifts.N F ζ hζ v x) w
  rw [eval_localAdele]
  by_cases h : w = v
  · subst w; simp
  · simp [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]

theorem A_local (v : KPHilbert.Place F) (y : (KPHilbert.Completion F v)ˣ) :
    A F ζ hζ (localIdele F v y) =
      localInjection F ζ hζ v (KPStandardLocalRootLifts.A F ζ hζ v y) := by
  unfold A localInjection
  simp only [MonoidHom.comp_apply]
  congr 1
  apply RestrictedProduct.ext
  intro w
  change KPStandardLocalRootLifts.A F ζ hζ w (Units.map (adeleEval F w) (localIdele F v y)) =
    Pi.mulSingle v (KPStandardLocalRootLifts.A F ζ hζ v y) w
  have he : Units.map (adeleEval F w) (localIdele F v y) =
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) v y w := by
    apply Units.ext
    exact congrArg Units.val (eval_localIdele F v w y)
  rw [he]
  by_cases h : w = v
  · subst w; simp
  · simp [Pi.mulSingle_eq_of_ne h]

@[simp] theorem WTuple_eval (v : KPHilbert.Place F) :
    WTuple F ζ hζ v = KPStandardLocalRootLifts.W F ζ hζ v := rfl

private theorem eval_algebraMap (v : KPHilbert.Place F) (x : F) :
    adeleEval F v (algebraMap F (Adeles F) x) = algebraMap F (KPHilbert.Completion F v) x := by
  cases v <;> rfl

theorem eval_rationalUnit (v : KPHilbert.Place F) (y : Fˣ) :
    Units.map (adeleEval F v).toMonoidHom (Units.map (algebraMap F (Adeles F)).toMonoidHom y) =
      Units.map (algebraMap F (KPHilbert.Completion F v)).toMonoidHom y := by
  apply Units.ext
  exact eval_algebraMap F v y

theorem N_rational (x : F) :
    N F ζ hζ (algebraMap F (Adeles F) x) =
      rationalSection F ζ hζ (KubotaRankTwo.n F x) := by
  change amalgamation F ζ hζ _ = amalgamation F ζ hζ _
  congr 1
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.N F ζ hζ v _ = rationalCoordinates F ζ hζ _ v
  rw [eval_algebraMap, rationalCoordinates_N]

theorem A_rational (y : Fˣ) :
    A F ζ hζ (Units.map (algebraMap F (Adeles F)) y) =
      rationalSection F ζ hζ (KubotaRankTwo.d F y 1) := by
  change amalgamation F ζ hζ _ = amalgamation F ζ hζ _
  congr 1
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.A F ζ hζ v _ = rationalCoordinates F ζ hζ _ v
  rw [rationalCoordinates_A]
  congr 1
  apply Units.ext
  exact eval_algebraMap F v y

theorem W_rational :
    W F ζ hζ = rationalSection F ζ hζ (KPStandardLocalRootLifts.weylSwap F) := by
  change amalgamation F ζ hζ _ = amalgamation F ζ hζ _
  congr 1
  apply RestrictedProduct.ext
  intro v
  exact (rationalCoordinates_W F ζ hζ v).symm

theorem projection_N (x : Adeles F) (v : KPHilbert.Place F) :
    matrixEval F v (projection F ζ hζ (N F ζ hζ x)) =
      KubotaRankTwo.n (KPHilbert.Completion F v) (adeleEval F v x) := by
  rw [N, projection_amalgamation, restrictedProjection_eval]
  rfl

theorem projection_A (y : Ideles F) (v : KPHilbert.Place F) :
    matrixEval F v (projection F ζ hζ (A F ζ hζ y)) =
      KubotaRankTwo.d (KPHilbert.Completion F v) (Units.map (adeleEval F v) y) 1 := by
  rw [A, projection_amalgamation, restrictedProjection_eval]
  rfl

@[simp] theorem N_zero : N F ζ hζ 0 = 1 := by
  change amalgamation F ζ hζ (NTuple F ζ hζ 0) = 1
  have h : NTuple F ζ hζ 0 = 1 := by
    apply RestrictedProduct.ext
    intro v
    change KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v 0) = 1
    simp
  rw [h, map_one]

theorem N_add (x t : Adeles F) :
    N F ζ hζ (x + t) = N F ζ hζ x * N F ζ hζ t := by
  change amalgamation F ζ hζ _ = amalgamation F ζ hζ _ * amalgamation F ζ hζ _
  rw [← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v (x + t)) =
    KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v x) *
      KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v t)
  rw [map_add, KPStandardLocalRootLifts.N_add]

theorem W_sq : W F ζ hζ ^ 2 = 1 := by
  change (amalgamation F ζ hζ (WTuple F ζ hζ)) ^ 2 = 1
  rw [← map_pow]
  have h : WTuple F ζ hζ ^ 2 = 1 := by
    apply RestrictedProduct.ext
    intro v
    exact KPStandardLocalRootLifts.W_sq F ζ hζ v
  rw [h, map_one]

theorem upper_diagonal (x : Adeles F) (y : Ideles F) :
    N F ζ hζ x * A F ζ hζ y =
      A F ζ hζ y * N F ζ hζ (x * (↑y⁻¹ : Adeles F)) := by
  unfold N A
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.N F ζ hζ v _ * KPStandardLocalRootLifts.A F ζ hζ v _ =
    KPStandardLocalRootLifts.A F ζ hζ v _ * KPStandardLocalRootLifts.N F ζ hζ v _
  rw [KPCorrectedBruhatLifts.upper_diagonal]
  congr 2
  simp [div_eq_mul_inv]

theorem weyl_diagonal (y : Ideles F) :
    W F ζ hζ * A F ζ hζ y =
      scalarHom F ζ hζ y * A F ζ hζ y⁻¹ * W F ζ hζ := by
  unfold W A scalarHom
  simp only [MonoidHom.comp_apply]
  rw [← map_mul, ← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.W F ζ hζ v * KPStandardLocalRootLifts.A F ζ hζ v _ =
    KPScalarSplitCentral.scalarHom F ζ hζ v _ * KPStandardLocalRootLifts.A F ζ hζ v _ *
      KPStandardLocalRootLifts.W F ζ hζ v
  rw [KPCorrectedBruhatLifts.weyl_diagonal]
  simp

def pglN (x : Adeles F) : CubicPGL2Adelic F ζ hζ :=
  scalarQuotient F ζ hζ (N F ζ hζ x)

def pglA (y : Ideles F) : CubicPGL2Adelic F ζ hζ :=
  scalarQuotient F ζ hζ (A F ζ hζ y)

def pglW : CubicPGL2Adelic F ζ hζ := scalarQuotient F ζ hζ (W F ζ hζ)

theorem quotient_upper_diagonal (x : Adeles F) (y : Ideles F) :
    pglN F ζ hζ x * pglA F ζ hζ y =
      pglA F ζ hζ y * pglN F ζ hζ (x * (↑y⁻¹ : Adeles F)) := by
  simpa only [map_mul, pglN, pglA] using
    congrArg (scalarQuotient F ζ hζ) (upper_diagonal F ζ hζ x y)

theorem quotient_weyl_diagonal (y : Ideles F) :
    pglW F ζ hζ * pglA F ζ hζ y = pglA F ζ hζ y⁻¹ * pglW F ζ hζ := by
  have hs (y : Ideles F) : scalarQuotient F ζ hζ (scalarHom F ζ hζ y) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  simpa only [map_mul, pglW, pglA, hs, one_mul] using
    congrArg (scalarQuotient F ζ hζ) (weyl_diagonal F ζ hζ y)

end
end DedekindZetaZeroFree.KPRationalAdelicSplitting

section

open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.KPRationalAdelicSplitting

noncomputable section
set_option autoImplicit false

open KPAdelicCoverRestrictedProduct

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem rational_splitting :
    Function.Injective (rationalHom F ζ hζ) ∧
      (projection F ζ hζ).comp (rationalHom F ζ hζ) = rationalBase F := by
  refine ⟨rationalHom_injective F ζ hζ, ?_⟩
  apply MonoidHom.ext
  intro g
  exact projection_rationalSection F ζ hζ g

def rationalPGLQuotient : KubotaRankTwo.GL2 F →* RationalPGL2 F :=
  QuotientGroup.mk' (rationalScalars F)

@[simp] theorem rationalPGLHom_mk (g : KubotaRankTwo.GL2 F) :
    rationalPGLHom F ζ hζ (rationalPGLQuotient F g) =
      scalarQuotient F ζ hζ (rationalSection F ζ hζ g) := rfl

theorem rationalScalars_le_base_ker : rationalScalars F ≤
    ((QuotientGroup.mk' (scalarSubgroup F)).comp (rationalBase F)).ker := by
  rintro g ⟨z, rfl⟩
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.map (algebraMap F (Adeles F)) z, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  by_cases h : i = j <;> simp [rationalBase, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal, h]

def rationalPGLBase : RationalPGL2 F →* AdelicPGL2 F :=
  QuotientGroup.lift (rationalScalars F)
    ((QuotientGroup.mk' (scalarSubgroup F)).comp (rationalBase F))
    (rationalScalars_le_base_ker F)

private theorem rationalBase_scalar (g : KubotaRankTwo.GL2 F)
    (hg : rationalBase F g ∈ scalarSubgroup F) : g ∈ rationalScalars F := by
  obtain ⟨y, hy⟩ := hg
  have hinj := NumberField.AdeleRing.algebraMap_injective (𝓞 F) F
  have hentry (i j : Fin 2) : algebraMap F (Adeles F) (g i j) =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) y) i j := by
    exact congrArg (fun m : AdelicGL2 F => m i j) hy.symm
  have he : algebraMap F (Adeles F) (g 0 0) = (y : Adeles F) := by
    simpa using hentry 0 0
  have hn : g 0 0 ≠ 0 := by
    intro h
    have hey : (y : Adeles F) = 0 := by simpa [h] using he.symm
    exact y.ne_zero hey
  refine ⟨Units.mk0 (g 0 0) hn, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply hinj
  by_cases hij : i = j
  · subst j
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal, he] using
      (hentry i i).symm
  · simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal, hij] using
      (hentry i j).symm

private theorem rationalPGLBase_injective : Function.Injective (rationalPGLBase F) := by
  apply (rationalPGLBase F).ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  induction x using QuotientGroup.induction_on with
  | H g =>
    apply (QuotientGroup.eq_one_iff _).mpr
    apply rationalBase_scalar F g
    exact (QuotientGroup.eq_one_iff _).mp hx

theorem rationalPGL_splitting :
    Function.Injective (rationalPGLHom F ζ hζ) ∧
      (pglProjection F ζ hζ).comp (rationalPGLHom F ζ hζ) = rationalPGLBase F := by
  have he : (pglProjection F ζ hζ).comp (rationalPGLHom F ζ hζ) = rationalPGLBase F := by
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change QuotientGroup.mk (projection F ζ hζ (rationalSection F ζ hζ g)) =
        QuotientGroup.mk (rationalBase F g)
      rw [projection_rationalSection]
  refine ⟨?_, he⟩
  intro x y h
  apply rationalPGLBase_injective F
  rw [← he]
  exact congrArg (pglProjection F ζ hζ) h

def LowerNCoordinates (x : Adeles F) (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v :=
  KPStandardLocalRootLifts.LowerN F ζ hζ v (adeleEval F v x)

private theorem good_LowerN (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (hq : ¬ Bad F q) (t : KPTameCompact.O F q) :
    KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inr q) t ∈ compact F ζ hζ (Sum.inr q) := by
  simp only [compact, finiteCompact, dif_neg hq]
  refine ⟨KPStandardLocalRootLifts.integralLowerN F q t, ?_⟩
  change KPLocalCover.CubicGL2Raw.mk _ _ = _
  exact (KPStandardLocalRootLifts.LowerN_eq_compact F ζ hζ q (fun h3 => hq (Or.inr h3)) t).symm

theorem LowerNCoordinates_restricted (x : Adeles F) :
    ∀ᶠ v in Filter.cofinite, LowerNCoordinates F ζ hζ x v ∈ (compact F ζ hζ v : Set _) := by
  apply finite_eventually F
  have hg : ∀ᶠ q in Filter.cofinite, ¬ Bad F q := by
    simpa [Filter.mem_cofinite] using bad_finite F
  filter_upwards [x.2.2, hg] with q hx hq
  exact good_LowerN F ζ hζ q hq ⟨x.2 q, (integral_iff F q _).mpr hx⟩

def LowerNTuple (x : Adeles F) : RestrictedCover F ζ hζ :=
  ⟨LowerNCoordinates F ζ hζ x, LowerNCoordinates_restricted F ζ hζ x⟩

def LowerN (x : Adeles F) : CubicGL2Adelic F ζ hζ :=
  amalgamation F ζ hζ (LowerNTuple F ζ hζ x)

theorem LowerN_local (v : KPHilbert.Place F) (x : KPHilbert.Completion F v) :
    LowerN F ζ hζ (localAdele F v x) =
      localInjection F ζ hζ v (KPStandardLocalRootLifts.LowerN F ζ hζ v x) := by
  unfold LowerN localInjection
  simp only [MonoidHom.comp_apply]
  congr 1
  apply RestrictedProduct.ext
  intro w
  change KPStandardLocalRootLifts.LowerN F ζ hζ w (adeleEval F w (localAdele F v x)) =
    Pi.mulSingle v (KPStandardLocalRootLifts.LowerN F ζ hζ v x) w
  rw [eval_localAdele]
  by_cases h : w = v
  · subst w; simp
  · simp [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]

@[simp] theorem LowerN_zero : LowerN F ζ hζ 0 = 1 := by
  change amalgamation F ζ hζ (LowerNTuple F ζ hζ 0) = 1
  have h : LowerNTuple F ζ hζ 0 = 1 := by
    apply RestrictedProduct.ext
    intro v
    change KPStandardLocalRootLifts.LowerN F ζ hζ v (adeleEval F v 0) = 1
    simp
  rw [h, map_one]

def pglLowerN (x : Adeles F) : CubicPGL2Adelic F ζ hζ :=
  scalarQuotient F ζ hζ (LowerN F ζ hζ x)

end
end DedekindZetaZeroFree.KPRationalAdelicSplitting

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CubicLocalAndAdelicCovers
section






open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPCubicCoverConstruction

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev LocalGL2Cover (v : KPHilbert.Place F) := KPLocalCover.CubicGL2Raw F ζ hζ v

abbrev localTopology (v : KPHilbert.Place F) :=
  KPAdelicCoverRestrictedProduct.localTopology F ζ hζ v

theorem local_topological_cover (v : KPHilbert.Place F) :
    letI := localTopology F ζ hζ v
    T2Space (LocalGL2Cover F ζ hζ v) ∧
      LocallyCompactSpace (LocalGL2Cover F ζ hζ v) ∧
      IsTopologicalGroup (LocalGL2Cover F ζ hζ v) ∧
      IsLocalHomeomorph (KPLocalCover.projection F ζ hζ v) ∧
      DiscreteTopology (KPLocalCover.projection F ζ hζ v).ker ∧
      ∀ g : KPLocalCover.LocalGL2 F v,
        Nat.card {x : LocalGL2Cover F ζ hζ v |
          KPLocalCover.projection F ζ hζ v x = g} = 3 := by
  cases v with
  | inl w => exact KPLocalChartTopology.complex_topological_cover F ζ hζ w
  | inr q =>
    let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
    have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
    have ht := KPLocalChartTopology.finite_topological_group F ζ hζ q m hm
    have hp := KPLocalChartTopology.finite_projection F ζ hζ q m hm
    exact ⟨ht.1, ht.2.1, ht.2.2, hp.1,
      (KPLocalChartTopology.finite_discrete_kernel F ζ hζ q m hm).1, hp.2⟩

abbrev AdelicGL2Cover := KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ

abbrev AdelicPGL2Cover := KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ

theorem adelic_topological_covers :
    (T2Space (AdelicGL2Cover F ζ hζ) ∧ LocallyCompactSpace (AdelicGL2Cover F ζ hζ) ∧
      IsTopologicalGroup (AdelicGL2Cover F ζ hζ) ∧
      IsLocalHomeomorph (KPAdelicCoverRestrictedProduct.projection F ζ hζ)) ∧
    (T2Space (AdelicPGL2Cover F ζ hζ) ∧ LocallyCompactSpace (AdelicPGL2Cover F ζ hζ) ∧
      IsTopologicalGroup (AdelicPGL2Cover F ζ hζ) ∧
      IsLocalHomeomorph (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)) := by
  exact ⟨KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ,
    KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ⟩

abbrev adelicW := KPRationalAdelicSplitting.W F ζ hζ

end
end DedekindZetaZeroFree.KPCubicCoverConstruction

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCompactLevels
section







noncomputable section
namespace DedekindZetaZeroFree.ActualQuotientTopology.Cover
open Topology
open scoped Pointwise
open scoped NumberField Classical

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev RawCover := KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ

open NumberField IsDedekindDomain
open KPAdelicCoverRestrictedProduct
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
set_option maxHeartbeats 800000

set_option backward.isDefEq.respectTransparency false in
private theorem local_secondCountable (v : KPHilbert.Place F) :
    SecondCountableTopology (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w =>
    letI : SecondCountableTopology w.Completion := by
      rcases w.isReal_or_isComplex with hv | hv
      · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).toHomeomorph.isEmbedding.secondCountableTopology
      · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).toHomeomorph.isEmbedding.secondCountableTopology
    letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) w.Completion) := by
      change SecondCountableTopology (Fin 2 → Fin 2 → w.Completion)
      infer_instance
    letI : SecondCountableTopology (KPHilbert.Completion F (Sum.inl w)) := by
      change SecondCountableTopology w.Completion
      infer_instance
    letI : SecondCountableTopology (KPLocalCover.LocalGL2 F (Sum.inl w)) := by
      haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w))) := by
        change SecondCountableTopology (Fin 2 → Fin 2 → KPHilbert.Completion F (Sum.inl w))
        infer_instance
      letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w)))ᵐᵒᵖ :=
        MulOpposite.opHomeomorph.symm.secondCountableTopology
      exact Units.isEmbedding_embedProduct.secondCountableTopology
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    have hi : Topology.IsEmbedding (KPLocalChartTopology.complexCoordinates F ζ hζ w) :=
      ⟨⟨rfl⟩, (KPLocalChartTopology.complexCoordinates F ζ hζ w).injective⟩
    exact hi.secondCountableTopology
  | inr q =>
    letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
    letI : TopologicalSpace.SeparableSpace (q.adicCompletion F) :=
      ⟨⟨Set.range (algebraMap F (q.adicCompletion F)), Set.countable_range _,
        HeightOneSpectrum.denseRange_algebraMap F q⟩⟩
    letI : SecondCountableTopology (q.adicCompletion F) := inferInstance
    letI : SecondCountableTopology (KPHilbert.Completion F (Sum.inr q)) := by
      change SecondCountableTopology (q.adicCompletion F)
      infer_instance
    letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inr q))) := by
      change SecondCountableTopology (Fin 2 → Fin 2 → KPHilbert.Completion F (Sum.inr q))
      infer_instance
    letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inr q)))ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.secondCountableTopology
    letI : SecondCountableTopology (KPLocalCover.LocalGL2 F (Sum.inr q)) :=
      Units.isEmbedding_embedProduct.secondCountableTopology
    letI : SecondCountableTopology (KPLocalCube.LocalGL2 F q) := by
      letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPLocalCube.LocalField F q)) := by
        change SecondCountableTopology (Fin 2 → Fin 2 → q.adicCompletion F)
        infer_instance
      letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (KPLocalCube.LocalField F q))ᵐᵒᵖ :=
        MulOpposite.opHomeomorph.symm.secondCountableTopology
      exact Units.isEmbedding_embedProduct.secondCountableTopology
    let m := depth F ζ hζ q
    have hm := depth_admissible F ζ hζ q
    let U (g : KPLocalCover.LocalGL2 F (Sum.inr q)) : Set (KPLocalCover.LocalGL2 F (Sum.inr q)) :=
      Set.range ((Homeomorph.mulLeft g) ∘ (Subtype.val : KPLocalCube.Gamma F q m → _))
    have hU (g : KPLocalCover.LocalGL2 F (Sum.inr q)) : U g ∈ 𝓝 g := by
      have ho : Topology.IsOpenEmbedding ((Homeomorph.mulLeft g) ∘
          (Subtype.val : KPLocalCube.Gamma F q m → _)) := (Homeomorph.mulLeft g).isOpenEmbedding.comp
        (KPLocalCube.Gamma_compact_open F q m hm.1).2.isOpenEmbedding_subtypeVal
      have heq : (Homeomorph.mulLeft g : _ → _) ∘ (Subtype.val : KPLocalCube.Gamma F q m → _) =
          (fun k : KPLocalCube.Gamma F q m => g * k.val) := rfl
      have hopen : IsOpen (U g) := by
        simpa only [U, Set.image_univ, heq] using ho.isOpen_range
      apply hopen.mem_nhds
      exact ⟨1, mul_one g⟩
    obtain ⟨s, hs, hcover⟩ := LindelofSpace.elim_nhds_subcover U hU
    letI : Countable s := hs.to_subtype
    let V (g : s) : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
      {x | x.g ∈ U g.val}
    have hV (g : s) : IsOpen (V g) := by
      have ho := (Homeomorph.mulLeft g.val).isOpenEmbedding.comp
        (KPLocalCube.Gamma_compact_open F q m hm.1).2.isOpenEmbedding_subtypeVal
      exact ho.isOpen_range.preimage
        (KPLocalChartTopology.finite_projection F ζ hζ q m hm).1.continuous
    letI : ∀ g : s, SecondCountableTopology (V g) := fun g => by
      letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
      letI : SecondCountableTopology (KPLocalCube.Gamma F q m) :=
        Topology.IsEmbedding.subtypeVal.secondCountableTopology
      letI : SecondCountableTopology (rootsOfUnity 3 F) := inferInstance
      obtain ⟨e, _⟩ := KPLocalChartTopology.finite_three_sheet_trivialization F ζ hζ q m hm g.val
      have heq : V g = {x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) |
          x.g ∈ (fun k : KPLocalCube.Gamma F q m => g.val * k.val) '' Set.univ} := by
        ext x
        simp only [V, U, Set.mem_setOf_eq, Set.image_univ]
        rfl
      rw [heq]
      exact e.symm.secondCountableTopology
    apply TopologicalSpace.secondCountableTopology_of_countable_cover hV
    apply Set.eq_univ_of_forall
    intro x
    have hx : x.g ∈ ⋃ g ∈ s, U g := by rw [hcover]; trivial
    obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hx⟩

set_option backward.isDefEq.respectTransparency false in
private theorem restricted_secondCountable : SecondCountableTopology (RestrictedCover F ζ hζ) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (𝓞 F) := Function.Injective.countable RingOfIntegers.coe_injective
  letI : Countable (Ideal (𝓞 F)) := by
    have h : Function.Surjective (fun s : Finset (𝓞 F) => Ideal.span (↑s : Set (𝓞 F))) := by
      intro I
      exact IsNoetherian.noetherian I
    exact h.countable
  letI : Countable (HeightOneSpectrum (𝓞 F)) :=
    Function.Injective.countable (fun _ _ h => HeightOneSpectrum.ext h)
  letI : ∀ v : KPHilbert.Place F, SecondCountableTopology
      (KPLocalCover.CubicGL2Raw F ζ hζ v) := local_secondCountable F ζ hζ
  let X := fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F ζ hζ v
  let C := fun v : KPHilbert.Place F => (compact F ζ hζ v : Set (X v))
  let f (s : Finset (KPHilbert.Place F)) :=
    RestrictedProduct.inclusion X C (Filter.le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite)
  let U (s : Finset (KPHilbert.Place F)) : Set (RestrictedCover F ζ hζ) := Set.range (f s)
  have hf (s : Finset (KPHilbert.Place F)) : Topology.IsOpenEmbedding (f s) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal (compact_open F ζ hζ) _
  letI (s : Finset (KPHilbert.Place F)) :
      SecondCountableTopology (RestrictedProduct X C (Filter.principal (↑s : Set _)ᶜ)) :=
    RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
  letI : ∀ s : Finset (KPHilbert.Place F), SecondCountableTopology (U s) :=
    fun s => (hf s).toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) (fun s => (hf s).isOpen_range)
  apply Set.eq_univ_of_forall
  intro a
  have ha : {v | a v ∉ compact F ζ hζ v}.Finite := a.2
  apply Set.mem_iUnion_of_mem ha.toFinset
  refine Set.mem_range.mpr ⟨⟨a.1, ?_⟩, rfl⟩
  intro v hv
  change a v ∈ compact F ζ hζ v
  simpa using hv

theorem rawCover_secondCountable : SecondCountableTopology (RawCover F ζ hζ) := by
  letI : SecondCountableTopology (RestrictedCover F ζ hζ) := restricted_secondCountable F ζ hζ
  letI : ∀ v : KPHilbert.Place F, IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    fun v => by
      cases v with
      | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
      | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q
          (depth F ζ hζ q) (depth_admissible F ζ hζ q)).2.2
  letI : Fact (∀ v, IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) :=
    ⟨compact_open F ζ hζ⟩
  haveI : IsTopologicalGroup (RestrictedCover F ζ hζ) := inferInstance
  haveI : SecondCountableTopology (CubicGL2Adelic F ζ hζ) := inferInstance
  infer_instance

end DedekindZetaZeroFree.ActualQuotientTopology.Cover

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.SixthPowerTorusRootCongruence
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction
open NumberField IsDedekindDomain

theorem root_torus_sixth_mem_kStar
    {F : Type} [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (p : HeightOneSpectrum (𝓞 F))
    (hp : ringChar (KPTameCompact.O F p ⧸ KPTameCompact.p F p) ≠ 3)
    (u : (KPTameCompact.O F p)ˣ) (t t' : KPTameCompact.K F p)
    (ht : t' - (KPTameCompact.unitInclusion F p u : KPTameCompact.K F p) ^ 6 * t ∈
      KPTameCompact.O F p) :
    (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) t')⁻¹ *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inr p)
          (KPTameCompact.unitInclusion F p u ^ 6) *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) t ∈
      (KPGoodCompactSplitting.kStar F ζ hζ p hp).range := by
  set a : (KPTameCompact.K F p)ˣ := KPTameCompact.unitInclusion F p u ^ 6 with ha

  obtain ⟨s, hs⟩ : ∃ s : KPTameCompact.O F p,
      (s : KPTameCompact.K F p) = t' - (a : KPTameCompact.K F p) * t :=
    ⟨⟨_, ht⟩, rfl⟩

  have hsplit : t' = (a : KPTameCompact.K F p) * t + (s : KPTameCompact.K F p) := by
    rw [hs]; ring
  have hNt' : KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) t' =
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) ((a : KPTameCompact.K F p) * t) *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) (s : KPTameCompact.K F p) := by
    rw [hsplit, KPStandardLocalRootLifts.N_add]

  have hNnegs : KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) (-(s : KPTameCompact.K F p)) =
      (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) (s : KPTameCompact.K F p))⁻¹ := by
    have h := KPStandardLocalRootLifts.N_add F ζ hζ (Sum.inr p)
      (-(s : KPTameCompact.K F p)) (s : KPTameCompact.K F p)
    rw [neg_add_cancel, KPStandardLocalRootLifts.N_zero] at h
    exact eq_inv_of_mul_eq_one_left h.symm

  have hAN : KPStandardLocalRootLifts.A F ζ hζ (Sum.inr p) a *
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) t =
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) ((a : KPTameCompact.K F p) * t) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inr p) a := by
    have h := KPCorrectedBruhatLifts.upper_diagonal F ζ hζ (Sum.inr p)
      ((a : KPTameCompact.K F p) * t) a
    rw [mul_div_cancel_left₀ _ a.ne_zero] at h
    exact h.symm

  have hmain : (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) t')⁻¹ *
      KPStandardLocalRootLifts.A F ζ hζ (Sum.inr p) a *
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) t =
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) (-(s : KPTameCompact.K F p)) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inr p) a := by
    rw [hNt', mul_inv_rev, ← hNnegs]
    simp only [mul_assoc]
    rw [hAN]
    group

  have hN : KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p) (-(s : KPTameCompact.K F p)) =
      KPGoodCompactSplitting.kStar F ζ hζ p hp (KPStandardLocalRootLifts.integralN F p (-s)) := by
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr p)
      ((-s : KPTameCompact.O F p) : KPTameCompact.K F p) = _
    rw [KPStandardLocalRootLifts.N_eq_compact F ζ hζ p hp (-s)]
    rfl
  have hA : KPStandardLocalRootLifts.A F ζ hζ (Sum.inr p) a =
      KPGoodCompactSplitting.kStar F ζ hζ p hp (KPStandardLocalRootLifts.integralA F p (u ^ 6)) := by
    rw [ha, ← map_pow, KPStandardLocalRootLifts.A_eq_compact F ζ hζ p hp (u ^ 6)]
    rfl
  rw [hmain, hN, hA, ← map_mul]
  exact ⟨KPStandardLocalRootLifts.integralN F p (-s) * KPStandardLocalRootLifts.integralA F p (u ^ 6), rfl⟩

end DedekindZetaZeroFree.ThetaForwardQuotientMeasurability.MatrixConstruction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Iwasawa.IntegralCompactSubgroup
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP
set_option linter.style.haveILetI false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
def integralRawCompact (q : HeightOneSpectrum (𝓞 F)) :
 Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
 (KPTameCompact.inclusion F q).range.comap (KPLocalCover.projection F ζ hζ (Sum.inr q))
theorem finiteCompact_le_integralRawCompact (q : HeightOneSpectrum (𝓞 F)) :
 KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q ≤ integralRawCompact F ζ hζ q := by
 intro r hr
 rw [KPAdelicCoverRestrictedProduct.finiteCompact] at hr
 split_ifs at hr with hb
 · obtain ⟨g,rfl⟩ := hr
   obtain ⟨k,hk,hkg⟩ := g.property
   exact ⟨k,hkg⟩
 · obtain ⟨k,rfl⟩ := hr
   exact ⟨k,rfl⟩
open _root_.DedekindZetaZeroFree.KPRankOneCartanGeometry renaming finite_kernel_proper → finite_kernel_proper
local instance rawTopology (q : HeightOneSpectrum (𝓞 F)) :
 TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
 KPAdelicCoverRestrictedProduct.localTopology F ζ hζ (Sum.inr q)
theorem integralRawCompact_compact_open (q : HeightOneSpectrum (𝓞 F)) :
 IsCompact (integralRawCompact F ζ hζ q : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) ∧ IsOpen (integralRawCompact F ζ hζ q : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) := by
 have ht := KPCubicCoverConstruction.local_topological_cover F ζ hζ (Sum.inr q)
 letI := ht.1
 letI := ht.2.2.1
 letI : ValuativeRel (KPTameCompact.K F q) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
 letI : IsNonarchimedeanLocalField (KPTameCompact.K F q) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
 letI : CompactSpace (KPTameCompact.O F q) := inferInstance
 letI : CompactSpace (Matrix (Fin 2) (Fin 2) (KPTameCompact.O F q)) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → KPTameCompact.O F q))
 letI : CompactSpace (KPTameCompact.K0 F q) := inferInstance
 have hi : Topology.IsOpenEmbedding (KPTameCompact.O F q).subtype :=
  (ValuativeRel.valuation (KPTameCompact.K F q)).isOpen_integer.isOpenEmbedding_subtypeVal
 have hc : Continuous (KPTameCompact.inclusion F q) := hi.continuous.generalLinearGroup_map
 have ho : IsOpenMap (KPTameCompact.inclusion F q) := Units.isOpenMap_map hi.matrix_map.injective hi.matrix_map.isOpenMap
 have hKc : IsCompact (Set.range (KPTameCompact.inclusion F q)) := isCompact_range hc
 have hKo : IsOpen (Set.range (KPTameCompact.inclusion F q)) := by
  rw [← Set.image_univ]; exact ho _ isOpen_univ
 have hf (y : KPLocalCover.LocalGL2 F (Sum.inr q)) :
  (KPLocalCover.projection F ζ hζ (Sum.inr q) ⁻¹' {y}).Finite := by
  change Set.Finite {r : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) | KPLocalCover.projection F ζ hζ (Sum.inr q) r = y}
  haveI := Nat.finite_of_card_ne_zero (ht.2.2.2.2.2 y ▸ (by decide : (3 : ℕ) ≠ 0))
  exact Set.toFinite _
 have hp := finite_kernel_proper (KPLocalCover.projection F ζ hζ (Sum.inr q)) ht.2.2.2.1
  (fun y => ⟨⟨y,1⟩,rfl⟩) hf
 exact ⟨hp.isCompact_preimage hKc,hKo.preimage ht.2.2.2.1.continuous⟩

end DedekindZetaZeroFree.PrincipalOfKP

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalOfKP
set_option linter.style.haveILetI false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open _root_.DedekindZetaZeroFree.KPRankOneCartanGeometry renaming finite_kernel_proper → finite_kernel_proper

local instance baseGroup (q : HeightOneSpectrum (𝓞 F)) : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr q)) :=
 @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))
  (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q))
local instance scalarNormal (q : HeightOneSpectrum (𝓞 F)) : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
 KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
theorem integralRawCompact_projection (q : HeightOneSpectrum (𝓞 F)) :
 (integralRawCompact F ζ hζ q).map (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) =
 KPRankOneCartanGeometry.coveredK0 F ζ hζ q := by
 apply le_antisymm
 · rintro g ⟨r,hr,rfl⟩
   obtain ⟨k,hk⟩ := hr
   exact ⟨k, congrArg (KPPGLLocalCover.baseQuotient F (Sum.inr q)) hk⟩
 · intro g hg
   obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inr q)) g
   obtain ⟨k,hk⟩ := hg
   change KPPGLLocalCover.baseQuotient F (Sum.inr q) (KPTameCompact.inclusion F q k) =
    KPPGLLocalCover.baseQuotient F (Sum.inr q) r.g at hk
   change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _ at hk
   obtain ⟨z,⟨u,rfl⟩,hu⟩ := (QuotientGroup.mk'_eq_mk' _).mp hk
   let r' := r * (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) u)⁻¹
   refine ⟨r',?_,?_⟩
   · refine ⟨k,?_⟩
     change KPTameCompact.inclusion F q k = KPLocalCover.projection F ζ hζ (Sum.inr q) r'
     dsimp only [r']
     rw [map_mul,map_inv,KPScalarSplitCentral.projection_scalarHom]
     change KPTameCompact.inclusion F q k = r.g * (KPScalarSplitCentral.scalarMatrix F (Sum.inr q) u)⁻¹
     rw [← hu]
     simp
   · dsimp only [r']
     rw [map_mul,map_inv]
     have hs : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) u) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
     rw [hs,inv_one,mul_one]
     rfl
end DedekindZetaZeroFree.PrincipalOfKP

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.AdelicCovers.CofinalNormalLevels
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPSmoothCofinalNormalLevels

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def finiteSubgroup : Subgroup (KPCubicCoverConstruction.AdelicGL2Cover F ζ hζ) :=
  ⨅ w : InfinitePlace F,
    ((KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)).comp
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ)).ker

abbrev FiniteGL2Cover := ↥(finiteSubgroup F ζ hζ)

open Filter Set
open scoped Topology

private theorem countable_nhds_local {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) (x : X) : (𝓝 x).IsCountablyGenerated := by
  obtain ⟨U, hU, he⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hf x
  letI : FirstCountableTopology U := he.isEmbedding.firstCountableTopology
  let xU : U := ⟨x, mem_of_mem_nhds hU⟩
  have hm : map (Subtype.val : U → X) (𝓝 xU) = 𝓝 x := by
    rw [Topology.IsEmbedding.subtypeVal.map_nhds_eq, Subtype.range_val]
    exact nhdsWithin_eq_nhds.mpr hU
  rw [← hm]
  infer_instance

theorem adelicGL2Cover_firstCountableTopology :
    FirstCountableTopology (KPCubicCoverConstruction.AdelicGL2Cover F ζ hζ) := by
  let M := Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)
  letI : FirstCountableTopology M :=
    inferInstanceAs (FirstCountableTopology
      (Fin 2 → Fin 2 → KPAdelicCoverRestrictedProduct.Adeles F))
  letI : FirstCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.firstCountableTopology
  letI : FirstCountableTopology (KPAdelicCoverRestrictedProduct.AdelicGL2 F) :=
    Units.isEmbedding_embedProduct.firstCountableTopology
  exact ⟨countable_nhds_local
    (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.2⟩

instance finiteGL2Cover_firstCountableTopology :
    FirstCountableTopology (FiniteGL2Cover F ζ hζ) := by
  letI := adelicGL2Cover_firstCountableTopology F ζ hζ
  exact Topology.IsEmbedding.subtypeVal.firstCountableTopology

structure NormalCofinalLevels where
  U₀ : CompactOpenLevel (FiniteGL2Cover F ζ hζ)
  level : ℕ → CompactOpenLevel (FiniteGL2Cover F ζ hζ)
  level_zero : level 0 = U₀
  contained : ∀ n,
    (level n).toOpenSubgroup.toSubgroup ≤ U₀.toOpenSubgroup.toSubgroup
  decreasing : Antitone (fun n => (level n).toOpenSubgroup.toSubgroup)
  normal : ∀ n,
    ((level n).toOpenSubgroup.toSubgroup.subgroupOf
      U₀.toOpenSubgroup.toSubgroup).Normal
  finite_quotient : ∀ n,
    Finite (U₀.toOpenSubgroup.toSubgroup ⧸
      (level n).toOpenSubgroup.toSubgroup.subgroupOf U₀.toOpenSubgroup.toSubgroup)
  cofinal : ∀ U : CompactOpenLevel (FiniteGL2Cover F ζ hζ),
    ∃ n, (level n).toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup
  compact_conjugation : ∀ S : Set (FiniteGL2Cover F ζ hζ), IsCompact S →
    ∀ n, ∃ m, ∀ g ∈ S, ∀ u ∈ (level m).toOpenSubgroup,
      g⁻¹ * u * g ∈ (level n).toOpenSubgroup

section NormalCoreHelpers

open Filter Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem compact_conjugation_nhds (S : Set G) (hS : IsCompact S)
    (U : OpenSubgroup G) :
    ∃ W ∈ 𝓝 (1 : G), ∀ g ∈ S, ∀ u ∈ W, g⁻¹ * u * g ∈ U := by
  have h : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ S, g⁻¹ * u * g ∈ U := by
    apply hS.eventually_forall_of_forall_eventually
    intro g hg
    have hc : Continuous (fun p : G × G => p.2⁻¹ * p.1 * p.2) :=
      (continuous_snd.inv.mul continuous_fst).mul continuous_snd
    have hu : g⁻¹ * (1 : G) * g ∈ U := by simp
    exact hc.continuousAt.eventually (U.isOpen.mem_nhds hu)
  exact ⟨{u | ∀ g ∈ S, g⁻¹ * u * g ∈ U}, h, by tauto⟩

end NormalCoreHelpers

section CountableBasisHelpers
open Filter Set
open scoped Topology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end CountableBasisHelpers

section ActualFiniteTopology
open Filter Set Topology
open scoped Topology

end ActualFiniteTopology

section ActualCompactOpenBasis
open Filter Set Topology
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end ActualCompactOpenBasis

def pglMatrixEval (v : KPHilbert.Place F) :
    KPAdelicCoverRestrictedProduct.AdelicPGL2 F →* KPPGLLocalCover.LocalPGL2 F v :=
  QuotientGroup.lift (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    ((KPPGLLocalCover.baseQuotient F v).comp
      (KPAdelicCoverRestrictedProduct.matrixEval F v)) (by
    rintro x ⟨z, rfl⟩
    change KPPGLLocalCover.baseQuotient F v
      (Matrix.GeneralLinearGroup.map (KPAdelicCoverRestrictedProduct.adeleEval F v)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) = 1
    rw [Matrix.GeneralLinearGroup.map_scalar]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩)

def localPGLKernel (v : KPHilbert.Place F) :
    Subgroup (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ) :=
  ((pglMatrixEval F v).comp
    (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)).ker

def finitePGLSubgroup : Subgroup (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ) :=
  ⨅ w : InfinitePlace F, localPGLKernel F ζ hζ (Sum.inl w)

abbrev FinitePGL2Cover := ↥(finitePGLSubgroup F ζ hζ)

theorem adelicPGL2Cover_firstCountableTopology :
    FirstCountableTopology (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ) := by
  letI := adelicGL2Cover_firstCountableTopology F ζ hζ
  letI : IsTopologicalGroup (KPCubicCoverConstruction.AdelicGL2Cover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_topological_cover F ζ hζ).2.2.1
  exact inferInstanceAs (FirstCountableTopology
    (KPAdelicCoverRestrictedProduct.CubicGL2Adelic F ζ hζ ⧸
      KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ))

instance finitePGL2Cover_firstCountableTopology :
    FirstCountableTopology (FinitePGL2Cover F ζ hζ) := by
  letI := adelicPGL2Cover_firstCountableTopology F ζ hζ
  exact Topology.IsEmbedding.subtypeVal.firstCountableTopology

structure NormalCofinalPGLLevels where
  U₀ : CompactOpenLevel (FinitePGL2Cover F ζ hζ)
  level : ℕ → CompactOpenLevel (FinitePGL2Cover F ζ hζ)
  level_zero : level 0 = U₀
  contained : ∀ n,
    (level n).toOpenSubgroup.toSubgroup ≤ U₀.toOpenSubgroup.toSubgroup
  decreasing : Antitone (fun n => (level n).toOpenSubgroup.toSubgroup)
  normal : ∀ n,
    ((level n).toOpenSubgroup.toSubgroup.subgroupOf
      U₀.toOpenSubgroup.toSubgroup).Normal
  finite_quotient : ∀ n,
    Finite (U₀.toOpenSubgroup.toSubgroup ⧸
      (level n).toOpenSubgroup.toSubgroup.subgroupOf U₀.toOpenSubgroup.toSubgroup)
  cofinal : ∀ U : CompactOpenLevel (FinitePGL2Cover F ζ hζ),
    ∃ n, (level n).toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup
  compact_conjugation : ∀ S : Set (FinitePGL2Cover F ζ hζ), IsCompact S →
    ∀ n, ∃ m, ∀ g ∈ S, ∀ u ∈ (level m).toOpenSubgroup,
      g⁻¹ * u * g ∈ (level n).toOpenSubgroup

end
end DedekindZetaZeroFree.KPSmoothCofinalNormalLevels

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CubicIdeleQuotientCompactness
section








namespace DedekindZetaZeroFree.KPCubicIdele

noncomputable section
open scoped NumberField NNReal IsMulCommutative

abbrev Ideles (F : Type) [Field F] [NumberField F] :=
  NumberField.IdeleGroup (𝓞 F) F

def cubes (F : Type) [Field F] [NumberField F] : Subgroup (Ideles F) :=
  (powMonoidHom (α := Ideles F) 3).range

def rationalCubes (F : Type) [Field F] [NumberField F] : Subgroup (Ideles F) :=
  NumberField.IdeleGroup.principalSubgroup (𝓞 F) F ⊔ cubes F

abbrev CubicClasses (F : Type) [Field F] [NumberField F] :=
  Ideles F ⧸ rationalCubes F

theorem mem_rationalCubes_iff (F : Type) [Field F] [NumberField F]
    (x : Ideles F) :
    x ∈ rationalCubes F ↔ ∃ (r : Fˣ) (a : Ideles F),
      x = NumberField.IdeleGroup.unitEmbedding (𝓞 F) F r * a ^ 3 := by
  rw [rationalCubes, Subgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨a, rfl⟩ := hz
    exact ⟨r, a, rfl⟩
  · rintro ⟨r, a, rfl⟩
    exact ⟨_, ⟨r, rfl⟩, a ^ 3, ⟨a, rfl⟩, rfl⟩

private theorem positive_cube (r : ℝ≥0ˣ) : ∃ s : ℝ≥0ˣ, s ^ 3 = r := by
  let s := Units.map (NNReal.rpowMonoidHom (3 : ℝ)⁻¹) r
  refine ⟨s, ?_⟩
  apply Units.ext
  exact NNReal.rpow_inv_natCast_pow (r : ℝ≥0) (by norm_num : (3 : ℕ) ≠ 0)

 def classToCubic (F : Type) [Field F] [NumberField F] :
    IdeleClassGroup F →* CubicClasses F :=
  (QuotientGroup.map (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
    (rationalCubes F) (MonoidHom.id _) le_sup_left).comp
    (IdeleGroup.ideleClassGroupEquivMathlib F).toMonoidHom

private theorem classToCubic_continuous (F : Type) [Field F] [NumberField F] :
    Continuous (classToCubic F) := by
  apply Continuous.comp _ (IdeleGroup.continuous_ideleClassGroupEquivMathlib F)
  exact (QuotientGroup.isQuotientMap_mk
    (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
    QuotientGroup.continuous_mk

private theorem classToCubic_mk (F : Type) [Field F] [NumberField F]
    (a : IdeleGroup F) :
    classToCubic F (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a) =
      QuotientGroup.mk' (rationalCubes F) (IdeleGroup.equivAdeleRingUnits a) := rfl

private theorem classToCubic_section (F : Type) [Field F] [NumberField F]
    (r : ℝ≥0ˣ) : classToCubic F (ideleClassPositiveArchimedeanSection F r) = 1 := by
  obtain ⟨s, rfl⟩ := positive_cube r
  rw [map_pow, map_pow]
  change QuotientGroup.mk' (rationalCubes F)
    (IdeleGroup.equivAdeleRingUnits (IdeleGroup.positiveArchimedeanSection F s)) ^ 3 = 1
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact (le_sup_right : cubes F ≤ rationalCubes F) ⟨_, rfl⟩

private theorem cubic_compact (F : Type) [Field F] [NumberField F] :
    CompactSpace (CubicClasses F) := by
  let f : IdeleClassGroup.normOneSubgroup (K := F) → CubicClasses F :=
    fun c => classToCubic F c
  have hc : Continuous f := (classToCubic_continuous F).comp continuous_subtype_val
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (rationalCubes F) z
    let a := (IdeleGroup.equivAdeleRingUnits (K := F)).symm x
    refine ⟨ideleClassNormOneCorrection F a, ?_⟩
    have h := congrArg (classToCubic F)
      (ideleClass_mk_eq_normOneCorrection_mul_positiveSection_inv F a)
    rw [map_mul, map_inv, classToCubic_section, inv_one] at h
    change _ = (classToCubic F) (ideleClassNormOneCorrection F a) *
      (1 : CubicClasses F) at h
    rw [mul_one (M := CubicClasses F)] at h
    simpa only [classToCubic_mk, a,
      (IdeleGroup.equivAdeleRingUnits (K := F)).apply_symm_apply] using h.symm
  exact hs.compactSpace hc

private theorem continuous_classNorm (F : Type) [Field F] [NumberField F] :
    Continuous (IdeleClassGroup.absoluteNorm (K := F)) := by
  have hfinite : Continuous (FiniteIdeleGroup.absoluteNorm (K := F)) := by
    apply continuous_of_continuousAt_one
    apply (continuousAt_const (y := (1 : ℝ≥0ˣ))).congr_of_eventuallyEq
    have ho : IsOpen (FiniteIdeleGroup.integralSubgroup (K := F) :
        Set (FiniteIdeleGroup F)) := by
      simpa only [Finset.coe_empty, FiniteIdeleGroup.supportedAt_empty] using
        (FiniteIdeleGroup.isOpen_supportedAt (K := F) ∅)
    filter_upwards [ho.mem_nhds (Subgroup.one_mem _)] with a ha
    exact IdeleGroup.finite_absoluteNorm_eq_one_of_integral a ha
  have hidele : Continuous (IdeleGroup.absoluteNorm (K := F)) :=
    (hfinite.comp continuous_snd).mul
      ((InfiniteIdeleGroup.continuous_archimedeanNorm.comp continuous_fst).inv)
  exact (QuotientGroup.isQuotientMap_mk
    (IdeleGroup.principalSubgroup F)).continuous_iff.mpr hidele

 def normProjection (F : Type) [Field F] [NumberField F] :
    IdeleClassGroup F →* IdeleClassGroup F :=
  MonoidHom.mk'
    (fun c => c * ideleClassPositiveArchimedeanSection F (IdeleClassGroup.absoluteNorm c))
    (fun x y => by
      simp only [map_mul]
      exact mul_mul_mul_comm (G := IdeleClassGroup F) _ _ _ _)

private theorem normProjection_mem (F : Type) [Field F] [NumberField F]
    (c : IdeleClassGroup F) : normProjection F c ∈ IdeleClassGroup.normOneSubgroup := by
  change IdeleClassGroup.absoluteNorm
    (c * ideleClassPositiveArchimedeanSection F (IdeleClassGroup.absoluteNorm c)) = 1
  rw [map_mul, ideleClassPositiveArchimedeanSection_absoluteNorm, mul_inv_cancel]

private theorem normProjection_continuous (F : Type) [Field F] [NumberField F] :
    Continuous (normProjection F) :=
  continuous_id.mul ((ideleClassPositiveArchimedeanSectionContinuous F).continuous.comp
    (continuous_classNorm F))

private theorem class_cubes_closed (F : Type) [Field F] [NumberField F] :
    IsClosed (Set.range (fun c : IdeleClassGroup F => c ^ 3)) := by
  let H := IdeleClassGroup.normOneSubgroup (K := F)
  let K : Set (IdeleClassGroup F) := (fun c : IdeleClassGroup F => c ^ 3) '' H
  have hK : IsClosed K :=
    ((IdeleClassGroup.normOneSubgroup_isCompact (K := F)).image (continuous_id.pow 3)).isClosed
  have heq : Set.range (fun c : IdeleClassGroup F => c ^ 3) =
      normProjection F ⁻¹' K := by
    ext c
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨normProjection F a, normProjection_mem F a, (map_pow _ _ _).symm⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨s, hs⟩ := positive_cube (IdeleClassGroup.absoluteNorm c)
      refine ⟨a * (ideleClassPositiveArchimedeanSection F s)⁻¹, ?_⟩
      change a ^ 3 = c * ideleClassPositiveArchimedeanSection F
        (IdeleClassGroup.absoluteNorm c) at h
      change (a * (ideleClassPositiveArchimedeanSection F s)⁻¹) ^ 3 = c
      rw [mul_pow (M := IdeleClassGroup F), inv_pow, ← map_pow, hs, h]
      exact mul_inv_cancel_right _ _
  rw [heq]
  exact hK.preimage (normProjection_continuous F)

theorem rationalCubes_isClosed (F : Type) [Field F] [NumberField F] :
    IsClosed (rationalCubes F : Set (Ideles F)) := by
  let e := IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
  have hclosed : IsClosed ((q ∘ e.symm) ⁻¹'
      Set.range (fun c : IdeleClassGroup F => c ^ 3)) :=
    (class_cubes_closed F).preimage (QuotientGroup.continuous_mk.comp e.symm.continuous)
  have heq : (rationalCubes F : Set (Ideles F)) =
      (q ∘ e.symm) ⁻¹' Set.range (fun c : IdeleClassGroup F => c ^ 3) := by
    ext x
    change x ∈ rationalCubes F ↔ ∃ c : IdeleClassGroup F, c ^ 3 = q (e.symm x)
    rw [mem_rationalCubes_iff]
    constructor
    · rintro ⟨r, a, rfl⟩
      refine ⟨q (e.symm a), ?_⟩
      change q (e.symm a) ^ 3 = q (e.symm
        (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F r * a ^ 3))
      rw [map_mul, map_pow, map_mul, map_pow]
      have hr : q (e.symm (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F r)) = 1 := by
        apply (QuotientGroup.eq_one_iff _).mpr
        exact ⟨r, rfl⟩
      rw [hr, one_mul (M := IdeleClassGroup F)]
    · rintro ⟨c, hc⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup F) c
      have hd : e.symm x / a ^ 3 ∈ IdeleGroup.principalSubgroup F := by
        apply QuotientGroup.eq_iff_div_mem.mp
        change q (e.symm x) = q (a ^ 3)
        rw [map_pow]
        exact hc.symm
      obtain ⟨r, hr⟩ := hd
      refine ⟨r, e a, ?_⟩
      have hid : e.symm x = IdeleGroup.principalIdele F r * a ^ 3 := by
        rw [hr]
        exact (div_mul_cancel _ _).symm
      have hx := congrArg e hid
      rw [map_mul, map_pow, e.apply_symm_apply] at hx
      change x = IdeleGroup.equivAdeleRingUnits (IdeleGroup.principalIdele F r) *
        e a ^ 3 at hx
      rw [IdeleGroup.equivAdeleRingUnits_principalIdele] at hx
      exact hx
  rw [heq]
  exact hclosed

theorem cubicClasses_compact_hausdorff (F : Type) [Field F] [NumberField F] :
    CompactSpace (CubicClasses F) ∧ T2Space (CubicClasses F) ∧
      IsTopologicalGroup (CubicClasses F) := by

  haveI : IsClosed (rationalCubes F : Set (Ideles F)) := rationalCubes_isClosed F
  refine ⟨?_, inferInstance, inferInstance⟩
  exact cubic_compact F

theorem coveringTorus_quotient_compact (F : Type) [Field F] [NumberField F]
    (E : Type*) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* Ideles F) (hπ : Continuous π) (hopen : IsOpenMap π)
    (hsurj : Function.Surjective π) (R : Subgroup E) [R.Normal]
    (hkernel : π.ker ≤ R)
    (hrational : NumberField.IdeleGroup.principalSubgroup (𝓞 F) F ≤ R.map π)
    (hcubes : cubes F ≤ R.map π) :
    CompactSpace (E ⧸ R) := by

  have hN : rationalCubes F ≤ R.map π := sup_le hrational hcubes
  let Mq : Subgroup (Ideles F) := R.map π

  haveI hcubic : CompactSpace (CubicClasses F) := (cubicClasses_compact_hausdorff F).1
  haveI hMcompact : CompactSpace (Ideles F ⧸ Mq) := by
    have hsurj_id : Function.Surjective
        (⇑(QuotientGroup.mk' Mq) ∘ ⇑(MonoidHom.id (Ideles F))) :=
      Function.Surjective.comp (QuotientGroup.mk'_surjective Mq) Function.surjective_id
    set g : Ideles F ⧸ rationalCubes F →* Ideles F ⧸ Mq :=
      QuotientGroup.map (rationalCubes F) Mq (MonoidHom.id (Ideles F)) hN with hg
    have hcont : Continuous g := by
      refine (QuotientGroup.isOpenQuotientMap_mk (G := Ideles F)
        (N := rationalCubes F)).continuous_comp_iff.mp ?_
      have h1 : (⇑g ∘ QuotientGroup.mk) =
          ⇑((QuotientGroup.mk' Mq).comp (MonoidHom.id (Ideles F))) := by
        funext x
        rw [hg]
        exact QuotientGroup.map_mk (N := rationalCubes F) Mq (MonoidHom.id (Ideles F)) hN x
      rw [h1]
      exact QuotientGroup.continuous_mk.comp continuous_id
    have hsurjg : Function.Surjective g :=
      QuotientGroup.map_surjective_of_surjective (N := rationalCubes F) Mq
        (MonoidHom.id (Ideles F)) hsurj_id hN
    rw [← isCompact_univ_iff]
    have h2 := isCompact_univ.image hcont
    rwa [Set.image_univ, Set.range_eq_univ.mpr hsurjg] at h2

  let fq : E →* Ideles F ⧸ Mq := (QuotientGroup.mk' Mq).comp π
  have hfker : R ≤ fq.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    exact (QuotientGroup.eq_one_iff (π x)).mpr (Subgroup.mem_map_of_mem π hx)
  let φ : E ⧸ R →* Ideles F ⧸ Mq := QuotientGroup.lift R fq hfker
  have hφsurj : Function.Surjective ⇑φ :=
    QuotientGroup.lift_surjective_of_surjective (N := R) fq (by
      have h : Function.Surjective (⇑(QuotientGroup.mk' Mq) ∘ ⇑π) :=
        Function.Surjective.comp (QuotientGroup.mk'_surjective Mq) hsurj
      exact h) hfker
  have hφinj : Function.Injective ⇑φ := by
    rw [QuotientGroup.injective_lift_iff (N := R) fq hfker]
    refine le_antisymm hfker ?_
    intro x hx
    have hxM : π x ∈ Mq := by
      have h1 : fq x = 1 := MonoidHom.mem_ker.mp hx
      simpa [fq, MonoidHom.comp_apply, QuotientGroup.coe_mk'] using
        (QuotientGroup.eq_one_iff (π x)).mp h1
    obtain ⟨r, hr, hπr⟩ := Subgroup.mem_map.mp hxM
    have hmem : x * r⁻¹ ∈ π.ker := by
      simp only [MonoidHom.mem_ker, map_mul, map_inv, hπr, mul_inv_cancel]
    have hxR : x * r⁻¹ ∈ R := hkernel hmem
    have hx' : x = (x * r⁻¹) * r := by group
    rw [hx']
    exact R.mul_mem hxR hr
  have hφcont : Continuous ⇑φ := by
    refine (QuotientGroup.isOpenQuotientMap_mk (G := E) (N := R)).continuous_comp_iff.mp ?_
    have h1 : (⇑φ ∘ QuotientGroup.mk) = ⇑fq := by
      funext x
      exact QuotientGroup.lift_mk (N := R) (φ := fq) hfker x
    rw [h1]
    exact QuotientGroup.continuous_mk.comp hπ
  have hopenmap : IsOpenMap ⇑φ := by
    refine (QuotientGroup.isOpenQuotientMap_mk (G := E) (N := R)).isOpenMap_iff.mpr ?_
    have h1 : (⇑φ ∘ QuotientGroup.mk) = ⇑fq := by
      funext x
      exact QuotientGroup.lift_mk (N := R) (φ := fq) hfker x
    rw [h1]
    exact (QuotientGroup.isOpenMap_coe (G := Ideles F) (N := Mq)).comp hopen
  let e : E ⧸ R ≃ Ideles F ⧸ Mq := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩
  have homeo : E ⧸ R ≃ₜ Ideles F ⧸ Mq :=
    e.toHomeomorphOfContinuousOpen hφcont hopenmap
  exact Homeomorph.compactSpace homeo.symm

end
end DedekindZetaZeroFree.KPCubicIdele

end
