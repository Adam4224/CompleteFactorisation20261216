-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0053
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerLocalization.Denominator
section






open scoped NumberField Classical WithZero nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SIntegerLocalization
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem exists_denominator (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ t : 𝓞 F, Ideal.span {t} = (∏ v ∈ S, v.asIdeal) ^ classNumber F := by
  have hg (v : S) : ∃ t : 𝓞 F,
      Ideal.span {t} = v.val.asIdeal ^ classNumber F := by
    letI := SUnitGroup.primeIdealPower_classNumber_isPrincipal (K := F) S v
    exact ⟨Submodule.IsPrincipal.generator _, Ideal.span_singleton_generator _⟩
  choose g hspan using hg
  refine ⟨∏ v : S, g v, ?_⟩
  rw [← Finset.prod_pow]
  rw [← Finset.prod_coe_sort (s := S) (f := fun v => v.asIdeal ^ classNumber F)]
  simp_rw [← hspan]
  classical
  let f : (𝓞 F) →* Ideal (𝓞 F) :=
    { toFun := fun x => Ideal.span {x}
      map_one' := by simp
      map_mul' := fun x y => (Ideal.span_singleton_mul_span_singleton x y).symm }
  exact map_prod f _ _

def denominator (S : Finset (HeightOneSpectrum (𝓞 F))) : 𝓞 F :=
  (exists_denominator S).choose

theorem span_denominator (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Ideal.span {denominator S} = (∏ v ∈ S, v.asIdeal) ^ classNumber F :=
  (exists_denominator S).choose_spec

theorem denominator_ne_zero (S : Finset (HeightOneSpectrum (𝓞 F))) :
    denominator S ≠ 0 := by
  apply Ideal.span_singleton_eq_bot.not.mp
  rw [span_denominator]
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ => v.ne_bot)

theorem denominator_mem_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) : denominator S ∈ v.asIdeal ↔ v ∈ S := by
  rw [← Ideal.span_singleton_le_iff_mem, span_denominator,
    v.isPrime.pow_le_iff (classNumber_pos F).ne', v.isPrime.prod_le]
  constructor
  · rintro ⟨w, hw, hle⟩
    have heq := w.isMaximal.eq_of_le v.isPrime.ne_top hle
    have : w = v := HeightOneSpectrum.ext heq
    exact this ▸ hw
  · intro hv
    exact ⟨v, hv, le_rfl⟩

theorem valuation_denominator_eq_one (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    v.valuation F (algebraMap (𝓞 F) F (denominator S)) = 1 := by
  exact v.valuation_eq_one_iff_notMem.mpr (fun h => hv ((denominator_mem_iff S v).mp h))

theorem valuation_denominator_lt_one (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ S) :
    v.valuation F (algebraMap (𝓞 F) F (denominator S)) < 1 := by
  exact (v.valuation_lt_one_iff_mem (K := F) _).mpr ((denominator_mem_iff S v).mpr hv)

end
end DedekindZetaZeroFree.SIntegerLocalization

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerLocalization.LocalizationAway
section







open scoped NumberField Classical WithZero nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SIntegerLocalization
noncomputable section
variable {F : Type} [Field F] [NumberField F]

private theorem exists_pow_mul_le_one (a b : ℤᵐ⁰) (ha : a < 1) (hb : b ≠ 0) :
    ∃ n : ℕ, a ^ n * b ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ha (Units.mk0 b⁻¹ (inv_ne_zero hb))
  exact ⟨n, (lt_of_lt_of_eq (mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr hb))
    (inv_mul_cancel₀ hb)).le⟩

theorem exists_denominator_power (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : (S : Set (HeightOneSpectrum (𝓞 F))).integer F) :
    ∃ n : ℕ, ∃ a : 𝓞 F,
      algebraMap (𝓞 F) F a = (algebraMap (𝓞 F) F (denominator S)) ^ n * (x : F) := by
  by_cases hx : (x : F) = 0
  · exact ⟨0, 0, by simp [hx]⟩
  have hn (v : S) : ∃ n : ℕ,
      (v.val.valuation F (algebraMap (𝓞 F) F (denominator S))) ^ n *
        v.val.valuation F (x : F) ≤ 1 :=
    exists_pow_mul_le_one _ _ (valuation_denominator_lt_one S v.val v.property)
      ((Valuation.ne_zero_iff _).mpr hx)
  choose n hn using hn
  let N := ∑ v : S, n v
  have hval (v : HeightOneSpectrum (𝓞 F)) :
      v.valuation F ((algebraMap (𝓞 F) F (denominator S)) ^ N * (x : F)) ≤ 1 := by
    rw [map_mul, map_pow]
    by_cases hv : v ∈ S
    · have hnN : n ⟨v, hv⟩ ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hp : (v.valuation F (algebraMap (𝓞 F) F (denominator S))) ^ N ≤
          (v.valuation F (algebraMap (𝓞 F) F (denominator S))) ^ n ⟨v, hv⟩ :=
        pow_le_pow_of_le_one (zero_le : 0 ≤ v.valuation F (algebraMap (𝓞 F) F (denominator S)))
          (v.valuation_le_one (denominator S)) hnN
      exact (mul_le_mul_of_nonneg_right hp
        (zero_le : 0 ≤ v.valuation F (x : F))).trans (hn ⟨v, hv⟩)
    · rw [valuation_denominator_eq_one S v hv, one_pow, one_mul]
      exact x.property v hv
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F _ hval
  exact ⟨N, a, ha⟩

theorem isLocalization_away (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsLocalization.Away (denominator S)
      ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) := by
  change IsLocalization (Submonoid.powers (denominator S)) _
  rw [isLocalization_iff]
  constructor
  · intro y
    obtain ⟨n, hn⟩ := y.property
    change IsUnit (algebraMap (𝓞 F) _ (y : 𝓞 F))
    rw [← hn, map_pow]
    let t := denominator S
    let ti : (S : Set (HeightOneSpectrum (𝓞 F))).integer F :=
      ⟨(algebraMap (𝓞 F) F t)⁻¹, fun v hv => by
        rw [map_inv₀, valuation_denominator_eq_one S v hv, inv_one]⟩
    have hunit : IsUnit (algebraMap (𝓞 F)
        ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) t) := by
      apply isUnit_iff_exists_inv.mpr
      exact ⟨ti, Subtype.ext (mul_inv_cancel₀
        ((IsFractionRing.injective (𝓞 F) F).ne (denominator_ne_zero S)))⟩
    simpa using hunit.pow n
  constructor
  · intro x
    obtain ⟨n, a, ha⟩ := exists_denominator_power S x
    refine ⟨(a, ⟨denominator S ^ n, ⟨n, rfl⟩⟩), ?_⟩
    apply Subtype.ext
    simpa [map_pow, mul_comm] using ha.symm
  · intro x y h
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul]
    apply IsFractionRing.injective (𝓞 F) F
    exact congrArg (fun r : (S : Set (HeightOneSpectrum (𝓞 F))).integer F => (r : F)) h

end
end DedekindZetaZeroFree.SIntegerLocalization

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerLocalization.IdealCorrespondence
section







open scoped NumberField Classical WithZero nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SIntegerLocalization
noncomputable section
variable {F : Type} [Field F] [NumberField F]

private theorem mem_of_mul_mem_of_sup_span_eq_top (I : Ideal (𝓞 F))
    (t x : 𝓞 F) (hc : I ⊔ Ideal.span {t} = ⊤) (hx : t * x ∈ I) : x ∈ I := by
  have h1 : (1 : 𝓞 F) ∈ I ⊔ Ideal.span {t} := by rw [hc]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hmem := I.add_mem (I.mul_mem_right x ha) (I.mul_mem_left c hx)
  have heq : a * x + c * (t * x) = x := by
    calc
      a * x + c * (t * x) = (a + t * c) * x := by ring
      _ = x := by rw [hab, one_mul]
  exact heq ▸ hmem

theorem under_map_exterior (S : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Ideal (𝓞 F)) (hI : I ⊔ (∏ v ∈ S, v.asIdeal) = ⊤) :
    (Ideal.map (algebraMap (𝓞 F) ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) I).under (𝓞 F) = I := by
  letI := isLocalization_away S
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  change algebraMap (𝓞 F) _ x ∈ Ideal.map (algebraMap (𝓞 F) _) I at hx
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (denominator S))] at hx
  obtain ⟨m, ⟨n, rfl⟩, hm⟩ := hx
  apply mem_of_mul_mem_of_sup_span_eq_top I _ x _ hm
  rw [← Ideal.span_singleton_pow, span_denominator, ← pow_mul]
  exact Ideal.sup_pow_eq_top hI

theorem under_ne_zero (S : Finset (HeightOneSpectrum (𝓞 F)))
    (J : Ideal ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) (hJ : J ≠ ⊥) :
    J.under (𝓞 F) ≠ ⊥ := by
  letI := isLocalization_away S
  intro h
  have hh := IsLocalization.map_under (Submonoid.powers (denominator S)) _ J
  rw [h, Ideal.map_bot] at hh
  exact hJ hh.symm

theorem under_exterior (S : Finset (HeightOneSpectrum (𝓞 F)))
    (J : Ideal ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)) (hJ : J ≠ ⊥) :
    J.under (𝓞 F) ⊔ (∏ v ∈ S, v.asIdeal) = ⊤ := by
  letI := isLocalization_away S
  let I := J.under (𝓞 F)
  letI : Finite ((𝓞 F) ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (under_ne_zero S J hJ)
  have hs (x : 𝓞 F) (hx : denominator S * x ∈ I) : x ∈ I := by
    change algebraMap (𝓞 F) _ x ∈ J
    change algebraMap (𝓞 F) _ (denominator S * x) ∈ J at hx
    rw [map_mul] at hx
    exact (J.unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit (denominator S))).mp hx
  have hu : IsUnit (Ideal.Quotient.mk I (denominator S)) := by
    apply IsRightRegular.isUnit_of_finite
    intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply hs
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_mul, map_sub, mul_sub, sub_eq_zero]
    simpa only [mul_comm] using h
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hmem : 1 - denominator S * a ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, map_mul, hb, sub_self]
  have htop : I ⊔ Ideal.span {denominator S} = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have ha : denominator S * a ∈ Ideal.span {denominator S} :=
      Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
    have := Submodule.add_mem_sup hmem ha
    simpa using this
  apply top_unique
  rw [← htop, span_denominator S]
  exact sup_le_sup_left (Ideal.pow_le_self (classNumber_pos F).ne') _

end
end DedekindZetaZeroFree.SIntegerLocalization

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Kummer.TwelfthRootsTotallyComplex
section






namespace DedekindZetaZeroFree

theorem primitive12_totallyComplex
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : NumberField.IsTotallyComplex F :=
  NumberField.nrRealPlaces_eq_zero_iff.mp
    (NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by norm_num) hζ)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.SecondCountability
section






namespace DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

theorem localField_secondCountable
    (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    SecondCountableTopology K := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
    haveI : ProperSpace K :=
      .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    infer_instance

end DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.PadicFractionalRepresentatives
section







noncomputable section
namespace DedekindZetaZeroFree.RationalPadicArithmetic
variable (p : Nat.Primes)
instance : Fact p.1.Prime := ⟨p.2⟩

lemma denominator_power (q : ℚ)
    (hq : q ∈ Subring.closure ({((p.1 : ℚ)⁻¹)} : Set ℚ)) :
    ∃ n : ℕ, ∃ a : ℤ, q * (p.1 : ℚ)^n = a := by
  induction hq using Subring.closure_induction with
  | mem q hq =>
    simp only [Set.mem_singleton_iff] at hq
    subst q
    exact ⟨1, 1, by simp [p.2.ne_zero]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨n, a, ha⟩ := ihx
    obtain ⟨m, b, hb⟩ := ihy
    refine ⟨n+m, a*(p.1:ℤ)^m + b*(p.1:ℤ)^n, ?_⟩
    push_cast
    rw [pow_add]
    calc
      (x+y) * ((p.1:ℚ)^n * (p.1:ℚ)^m) =
        (x*(p.1:ℚ)^n)*(p.1:ℚ)^m + (y*(p.1:ℚ)^m)*(p.1:ℚ)^n := by ring
      _ = _ := by rw [ha, hb]
  | neg x hx ih =>
    obtain ⟨n, a, ha⟩ := ih
    exact ⟨n, -a, by simpa using congrArg Neg.neg ha⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨n, a, ha⟩ := ihx
    obtain ⟨m, b, hb⟩ := ihy
    refine ⟨n+m, a*b, ?_⟩
    push_cast
    rw [pow_add]
    calc
      (x*y) * ((p.1:ℚ)^n * (p.1:ℚ)^m) = (x*(p.1:ℚ)^n)*(y*(p.1:ℚ)^m) := by ring
      _ = _ := by rw [ha, hb]

lemma integral_of_norm_le (q : ℚ)
    (hq : q ∈ Subring.closure ({((p.1 : ℚ)⁻¹)} : Set ℚ))
    (hn : ‖(q : ℚ_[p])‖ ≤ 1) : ∃ a : ℤ, q = a := by
  obtain ⟨n, a, ha⟩ := denominator_power p q hq
  have hcast : (q : ℚ_[p]) * (p.1 : ℚ_[p]) ^ n = (a : ℚ_[p]) := by exact_mod_cast ha
  have hn' : ‖(a : ℚ_[p])‖ ≤ (p.1 : ℝ)^(- (n : ℤ)) := by
    rw [← hcast, norm_mul, Padic.norm_p_pow]
    simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg ((p.1 : ℚ_[p])^n))
  obtain ⟨b, hb⟩ := (Padic.norm_int_le_pow_iff_dvd a n).mp hn'
  refine ⟨b, ?_⟩
  have hpr : (p.1 : ℚ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  apply (mul_right_cancel₀ hpr)
  rw [ha, hb]
  push_cast
  ring

lemma range_iff_norm (z : ℚ_[p]) :
    z ∈ Set.range (fun x : ℤ_[p] => (x : ℚ_[p])) ↔ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨x, rfl⟩; exact x.2
  · intro h; exact ⟨⟨z, h⟩, rfl⟩

lemma exists_representative (z : ℚ_[p]) :
    ∃ r : ℚ, r ∈ Subring.closure ({((p.1 : ℚ)⁻¹)} : Set ℚ) ∧
      0 ≤ r ∧ r < 1 ∧ ‖z - (r : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z‖ (show (1:ℝ) < p.1 by exact_mod_cast p.2.one_lt)
  have hpR : (0:ℝ) < p.1 := by exact_mod_cast p.2.pos
  have hpQ : (0:ℚ) < p.1 := by exact_mod_cast p.2.pos
  have hp0 : (p.1 : ℚ_[p])^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have hn' : ‖(p.1 : ℚ_[p])^n * z‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    exact (inv_mul_le_one₀ (by positivity)).mpr hn.le
  let x : ℤ_[p] := ⟨(p.1 : ℚ_[p])^n * z, hn'⟩
  let a : ℕ := x.appr n
  refine ⟨(a : ℚ) / (p.1 : ℚ)^n, ?_, by positivity, ?_, ?_⟩
  · rw [div_eq_mul_inv, ← inv_pow]
    exact Subring.mul_mem _ (natCast_mem _ a)
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) n)
  · apply (div_lt_one (by positivity)).mpr
    exact_mod_cast x.appr_lt n
  · obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp (x.appr_spec n)
    have he' : (p.1 : ℚ_[p])^n * (e : ℚ_[p]) =
        (p.1 : ℚ_[p])^n * z - (a : ℚ_[p]) := by
      have he'' := (congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) he).symm
      change (p.1 : ℚ_[p])^n * (e : ℚ_[p]) = (x : ℚ_[p]) - (a : ℚ_[p]) at he''
      exact he''
    have hz : z - (((a:ℚ) / (p.1:ℚ)^n : ℚ) : ℚ_[p]) = (e : ℚ_[p]) := by
      push_cast
      apply (mul_left_cancel₀ hp0)
      rw [mul_sub, mul_div_cancel₀ _ hp0, he']
    rw [hz]
    exact e.2

lemma unique_representative (z : ℚ_[p]) (r s : ℚ)
    (hr : r ∈ Subring.closure ({((p.1 : ℚ)⁻¹)} : Set ℚ) ∧
      0 ≤ r ∧ r < 1 ∧ ‖z - (r : ℚ_[p])‖ ≤ 1)
    (hs : s ∈ Subring.closure ({((p.1 : ℚ)⁻¹)} : Set ℚ) ∧
      0 ≤ s ∧ s < 1 ∧ ‖z - (s : ℚ_[p])‖ ≤ 1) : r = s := by
  have hn : ‖((r-s : ℚ) : ℚ_[p])‖ ≤ 1 := by
    have he : ((r-s : ℚ) : ℚ_[p]) = (z - (s : ℚ_[p])) - (z - (r : ℚ_[p])) := by push_cast; ring
    rw [he]
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le hs.2.2.2 (by rw [norm_neg]; exact hr.2.2.2))
  obtain ⟨a, ha⟩ := integral_of_norm_le p (r-s) (Subring.sub_mem _ hr.1 hs.1) hn
  have ha0 : (-1:ℤ) < a := by exact_mod_cast (show (-1:ℚ) < (a:ℚ) by rw [← ha]; linarith [hr.2.1, hs.2.2.1])
  have ha1 : a < (1:ℤ) := by exact_mod_cast (show (a:ℚ) < 1 by rw [← ha]; linarith [hr.2.2.1, hs.2.1])
  have : a = 0 := by omega
  rw [this, Int.cast_zero] at ha
  exact sub_eq_zero.mp ha
end DedekindZetaZeroFree.RationalPadicArithmetic

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.RationalPadicCharacter
section






noncomputable section

namespace DedekindZetaZeroFree

instance instFactPrimeRationalPadicCharacterNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

def rationalPInverted (p : Nat.Primes) : Subring ℚ :=
  Subring.closure ({((p.1 : ℚ)⁻¹)} : Set ℚ)

theorem existsUnique_padicFractionalPart (p : Nat.Primes) (z : ℚ_[p]) :
    ∃! r : ℚ, r ∈ rationalPInverted p ∧ (0 : ℚ) ≤ r ∧ r < 1 ∧
      z - (r : ℚ_[p]) ∈ Set.range (fun x : ℤ_[p] => (x : ℚ_[p])) := by
  obtain ⟨r, hr, hr0, hr1, hzr⟩ := RationalPadicArithmetic.exists_representative p z
  refine ⟨r, ⟨hr, hr0, hr1, (RationalPadicArithmetic.range_iff_norm p _).mpr hzr⟩, ?_⟩
  intro s hs
  exact RationalPadicArithmetic.unique_representative p z s r
    ⟨hs.1, hs.2.1, hs.2.2.1, (RationalPadicArithmetic.range_iff_norm p _).mp hs.2.2.2⟩
    ⟨hr, hr0, hr1, hzr⟩

def padicFractionalPart (p : Nat.Primes) (z : ℚ_[p]) : ℚ :=
  Classical.choose (existsUnique_padicFractionalPart p z)

theorem padicFractionalPart_spec (p : Nat.Primes) (z : ℚ_[p]) :
    padicFractionalPart p z ∈ rationalPInverted p ∧
      (0 : ℚ) ≤ padicFractionalPart p z ∧ padicFractionalPart p z < 1 ∧
      z - (padicFractionalPart p z : ℚ_[p]) ∈
        Set.range (fun x : ℤ_[p] => (x : ℚ_[p])) := by
  exact (Classical.choose_spec (existsUnique_padicFractionalPart p z)).1

lemma fractionalPart_zero (p : Nat.Primes) : padicFractionalPart p 0 = 0 := by
  symm
  apply (Classical.choose_spec (existsUnique_padicFractionalPart p 0)).2
  exact ⟨(rationalPInverted p).zero_mem, le_rfl, zero_lt_one, ⟨0, by simp⟩⟩

private lemma fractionalPart_integral_difference (p : Nat.Primes) (x y : ℚ_[p])
    (hxy : ‖x-y‖ ≤ 1) : padicFractionalPart p x = padicFractionalPart p y := by
  have hx := padicFractionalPart_spec p x
  have hy := padicFractionalPart_spec p y
  apply RationalPadicArithmetic.unique_representative p x
    (padicFractionalPart p x) (padicFractionalPart p y)
    ⟨hx.1, hx.2.1, hx.2.2.1, (RationalPadicArithmetic.range_iff_norm p _).mp hx.2.2.2⟩
    ⟨hy.1, hy.2.1, hy.2.2.1, ?_⟩
  have he : x - (padicFractionalPart p y : ℚ_[p]) =
      (x-y) + (y - (padicFractionalPart p y : ℚ_[p])) := by ring
  rw [he]
  exact (Padic.nonarchimedean _ _).trans (max_le hxy
    ((RationalPadicArithmetic.range_iff_norm p _).mp hy.2.2.2))

private lemma negative_exp_int (a : ℤ) :
    Circle.exp (-(2 * Real.pi * (a : ℝ))) = 1 := by
  have he : -(2 * Real.pi * (a:ℝ)) = ((-a:ℤ):ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [he, Circle.exp_int_mul_two_pi]

lemma negative_exp_congr (r s : ℚ) (h : ∃ a : ℤ, r-s = a) :
    Circle.exp (-(2 * Real.pi * (r : ℝ))) = Circle.exp (-(2 * Real.pi * (s : ℝ))) := by
  obtain ⟨a, ha⟩ := h
  have ha' : (r:ℝ) = (s:ℝ) + (a:ℝ) := by exact_mod_cast (show r = s + (a:ℚ) by linarith)
  rw [ha']
  have he : -(2 * Real.pi * ((s:ℝ)+(a:ℝ))) =
      -(2 * Real.pi * (s:ℝ)) + -(2 * Real.pi * (a:ℝ)) := by ring
  rw [he, Circle.exp_add, negative_exp_int, mul_one]

lemma fractionalPart_add_mod_int (p : Nat.Primes) (x y : ℚ_[p]) :
    ∃ a : ℤ, padicFractionalPart p (x+y) - (padicFractionalPart p x + padicFractionalPart p y) = a := by
  have hx := padicFractionalPart_spec p x
  have hy := padicFractionalPart_spec p y
  have hs := padicFractionalPart_spec p (x+y)
  apply RationalPadicArithmetic.integral_of_norm_le p _
    ((rationalPInverted p).sub_mem hs.1 ((rationalPInverted p).add_mem hx.1 hy.1))
  have he : ((padicFractionalPart p (x+y) - (padicFractionalPart p x + padicFractionalPart p y) : ℚ) : ℚ_[p]) =
      (x - (padicFractionalPart p x : ℚ_[p])) + (y - (padicFractionalPart p y : ℚ_[p])) -
        ((x+y) - (padicFractionalPart p (x+y) : ℚ_[p])) := by push_cast; ring
  rw [he, sub_eq_add_neg]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le
  · exact (Padic.nonarchimedean _ _).trans (max_le
      ((RationalPadicArithmetic.range_iff_norm p _).mp hx.2.2.2)
      ((RationalPadicArithmetic.range_iff_norm p _).mp hy.2.2.2))
  · rw [norm_neg]; exact (RationalPadicArithmetic.range_iff_norm p _).mp hs.2.2.2

def rationalPadicCharacter (p : Nat.Primes) : AddChar ℚ_[p] Circle where
  toFun z := Circle.exp (-(2 * Real.pi * (padicFractionalPart p z : ℝ)))
  map_zero_eq_one' := by rw [fractionalPart_zero]; simp
  map_add_eq_mul' := by
    intro x y
    rw [negative_exp_congr _ _ (fractionalPart_add_mod_int p x y)]
    push_cast
    rw [show -(2 * Real.pi * ((padicFractionalPart p x : ℝ) + (padicFractionalPart p y : ℝ))) =
      -(2 * Real.pi * (padicFractionalPart p x : ℝ)) + -(2 * Real.pi * (padicFractionalPart p y : ℝ)) by ring,
      Circle.exp_add]

theorem continuous_rationalPadicCharacter (p : Nat.Primes) :
    Continuous (rationalPadicCharacter p : ℚ_[p] → Circle) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have he : (rationalPadicCharacter p : ℚ_[p] → Circle) =ᶠ[nhds z]
      (fun _ => rationalPadicCharacter p z) := by
    filter_upwards [Metric.ball_mem_nhds z (show (0:ℝ) < 1 by norm_num)] with w hw
    change Circle.exp _ = Circle.exp _
    rw [fractionalPart_integral_difference p w z (by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hw))]
  exact continuousAt_const.congr_of_eventuallyEq he

theorem rationalPadicCharacter_eq_one_iff (p : Nat.Primes) (z : ℚ_[p]) :
    rationalPadicCharacter p z = 1 ↔
      z ∈ Set.range (fun x : ℤ_[p] => (x : ℚ_[p])) := by
  constructor
  · intro h
    change Circle.exp (-(2 * Real.pi * (padicFractionalPart p z : ℝ))) = 1 at h
    obtain ⟨a, ha⟩ := Circle.exp_eq_one.mp h
    have hp := padicFractionalPart_spec p z
    have har : (padicFractionalPart p z : ℝ) = -(a:ℝ) := by
      nlinarith [Real.pi_pos]
    have haq : padicFractionalPart p z = -(a:ℚ) := by exact_mod_cast har
    have ha0 : a ≤ 0 := by exact_mod_cast (show (a:ℚ) ≤ 0 by linarith [hp.2.1])
    have ha1 : (-1:ℤ) < a := by exact_mod_cast (show (-1:ℚ) < a by linarith [hp.2.2.1])
    have haz : a = 0 := by omega
    have hf : padicFractionalPart p z = 0 := by simpa [haz] using haq
    simpa [hf] using hp.2.2.2
  · intro hz
    have hf : padicFractionalPart p z = 0 := by
      rw [← fractionalPart_zero p]
      apply fractionalPart_integral_difference
      simpa using (RationalPadicArithmetic.range_iff_norm p z).mp hz
    change Circle.exp (-(2 * Real.pi * (padicFractionalPart p z : ℝ))) = 1
    simp [hf]

theorem rationalPadicCharacter_inv_prime_ne_one (p : Nat.Primes) :
    rationalPadicCharacter p (((p.1 : ℚ)⁻¹ : ℚ_[p])) ≠ 1 := by
  intro h
  have hn := (RationalPadicArithmetic.range_iff_norm p _).mp
    ((rationalPadicCharacter_eq_one_iff p _).mp h)
  have hp : (1:ℝ) < p.1 := by exact_mod_cast p.2.one_lt
  have he : ‖(((p.1:ℚ)⁻¹ : ℚ_[p]))‖ = (p.1:ℝ) := by
    push_cast
    rw [norm_inv, Padic.norm_p, inv_inv]
  rw [he] at hn
  exact (not_le.mpr hp) hn

end DedekindZetaZeroFree

end

section

noncomputable section

namespace DedekindZetaZeroFree

theorem rationalPadicCharacter_of_rationalPInverted (p : Nat.Primes)
    (q : ℚ) (hq : q ∈ rationalPInverted p) :
    rationalPadicCharacter p (q : ℚ_[p]) =
      Circle.exp (-(2 * Real.pi * (q : ℝ))) := by
  change Circle.exp (-(2 * Real.pi * (padicFractionalPart p (q : ℚ_[p]) : ℝ))) = _
  apply negative_exp_congr
  have hs := padicFractionalPart_spec p (q : ℚ_[p])
  apply RationalPadicArithmetic.integral_of_norm_le p _
    ((rationalPInverted p).sub_mem hs.1 hq)
  rw [Rat.cast_sub, norm_sub_rev]
  exact (RationalPadicArithmetic.range_iff_norm p _).mp hs.2.2.2

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.RationalPadicProductFormula
section






noncomputable section

namespace DedekindZetaZeroFree

instance instFactPrimeRationalPadicProductNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem rationalPadicCharacter_rational_ne_one_iff (p : Nat.Primes) (q : ℚ) :
    rationalPadicCharacter p (q : ℚ_[p]) ≠ 1 ↔ p.1 ∣ q.den := by
  rw [ne_eq, rationalPadicCharacter_eq_one_iff]
  have h : (q : ℚ_[p]) ∈ Set.range (fun x : ℤ_[p] => (x : ℚ_[p])) ↔
      ¬p.1 ∣ q.den := by
    constructor
    · rintro ⟨z, hz⟩
      have hn : ‖(q : ℚ_[p])‖ ≤ 1 := hz ▸ z.2
      have hu := PadicInt.isUnit_den q hn
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
        p.2.coprime_iff_not_dvd] at hu
      exact hu
    · intro h
      exact ⟨⟨(q : ℚ_[p]), Padic.norm_rat_le_one h⟩, rfl⟩
  simpa only [h, not_not]

theorem rationalPadicCharacter_finprod_eq_denominator_prod (q : ℚ) :
    (∏ᶠ p : Nat.Primes, rationalPadicCharacter p (q : ℚ_[p])) =
      (q.den.primeFactors.subtype Nat.Prime : Finset Nat.Primes).prod
        (fun p : Nat.Primes => rationalPadicCharacter p (q : ℚ_[p])) := by
  classical
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  exact Finset.mem_subtype.mpr
    (Nat.mem_primeFactors.mpr ⟨p.2,
      (rationalPadicCharacter_rational_ne_one_iff p q).mp hp, q.den_ne_zero⟩)

private theorem rationalPInverted_integral_at_other (p l : Nat.Primes)
    (h : l ≠ p) (q : ℚ) (hq : q ∈ rationalPInverted p) :
    (q : ℚ_[l]) ∈ PadicInt.subring l := by
  have hc : rationalPInverted p ≤
      (PadicInt.subring l).comap (Rat.castHom ℚ_[l]) := by
    apply Subring.closure_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change ‖(((p.1 : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
    have hnd : ¬ l.1 ∣ p.1 := by
      intro hd
      apply h
      apply Subtype.ext
      exact (Nat.prime_dvd_prime_iff_eq l.2 p.2).mp hd
    have hn : ‖(p.1 : ℚ_[l])‖ = 1 := by
      rw [Padic.norm_natCast_eq_one_iff, l.2.coprime_iff_not_dvd]
      exact hnd
    simpa [norm_inv, hn]
  exact hc hq

private theorem rational_character_prod_exp (q : ℚ) (s : Finset Nat.Primes) :
    s.prod (fun p => rationalPadicCharacter p (q : ℚ_[p])) =
      Circle.exp (-(2 * Real.pi * ((∑ p ∈ s, padicFractionalPart p (q : ℚ_[p]) : ℚ) : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, ih]
    change Circle.exp (-(2 * Real.pi * (padicFractionalPart p (q : ℚ_[p]) : ℝ))) *
      Circle.exp (-(2 * Real.pi * ((∑ p ∈ s, padicFractionalPart p (q : ℚ_[p]) : ℚ) : ℝ))) = _
    rw [← Circle.exp_add]
    congr 1
    push_cast
    ring

private theorem rational_fractional_parts_difference_integral (q : ℚ) :
    (q - (q.den.primeFactors.subtype Nat.Prime : Finset Nat.Primes).sum
      (fun p : Nat.Primes =>
      padicFractionalPart p (q : ℚ_[p]))).den = 1 := by
  classical
  let s : Finset Nat.Primes := q.den.primeFactors.subtype Nat.Prime
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro l hl
  let p : Nat.Primes := ⟨l, hl⟩
  letI : Fact l.Prime := ⟨hl⟩
  have hi : ((q - ∑ a ∈ s, padicFractionalPart a (q : ℚ_[a]) : ℚ) : ℚ_[p]) ∈
      PadicInt.subring p := by
    by_cases hp : p ∈ s
    · have hs : ((∑ a ∈ s.erase p, padicFractionalPart a (q : ℚ_[a]) : ℚ) : ℚ_[p]) ∈
          PadicInt.subring p := by
        push_cast
        apply (PadicInt.subring p).sum_mem
        intro a ha
        exact rationalPInverted_integral_at_other a p
          (Ne.symm (Finset.mem_erase.mp ha).1) _
          (padicFractionalPart_spec a _).1
      obtain ⟨z, hz⟩ := (padicFractionalPart_spec p (q : ℚ_[p])).2.2.2
      have hz' : (q : ℚ_[p]) - (padicFractionalPart p (q : ℚ_[p]) : ℚ_[p]) ∈
          PadicInt.subring p := hz ▸ z.2
      rw [← Finset.add_sum_erase s _ hp]
      push_cast
      convert (PadicInt.subring p).sub_mem hz' hs using 1
      push_cast
      ring
    · have hq : (q : ℚ_[p]) ∈ PadicInt.subring p := by
        apply Padic.norm_rat_le_one
        intro hd
        apply hp
        exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨hl, hd, q.den_ne_zero⟩)
      have hs : ((∑ a ∈ s, padicFractionalPart a (q : ℚ_[a]) : ℚ) : ℚ_[p]) ∈
          PadicInt.subring p := by
        push_cast
        apply (PadicInt.subring p).sum_mem
        intro a ha
        apply rationalPInverted_integral_at_other a p
        · intro h
          exact hp (h.symm ▸ ha)
        · exact (padicFractionalPart_spec a _).1
      simpa only [Rat.cast_sub] using (PadicInt.subring p).sub_mem hq hs
  have hu := PadicInt.isUnit_den
    (q - ∑ a ∈ s, padicFractionalPart a (q : ℚ_[a])) hi
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
    hl.coprime_iff_not_dvd] at hu
  exact hu

theorem rational_diagonal_additive_product (q : ℚ) :
    Circle.exp (2 * Real.pi * (q : ℝ)) *
      (∏ᶠ p : Nat.Primes, rationalPadicCharacter p (q : ℚ_[p])) = 1 := by
  classical
  rw [rationalPadicCharacter_finprod_eq_denominator_prod]
  change Circle.exp (2 * Real.pi * (q : ℝ)) *
    (q.den.primeFactors.subtype Nat.Prime : Finset Nat.Primes).prod
      (fun p : Nat.Primes => rationalPadicCharacter p (q : ℚ_[p])) = 1
  erw [rational_character_prod_exp q (q.den.primeFactors.subtype Nat.Prime)]
  rw [← Circle.exp_add]
  let r : ℚ := q - (q.den.primeFactors.subtype Nat.Prime : Finset Nat.Primes).sum
    (fun p : Nat.Primes => padicFractionalPart p (q : ℚ_[p]))
  have hr : (r.num : ℚ) = r :=
    Rat.coe_int_num_of_den_eq_one (rational_fractional_parts_difference_integral q)
  have he : 2 * Real.pi * (q : ℝ) +
      -(2 * Real.pi * (((q.den.primeFactors.subtype Nat.Prime : Finset Nat.Primes).sum
        (fun p : Nat.Primes => padicFractionalPart p (q : ℚ_[p])) : ℚ) : ℝ)) =
      (r.num : ℝ) * (2 * Real.pi) := by
    have hrc : (r.num : ℝ) = (r : ℝ) := by exact_mod_cast hr
    rw [hrc]
    dsimp [r]
    push_cast
    ring
  erw [he]
  exact Circle.exp_int_mul_two_pi r.num

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RankTwoLattices.FullLatticesAndRationalLines
section









namespace DedekindZetaZeroFree

def FullLattice (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :=
  {M : Submodule R (K × K) // Submodule.IsFullLattice K M}

abbrev RationalLine (K : Type*) [Field K] := Projectivization K (K × K)

def det₂ (K : Type*) [Field K] (x y : K × K) : K :=
  x.1 * y.2 - x.2 * y.1

def determinantSubmodule (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Submodule R (K × K)) : Submodule R K :=
  Submodule.span R {d : K | ∃ x ∈ M, ∃ y ∈ M, d = det₂ K x y}

def coefficientSubmodule (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Submodule R (K × K)) (v : K × K) : Submodule R K where
  carrier := {t : K | t • v ∈ M}
  zero_mem' := by simp
  add_mem' := by
    intro s t hs ht
    change (s + t) • v ∈ M
    simpa only [add_smul] using M.add_mem hs ht
  smul_mem' := by
    intro r t ht
    change (r • t) • v ∈ M
    simpa only [smul_assoc] using M.smul_mem r ht

def coordinateLattice (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal (nonZeroDivisors R) K) : Submodule R (K × K) :=
  (I : Submodule R K).prod (J : Submodule R K)

def latticeEquivalent (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M N : Submodule R (K × K)) : Prop :=
  ∃ g : (K × K) ≃ₗ[K] (K × K),
    Submodule.map (g.toLinearMap.restrictScalars R) M = N

def lineEquivalent (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Submodule R (K × K)) (q q' : RationalLine K) : Prop :=
  ∃ g : (K × K) ≃ₗ[K] (K × K),
    Submodule.map (g.toLinearMap.restrictScalars R) M = M ∧
      Projectivization.map g.toLinearMap g.injective q = q'

def latticeSetoid (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    Setoid (FullLattice R K) where
  r M N := latticeEquivalent R K M.val N.val
  iseqv := {
    refl := by
      intro M
      refine ⟨LinearEquiv.refl K (K × K), ?_⟩
      change Submodule.map LinearMap.id M.val = M.val
      exact Submodule.map_id _
    symm := by
      intro M N h
      obtain ⟨g, hg⟩ := h
      refine ⟨g.symm, ?_⟩
      exact (Submodule.map_symm_eq_iff (g.restrictScalars R)).mpr hg
    trans := by
      intro M N P h₁ h₂
      obtain ⟨g, hg⟩ := h₁
      obtain ⟨h, hh⟩ := h₂
      refine ⟨g.trans h, ?_⟩
      change Submodule.map ((h.toLinearMap.restrictScalars R).comp
        (g.toLinearMap.restrictScalars R)) M.val = P.val
      rw [Submodule.map_comp, hg, hh]
  }

def lineSetoid (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Submodule R (K × K)) : Setoid (RationalLine K) where
  r := lineEquivalent R K M
  iseqv := {
    refl := by
      intro q
      refine ⟨LinearEquiv.refl K (K × K), ?_, ?_⟩
      · change Submodule.map LinearMap.id M = M
        exact Submodule.map_id _
      · exact congrFun Projectivization.map_id q
    symm := by
      intro q q' h
      obtain ⟨g, hg, hq⟩ := h
      refine ⟨g.symm, ?_, ?_⟩
      · exact (Submodule.map_symm_eq_iff (g.restrictScalars R)).mpr hg
      · rw [← hq]
        have hi := congrFun (Projectivization.map_comp g.toLinearMap g.injective
          g.symm.toLinearMap g.symm.injective) q
        simpa only [LinearEquiv.symm_comp, Projectivization.map_id,
          id_eq, Function.comp_apply] using hi.symm
    trans := by
      intro q q' q'' h₁ h₂
      obtain ⟨g, hg, hq⟩ := h₁
      obtain ⟨h, hh, hq'⟩ := h₂
      refine ⟨g.trans h, ?_, ?_⟩
      · change Submodule.map ((h.toLinearMap.restrictScalars R).comp
          (g.toLinearMap.restrictScalars R)) M = M
        rw [Submodule.map_comp, hg, hh]
      · change Projectivization.map (h.toLinearMap.comp g.toLinearMap) _ q = q''
        rw [Projectivization.map_comp g.toLinearMap g.injective
          h.toLinearMap h.injective, Function.comp_apply, hq, hq']
  }

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.Lattices.LocalizationAndMapExtension
section






open scoped nonZeroDivisors

namespace DedekindZetaZeroFree

theorem kp_cusp_full_lattice_clear_denominators
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (V : Type*) [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] [FiniteDimensional K V]
    (M : Submodule R V) [Submodule.IsFullLattice K M] (x : V) :
    ∃ r : R, r ≠ 0 ∧ (algebraMap R K r) • x ∈ M := by
  have clear (x : V) (hx : x ∈ Submodule.span K (M : Set V)) :
      ∃ r : R, r ≠ 0 ∧ (algebraMap R K r) • x ∈ M := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hxa⟩ := hx
      obtain ⟨b, hb, hyb⟩ := hy
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      rw [map_mul, smul_add]
      have hx' : (algebraMap R K (a * b)) • x ∈ M := by
        simpa only [map_mul, algebraMap_smul, mul_smul, smul_comm a b] using M.smul_mem b hxa
      have hy' : (algebraMap R K (a * b)) • y ∈ M := by
        simpa only [map_mul, ← smul_smul, algebraMap_smul] using M.smul_mem a hyb
      exact M.add_mem (by simpa only [map_mul] using hx') (by simpa only [map_mul] using hy')
    | smul c x _ hx =>
      obtain ⟨r, hr, hxr⟩ := hx
      obtain ⟨a, b, hb, hc⟩ := IsFractionRing.div_surjective R c
      have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
      refine ⟨b * r, mul_ne_zero hb' hr, ?_⟩
      have hbK : algebraMap R K b ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hb'
      have hs : (algebraMap R K (b * r)) * c =
          algebraMap R K (a * r) := by
        rw [map_mul, map_mul, ← hc]
        field_simp
      rw [smul_smul, hs, map_mul, mul_smul, algebraMap_smul]
      exact M.smul_mem a hxr
  apply clear
  rw [Submodule.IsFullLattice.span_eq_top]
  trivial

private theorem localizedSubmodule
    {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {V : Type*} [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] (M : Submodule R V)
    (h : ∀ x : V, ∃ r : R, r ≠ 0 ∧ (algebraMap R K r) • x ∈ M) :
    IsLocalizedModule R⁰ M.subtype where
  map_units s := (isLocalizedModule_id R⁰ V K).map_units s
  surj x := by
    obtain ⟨r, hr, hx⟩ := h x
    exact ⟨(⟨(algebraMap R K r) • x, hx⟩, ⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩),
      by simp only [Submonoid.smul_def, Submodule.subtype_apply, algebraMap_smul]⟩
  exists_of_eq h := ⟨1, by simpa using Subtype.ext h⟩

theorem kp_cusp_full_lattice_equiv_extension
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (V W : Type*) [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module K V] [IsScalarTower R K V]
    [Module R W] [Module K W] [IsScalarTower R K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (M : Submodule R V) (N : Submodule R W)
    [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N]
    (f : M ≃ₗ[R] N) :
    ∃! fK : V ≃ₗ[K] W,
      (∀ m : M, fK (m : V) = (f m : W)) ∧
      Submodule.map (fK.toLinearMap.restrictScalars R) M = N := by
  letI := localizedSubmodule M (kp_cusp_full_lattice_clear_denominators R K V M)
  letI := localizedSubmodule N (kp_cusp_full_lattice_clear_denominators R K W N)
  let F := IsLocalizedModule.mapEquiv R⁰ M.subtype N.subtype K f
  have hF : ∀ m : M, F (m : V) = (f m : W) := by
    intro m
    exact IsLocalizedModule.map_apply R⁰ M.subtype N.subtype f.toLinearMap m
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      change F v ∈ N
      rw [hF ⟨v, hv⟩]
      exact (f ⟨v, hv⟩).property
    · intro hw
      refine ⟨(f.symm ⟨w, hw⟩ : V), (f.symm ⟨w, hw⟩).property, ?_⟩
      change F (f.symm ⟨w, hw⟩ : V) = w
      rw [hF]
      simp
  · intro G hG
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext R⁰ M.subtype N.subtype
    ext m
    exact (hG.1 m).trans (hF m).symm

private theorem fractionalIdealNonzero
    {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    ∃ t : K, t ∈ I ∧ t ≠ 0 := by
  by_contra h
  apply hI
  apply (FractionalIdeal.eq_zero_iff).2
  intro t ht
  by_contra ht0
  exact h ⟨t, ht, ht0⟩

private theorem fractionalIdealClear
    {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) (x : K) :
    ∃ r : R, r ≠ 0 ∧ (algebraMap R K r) • x ∈ I := by
  obtain ⟨t, ht, ht0⟩ := fractionalIdealNonzero I hI
  obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective R (x / t)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hb0
  refine ⟨b, hb0, ?_⟩
  have hbt : (algebraMap R K b) * x = (algebraMap R K a) * t := by
    have := (div_eq_div_iff hbK ht0).mp heq
    simpa only [mul_comm] using this.symm
  rw [smul_eq_mul, hbt, ← smul_eq_mul, algebraMap_smul]
  exact I.1.smul_mem a ht

theorem kp_cusp_fractional_ideal_map_scalar
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) (f : I →ₗ[R] K) :
    ∃! c : K, ∀ t : I, f t = c * (t : K) := by
  letI := localizedSubmodule (I : Submodule R K) (fractionalIdealClear I hI)
  letI := isLocalizedModule_id R⁰ K K
  let F : K →ₗ[K] K := IsLocalizedModule.mapExtendScalars R⁰
    (I : Submodule R K).subtype (LinearMap.id : K →ₗ[R] K) K f
  have hF (t : I) : F (t : K) = f t :=
    IsLocalizedModule.map_apply R⁰ (I : Submodule R K).subtype
      (LinearMap.id : K →ₗ[R] K) f t
  have scalar (x : K) : F x = F 1 * x := by
    have := F.map_smul x (1 : K)
    simpa only [smul_eq_mul, mul_one, mul_comm] using this
  refine ⟨F 1, fun t => by rw [← hF, scalar], ?_⟩
  intro c hc
  obtain ⟨t, ht, ht0⟩ := fractionalIdealNonzero I hI
  apply mul_right_cancel₀ ht0
  rw [← scalar, hF ⟨t, ht⟩, hc ⟨t, ht⟩]

theorem kp_cusp_fractional_ideal_equiv_iff
    (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Nonempty (I ≃ₗ[R] J) ↔
      ∃ c : K, c ≠ 0 ∧ FractionalIdeal.spanSingleton R⁰ c * I = J := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨c, hc, _⟩ := kp_cusp_fractional_ideal_map_scalar R K I hI
      ((J : Submodule R K).subtype.comp f.toLinearMap)
    have hcf (t : I) : (f t : K) = c * (t : K) := hc t
    have hc0 : c ≠ 0 := by
      intro hc0
      obtain ⟨t, ht, ht0⟩ := fractionalIdealNonzero I hI
      have hf0 : f ⟨t, ht⟩ = 0 := by
        apply Subtype.ext
        simpa [hc0] using hcf ⟨t, ht⟩
      have : (⟨t, ht⟩ : (I : Submodule R K)) = 0 := f.injective (by simpa only [map_zero] using hf0)
      exact ht0 (congrArg Subtype.val this)
    refine ⟨c, hc0, ?_⟩
    ext x
    rw [FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← hcf ⟨t, ht⟩]
      exact (f ⟨t, ht⟩).property
    · intro hx
      refine ⟨(f.symm ⟨x, hx⟩ : K), (f.symm ⟨x, hx⟩).property, ?_⟩
      rw [← hcf]
      simp
  · rintro ⟨c, hc0, hc⟩
    let g : I →ₗ[R] J :=
      { toFun := fun t => ⟨c * (t : K), by
          rw [← hc]
          exact FractionalIdeal.mem_singleton_mul.mpr ⟨t, t.property, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (by simp [mul_add])
        map_smul' := fun r x => Subtype.ext (by
          simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
          ring) }
    refine ⟨LinearEquiv.ofBijective g ⟨?_, ?_⟩⟩
    · intro x y hxy
      apply Subtype.ext
      exact mul_left_cancel₀ hc0 (congrArg Subtype.val hxy)
    · intro y
      have hy : (y : K) ∈ FractionalIdeal.spanSingleton R⁰ c * I := by
        rw [hc]
        exact y.property
      obtain ⟨t, ht, heq⟩ := FractionalIdeal.mem_singleton_mul.mp hy
      exact ⟨⟨t, ht⟩, Subtype.ext heq.symm⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RankTwoLattices.DeterminantIdealCalculus
section







open scoped nonZeroDivisors

namespace DedekindZetaZeroFree

section DeterminantBilinear

variable (K : Type*) [Field K]

private lemma det₂_zero_left (x : K × K) : det₂ K 0 x = 0 := by
  simp [det₂]

private lemma det₂_zero_right (x : K × K) : det₂ K x 0 = 0 := by
  simp [det₂]

private lemma det₂_add_left (x y z : K × K) :
    det₂ K (x + y) z = det₂ K x z + det₂ K y z := by
  simp only [det₂, Prod.fst_add, Prod.snd_add]
  ring

private lemma det₂_add_right (x y z : K × K) :
    det₂ K x (y + z) = det₂ K x y + det₂ K x z := by
  simp only [det₂, Prod.fst_add, Prod.snd_add]
  ring

private lemma det₂_smul_left (a : K) (x y : K × K) :
    det₂ K (a • x) y = a * det₂ K x y := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma det₂_smul_right (b : K) (x y : K × K) :
    det₂ K x (b • y) = b * det₂ K x y := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma det₂_smul_smul (a b : K) (x y : K × K) :
    det₂ K (a • x) (b • y) = (a * b) * det₂ K x y := by
  rw [det₂_smul_left, det₂_smul_right]
  ring

private lemma det₂_std : det₂ K (1, 0) (0, 1) = 1 := by
  simp [det₂]

end DeterminantBilinear

section DeterminantBilinearScalars

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

private lemma det₂_smul_left_R (r : R) (x y : K × K) :
    det₂ K (r • x) y = r • det₂ K x y := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd]
  simp only [Algebra.smul_def]
  ring

private lemma det₂_smul_right_R (r : R) (x y : K × K) :
    det₂ K x (r • y) = r • det₂ K x y := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd]
  simp only [Algebra.smul_def]
  ring

end DeterminantBilinearScalars

section DeterminantLinearEquiv

variable (K : Type*) [Field K]

private lemma det₂_linearEquiv_std (g : (K × K) ≃ₗ[K] (K × K)) :
    det₂ K (g (1, 0)) (g (0, 1)) = LinearMap.det g.toLinearMap := by
  have hdet := LinearMap.det_toMatrix (Module.Basis.finTwoProd K) g.toLinearMap
  rw [← hdet, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, det₂]
  rw [mul_comm]

private lemma det₂_linearEquiv (g : (K × K) ≃ₗ[K] (K × K)) (x y : K × K) :
    det₂ K (g x) (g y) = LinearMap.det g.toLinearMap * det₂ K x y := by
  have hx : g x = x.1 • g (1, 0) + x.2 • g (0, 1) := by
    have h : x = x.1 • (1, 0) + x.2 • (0, 1) := by
      ext <;> simp
    conv_lhs => rw [h]
    rw [map_add, map_smul, map_smul]
  have hy : g y = y.1 • g (1, 0) + y.2 • g (0, 1) := by
    have h : y = y.1 • (1, 0) + y.2 • (0, 1) := by
      ext <;> simp
    conv_lhs => rw [h]
    rw [map_add, map_smul, map_smul]
  have key : det₂ K (g x) (g y) =
      (x.1 * y.2 - x.2 * y.1) * det₂ K (g (1, 0)) (g (0, 1)) := by
    rw [hx, hy]
    simp only [det₂, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  rw [key, det₂_linearEquiv_std K g]
  simp only [det₂]
  ring

end DeterminantLinearEquiv

theorem kp_cusp_determinantSubmodule_fg
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) :
    (determinantSubmodule R K M.val).FG := by
  obtain ⟨S, hS⟩ := M.property.fg
  refine Submodule.fg_def.mpr
    ⟨(fun p : (K × K) × (K × K) => det₂ K p.1 p.2) ''
        ((S : Set (K × K)) ×ˢ (S : Set (K × K))), ?_, ?_⟩
  · exact (S.finite_toSet.prod S.finite_toSet).image _
  · rw [← hS, determinantSubmodule]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro d ⟨p, hp, rfl⟩
      obtain ⟨hx, hy⟩ := Set.mem_prod.mp hp
      exact Submodule.subset_span
        ⟨p.1, Submodule.subset_span hx, p.2, Submodule.subset_span hy, rfl⟩
    · rw [Submodule.span_le]
      rintro d ⟨x, hx, y, hy, rfl⟩
      refine Submodule.span_induction₂
        (p := fun x y _ _ =>
          det₂ K x y ∈ Submodule.span R
            ((fun p : (K × K) × (K × K) => det₂ K p.1 p.2) ''
              ((S : Set (K × K)) ×ˢ (S : Set (K × K)))))
        (fun x y hx hy => Submodule.subset_span ⟨(x, y), Set.mem_prod.mpr ⟨hx, hy⟩, rfl⟩)
        (fun y _ => by rw [det₂_zero_left]; exact Submodule.zero_mem _)
        (fun x _ => by rw [det₂_zero_right]; exact Submodule.zero_mem _)
        (fun x y z _ _ _ h1 h2 => by
          rw [det₂_add_left]; exact Submodule.add_mem _ h1 h2)
        (fun x y z _ _ _ h1 h2 => by
          rw [det₂_add_right]; exact Submodule.add_mem _ h1 h2)
        (fun r x y _ _ h1 => by
          rw [det₂_smul_left_R]; exact Submodule.smul_mem _ r h1)
        (fun r x y _ _ h1 => by
          rw [det₂_smul_right_R]; exact Submodule.smul_mem _ r h1)
        hx hy

theorem kp_cusp_determinantSubmodule_isFractional
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) :
    IsFractional R⁰ (determinantSubmodule R K M.val) := by
  exact FractionalIdeal.isFractional_of_fg (kp_cusp_determinantSubmodule_fg R K M)

theorem kp_cusp_determinantSubmodule_ne_bot
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) :
    determinantSubmodule R K M.val ≠ ⊥ := by
  intro hbot
  have hzero : ∀ x ∈ M.val, ∀ y ∈ M.val, det₂ K x y = 0 := by
    intro x hx y hy
    have hmem : det₂ K x y ∈ determinantSubmodule R K M.val :=
      Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    rw [hbot] at hmem
    simpa using hmem
  have hspan1 : ∀ x ∈ M.val, ∀ y : K × K, det₂ K x y = 0 := by
    intro x hx y
    have hy : y ∈ Submodule.span K (M.val : Set (K × K)) := by
      rw [M.property.span_eq_top]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz => exact hzero x hx z hz
    | zero => rw [det₂_zero_right]
    | add z w _ _ hz hw => rw [det₂_add_right, hz, hw, add_zero]
    | smul a z _ hz => rw [det₂_smul_right, hz, mul_zero]
  have hall : ∀ x y : K × K, det₂ K x y = 0 := by
    intro x y
    have hx : x ∈ Submodule.span K (M.val : Set (K × K)) := by
      rw [M.property.span_eq_top]; trivial
    induction hx using Submodule.span_induction with
    | mem z hz => exact hspan1 z hz y
    | zero => rw [det₂_zero_left]
    | add z w _ _ hz hw => rw [det₂_add_left, hz, hw, add_zero]
    | smul a z _ hz => rw [det₂_smul_left, hz, mul_zero]
  have hstd := hall (1, 0) (0, 1)
  rw [det₂_std] at hstd
  exact one_ne_zero hstd

theorem kp_cusp_determinantSubmodule_map
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Submodule R (K × K)) (g : (K × K) ≃ₗ[K] (K × K)) :
    determinantSubmodule R K (Submodule.map (g.toLinearMap.restrictScalars R) M) =
      Submodule.map (LinearMap.mulLeft R (LinearMap.det g.toLinearMap))
        (determinantSubmodule R K M) := by
  have key : ∀ x y : K × K,
      det₂ K (g x) (g y) = LinearMap.det g.toLinearMap * det₂ K x y :=
    fun x y => det₂_linearEquiv K g x y
  rw [determinantSubmodule, determinantSubmodule, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro d ⟨x, hx, y, hy, rfl⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.mp hy
    simp only [LinearMap.restrictScalars_apply]
    have hkey : det₂ K (g.toLinearMap x₀) (g.toLinearMap y₀) =
        LinearMap.det g.toLinearMap * det₂ K x₀ y₀ := key x₀ y₀
    rw [hkey]
    exact Submodule.subset_span
      ⟨det₂ K x₀ y₀, ⟨x₀, hx₀, y₀, hy₀, rfl⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro d ⟨e, he, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := he
    rw [LinearMap.mulLeft_apply, ← key x y]
    exact Submodule.subset_span
      ⟨g x, Submodule.mem_map_of_mem hx, g y, Submodule.mem_map_of_mem hy, rfl⟩

theorem kp_cusp_determinantSubmodule_ideal_coordinates
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Submodule R (K × K))
    (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0) (hJ : J ≠ 0)
    (v w : K × K) (hvw : det₂ K v w ≠ 0)
    (hM : ∀ x : K × K, x ∈ M ↔
      ∃ s ∈ I, ∃ t ∈ J, x = s • v + t • w) :
    determinantSubmodule R K M =
      (FractionalIdeal.spanSingleton R⁰ (det₂ K v w) * (I * J) :
        FractionalIdeal R⁰ K).val := by
  have hcoec : ((FractionalIdeal.spanSingleton R⁰ (det₂ K v w) * (I * J) :
      FractionalIdeal R⁰ K) : Submodule R K) =
      Submodule.span R {det₂ K v w} *
        ((I : Submodule R K) * (J : Submodule R K)) := by
    simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton]
  have hmain : determinantSubmodule R K M =
      Submodule.span R {det₂ K v w} *
        ((I : Submodule R K) * (J : Submodule R K)) := by
    refine le_antisymm ?_ ?_
    · rw [determinantSubmodule, Submodule.span_le]
      rintro d ⟨x, hx, y, hy, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (hM x).mp hx
      obtain ⟨s', hs', t', ht', rfl⟩ := (hM y).mp hy
      have key : det₂ K (s • v + t • w) (s' • v + t' • w) =
          det₂ K v w * (s * t' - s' * t) := by
        simp only [det₂, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [key]
      exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (det₂ K v w))
        (Submodule.sub_mem _
          (Submodule.mul_mem_mul hs ht') (Submodule.mul_mem_mul hs' ht))
    · rw [Submodule.mul_le]
      intro u hu z hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have hIJ : (I : Submodule R K) * (J : Submodule R K) ≤
          Submodule.comap (LinearMap.mulLeft R (det₂ K v w))
            (determinantSubmodule R K M) := by
        rw [Submodule.mul_le]
        intro i hi j hj
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have key : det₂ K v w * (i * j) = det₂ K (i • v) (j • w) := by
          rw [det₂_smul_smul]
          ring
        rw [key]
        exact Submodule.subset_span
          ⟨i • v, (hM _).mpr ⟨i, hi, 0, Submodule.zero_mem _, by rw [zero_smul, add_zero]⟩,
           j • w, (hM _).mpr ⟨0, Submodule.zero_mem _, j, hj, by rw [zero_smul, zero_add]⟩,
           rfl⟩
      have hz' : det₂ K v w * z ∈ determinantSubmodule R K M :=
        Submodule.mem_comap.mp (hIJ hz)
      have hsmul : (r • det₂ K v w) * z = r • (det₂ K v w * z) := by
        simp only [Algebra.smul_def, mul_assoc]
      rw [hsmul]
      exact Submodule.smul_mem _ r hz'
  rw [hmain]
  exact hcoec.symm

theorem kp_cusp_determinantSubmodule_coordinateLattice
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal R⁰ K) :
    determinantSubmodule R K (coordinateLattice R K I J) =
      (I * J : FractionalIdeal R⁰ K).val := by
  have hcoe : ((I * J : FractionalIdeal R⁰ K) : Submodule R K) =
      (I : Submodule R K) * (J : Submodule R K) := FractionalIdeal.coe_mul I J
  have hmain : determinantSubmodule R K (coordinateLattice R K I J) =
      (I : Submodule R K) * (J : Submodule R K) := by
    refine le_antisymm ?_ ?_
    · rw [determinantSubmodule, Submodule.span_le]
      rintro d ⟨x, hx, y, hy, rfl⟩
      rw [coordinateLattice, Submodule.mem_prod] at hx hy
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      have key : det₂ K x y = x.1 * y.2 - y.1 * x.2 := by
        simp only [det₂]; ring
      rw [key]
      exact Submodule.sub_mem _
        (Submodule.mul_mem_mul hx1 hy2) (Submodule.mul_mem_mul hy1 hx2)
    · rw [Submodule.mul_le]
      intro i hi j hj
      have key : i * j = det₂ K (i, (0 : K)) ((0 : K), j) := by
        simp [det₂]
      rw [key]
      exact Submodule.subset_span
        ⟨(i, 0), by
          rw [coordinateLattice, Submodule.mem_prod]; exact ⟨hi, Submodule.zero_mem _⟩,
         (0, j), by
          rw [coordinateLattice, Submodule.mem_prod]; exact ⟨Submodule.zero_mem _, hj⟩,
         rfl⟩
  rw [hmain]
  exact hcoe.symm

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RankTwoLattices.LineAdaptedIdealDecomposition
section








open scoped nonZeroDivisors

namespace DedekindZetaZeroFree

theorem kp_cusp_coefficientSubmodule_fg
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (v : K × K) (hv : v ≠ 0) :
    (coefficientSubmodule R K M.val v).FG := by
  let f := (LinearMap.toSpanSingleton K (K × K) v).restrictScalars R
  apply Submodule.fg_of_fg_map_injective f (smul_left_injective K hv)
  apply Submodule.FG.of_le M.property.fg
  rintro x ⟨t, ht, rfl⟩
  exact ht

theorem kp_cusp_coefficientSubmodule_isFractional
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (v : K × K) (hv : v ≠ 0) :
    IsFractional R⁰ (coefficientSubmodule R K M.val v) := by
  exact FractionalIdeal.isFractional_of_fg (kp_cusp_coefficientSubmodule_fg R K M v hv)

theorem kp_cusp_coefficientSubmodule_ne_bot
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (v : K × K) (hv : v ≠ 0) :
    coefficientSubmodule R K M.val v ≠ ⊥ := by
  letI : Submodule.IsFullLattice K M.val := M.property
  obtain ⟨r, hr, hrv⟩ := kp_cusp_full_lattice_clear_denominators R K (K × K) M.val v
  intro h
  have hm : algebraMap R K r ∈ coefficientSubmodule R K M.val v := hrv
  rw [h, Submodule.mem_bot] at hm
  exact hr ((IsFractionRing.injective R K) (by simpa using hm))

private theorem det_zero_coeff
    {K : Type*} [Field K] (v x : K × K) (hv : v ≠ 0)
    (h : det₂ K v x = 0) : ∃ s : K, x = s • v := by
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := by
      intro h₂
      exact hv (Prod.ext h₁ h₂)
    have hx : x.1 = 0 := by
      have hh : v.2 * x.1 = 0 := by simpa [det₂, h₁] using h
      exact (mul_eq_zero.mp hh).resolve_left h₂
    refine ⟨x.2 / v.2, Prod.ext ?_ ?_⟩
    · simp [hx, h₁]
    · simp [smul_eq_mul, h₂]
  · refine ⟨x.1 / v.1, Prod.ext ?_ ?_⟩
    · simp [smul_eq_mul, h₁]
    · change x.2 = (x.1 / v.1) * v.2
      rw [div_mul_eq_mul_div, eq_div_iff h₁]
      have hh := sub_eq_zero.mp h
      change v.1 * x.2 = v.2 * x.1 at hh
      simpa [mul_comm] using hh

theorem kp_cusp_line_adapted_ideal_splitting
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (v : K × K) (hv : v ≠ 0) :
    ∃ (I J : FractionalIdeal R⁰ K) (w : K × K),
      I ≠ 0 ∧ J ≠ 0 ∧
      I.val = coefficientSubmodule R K M.val v ∧
      det₂ K v w ≠ 0 ∧
      (∀ x : K × K, x ∈ M.val ↔
        ∃ s ∈ I, ∃ t ∈ J, x = s • v + t • w) ∧
      Module.Projective R J ∧
      ∃ e : (I × J) ≃ₗ[R] M.val,
        ∀ (s : I) (t : J), (e (s, t)).val = s.val • v + t.val • w := by
  classical
  letI : Submodule.IsFullLattice K M.val := M.property
  let p : (K × K) →ₗ[K] K :=
    { toFun := det₂ K v
      map_add' := by intro x y; simp [det₂]; ring
      map_smul' := by intro a x; simp [det₂, smul_eq_mul]; ring }
  have pv : p v = 0 := by dsimp [p, det₂]; ring
  obtain ⟨u, hu⟩ : ∃ u : K × K, p u ≠ 0 := by
    by_cases h₁ : v.1 = 0
    · refine ⟨(1, 0), ?_⟩
      have h₂ : v.2 ≠ 0 := by
        intro h₂; exact hv (Prod.ext h₁ h₂)
      simpa [p, det₂] using h₂
    · exact ⟨(0, 1), by simpa [p, det₂] using h₁⟩
  let q : M.val →ₗ[R] K := (p.restrictScalars R).comp M.val.subtype
  have hfg : q.range.FG := by
    rw [LinearMap.range_comp]
    simpa using M.property.fg.map (p.restrictScalars R)
  let I : FractionalIdeal R⁰ K :=
    ⟨coefficientSubmodule R K M.val v, kp_cusp_coefficientSubmodule_isFractional R K M v hv⟩
  let J : FractionalIdeal R⁰ K := ⟨q.range, FractionalIdeal.isFractional_of_fg hfg⟩
  have hI : I ≠ 0 := by
    intro h
    exact kp_cusp_coefficientSubmodule_ne_bot R K M v hv
      (by simpa only [I, FractionalIdeal.coe_mk, FractionalIdeal.coe_zero] using congrArg (fun L : FractionalIdeal R⁰ K => (L : Submodule R K)) h)
  have hJ : J ≠ 0 := by
    obtain ⟨r, hr, hru⟩ := kp_cusp_full_lattice_clear_denominators R K (K × K) M.val u
    have hp : p ((algebraMap R K r) • u) ≠ 0 := by
      rw [map_smul, smul_eq_mul]
      exact mul_ne_zero (by intro hh; exact hr ((IsFractionRing.injective R K) (by simpa using hh))) hu
    intro h
    have hm : p ((algebraMap R K r) • u) ∈ J.val := ⟨⟨_, hru⟩, rfl⟩
    rw [h] at hm
    exact hp ((FractionalIdeal.mem_zero_iff R⁰).mp hm)
  letI : Module.Finite R J := Module.Finite.of_fg hfg
  letI : Module.FinitePresentation R J := Module.finitePresentation_of_finite R J
  letI : Module.Projective R J := Module.Flat.projective_of_finitePresentation
  let π : M.val →ₗ[R] J := q.rangeRestrict
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π (LinearMap.id : J →ₗ[R] J)
    q.surjective_rangeRestrict
  have hσp (t : J) : p (σ t).val = t.val :=
    congrArg Subtype.val (LinearMap.congr_fun hσ t)
  let σ₁ : J →ₗ[R] K := (LinearMap.fst R K K).comp (M.val.subtype.comp σ)
  let σ₂ : J →ₗ[R] K := (LinearMap.snd R K K).comp (M.val.subtype.comp σ)
  obtain ⟨a, ha, _⟩ := kp_cusp_fractional_ideal_map_scalar R K J hJ σ₁
  obtain ⟨b, hb, _⟩ := kp_cusp_fractional_ideal_map_scalar R K J hJ σ₂
  let w : K × K := (a, b)
  have hσw (t : J) : (σ t).val = t.val • w := by
    apply Prod.ext
    · simpa [σ₁, w, smul_eq_mul, mul_comm] using ha t
    · simpa [σ₂, w, smul_eq_mul, mul_comm] using hb t
  have hpw : p w = 1 := by
    have hnb : J.val ≠ ⊥ := by
      intro h
      exact hJ (FractionalIdeal.coeToSubmodule_injective (h.trans FractionalIdeal.coe_zero.symm))
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
    have hh := hσp ⟨t, ht⟩
    rw [hσw, map_smul, smul_eq_mul] at hh
    exact (mul_left_cancel₀ ht0 (hh.trans (mul_one t).symm))
  let f : (I × J) →ₗ[R] M.val :=
    { toFun := fun st => ⟨st.1.val • v + (σ st.2).val,
        M.val.add_mem st.1.property (σ st.2).property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, map_add]
        abel
      map_smul' := by
        intro r x
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul,
          smul_add, smul_assoc, RingHom.id_apply] }
  have hfval (s : I) (t : J) : (f (s,t)).val = s.val • v + t.val • w := by
    dsimp [f]
    rw [hσw]
  have hpf (st : I × J) : p (f st).val = st.2.val := by
    rw [hfval, map_add, map_smul, map_smul, pv, hpw]
    simp
  have hfinj : Function.Injective f := by
    intro x y h
    have ht : x.2 = y.2 := Subtype.ext (by
      simpa only [hpf] using congrArg (fun z : M.val => p z.val) h)
    apply Prod.ext _ ht
    apply Subtype.ext
    have hh := congrArg Subtype.val h
    rw [hfval, hfval, ht] at hh
    exact smul_left_injective K hv (add_right_cancel hh)
  have hfsurj : Function.Surjective f := by
    intro x
    let t : J := π x
    have hpz : p (x.val - (σ t).val) = 0 := by
      rw [map_sub, hσp]
      exact sub_self _
    obtain ⟨s, hs⟩ := det_zero_coeff v (x.val - (σ t).val) hv hpz
    have hsm : s • v ∈ M.val := by
      rw [← hs]
      exact M.val.sub_mem x.property (σ t).property
    refine ⟨(⟨s, hsm⟩, t), Subtype.ext ?_⟩
    change s • v + (σ t).val = x.val
    rw [← hs, sub_add_cancel]
  refine ⟨I, J, w, hI, hJ, rfl, ?_, ?_, inferInstance,
    LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩, hfval⟩
  · change p w ≠ 0
    rw [hpw]
    exact one_ne_zero
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨s,t⟩, hst⟩ := hfsurj ⟨x,hx⟩
      exact ⟨s.val, s.property, t.val, t.property,
        (congrArg Subtype.val hst).symm.trans (hfval s t)⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      rw [← hfval ⟨s,hs⟩ ⟨t,ht⟩]
      exact (f (⟨s,hs⟩, ⟨t,ht⟩)).property

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.RankTwoLattices.DeterminantAndLineClasses
section









open scoped nonZeroDivisors

namespace DedekindZetaZeroFree

def determinantIdeal
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) : FractionalIdeal R⁰ K :=
  ⟨determinantSubmodule R K M.val,
    kp_cusp_determinantSubmodule_isFractional R K M⟩

def coefficientIdeal
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (v : K × K) (hv : v ≠ 0) : FractionalIdeal R⁰ K :=
  ⟨coefficientSubmodule R K M.val v,
    kp_cusp_coefficientSubmodule_isFractional R K M v hv⟩

noncomputable def determinantClass
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) : ClassGroup R :=
  ClassGroup.mk K (Units.mk0 (determinantIdeal R K M) (by
    intro h
    apply kp_cusp_determinantSubmodule_ne_bot R K M
    exact (congrArg Subtype.val h).trans FractionalIdeal.coe_zero))

noncomputable def lineClass
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : FullLattice R K) (q : RationalLine K) : ClassGroup R :=
  ClassGroup.mk K (Units.mk0 (coefficientIdeal R K M q.rep q.rep_nonzero) (by
    intro h
    apply kp_cusp_coefficientSubmodule_ne_bot R K M q.rep q.rep_nonzero
    exact (congrArg Subtype.val h).trans FractionalIdeal.coe_zero))

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.IntegralCompletionDensity
section






namespace DedekindZetaZeroFree
open IsDedekindDomain

theorem exists_ringOfIntegers_adicCompletion_approximation
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers F))
    (x : v.adicCompletion F) (hx : x ∈ v.adicCompletionIntegers F)
    (γ : (WithZero (Multiplicative ℤ))ˣ) :
    ∃ a : NumberField.RingOfIntegers F,
      Valued.v (algebraMap (NumberField.RingOfIntegers F) (v.adicCompletion F) a - x) <
        (γ : WithZero (Multiplicative ℤ)) := by
  let δ : WithZero (Multiplicative ℤ) := min (γ : WithZero (Multiplicative ℤ)) 1
  have hδ : δ ≠ 0 := ne_of_gt (lt_min (Units.zero_lt γ) zero_lt_one)
  obtain ⟨t, ht⟩ := v.valuedAdicCompletion_surjective F δ
  let ε := Units.mk0 (Valued.v.restrict t) (by
    intro hz
    exact hδ (ht ▸ (Valued.v.restrict_eq_zero_iff.mp hz)))
  have hball : {y : v.adicCompletion F | Valued.v (y - x) < δ} ∈ nhds x := by
    apply Valued.mem_nhds.mpr
    refine ⟨ε, ?_⟩
    intro y hy
    change Valued.v.restrict (y - x) < Valued.v.restrict t at hy
    simpa [ht] using Valued.v.restrict_lt_iff.mp hy
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap F).mem_nhds hball
  have hy1 : Valued.v (algebraMap F (v.adicCompletion F) y - x) < 1 :=
    lt_of_lt_of_le hy (min_le_right _ _)
  have hyγ : Valued.v (algebraMap F (v.adicCompletion F) y - x) < γ :=
    lt_of_lt_of_le hy (min_le_left _ _)
  have hyint : v.valuation F y ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' y]
    change Valued.v (algebraMap F (v.adicCompletion F) y) ≤ 1
    have h := Valued.v.map_add_le hy1.le
      ((v.mem_adicCompletionIntegers _ F).mp hx)
    simpa only [sub_add_cancel] using h
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hyint γ
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap (NumberField.RingOfIntegers F)
      (v.adicCompletion F) a - algebraMap F (v.adicCompletion F) y) < γ := by
    rw [IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers F) F
      (v.adicCompletion F), ← map_sub]
    exact (v.valuedAdicCompletion_eq_valuation' _).trans_lt ha
  have h := Valued.v.map_add_lt ha' hyγ
  simpa only [sub_add_sub_cancel] using h

theorem denseRange_ringOfIntegers_adicCompletionIntegers
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    DenseRange (algebraMap (NumberField.RingOfIntegers F)
      (v.adicCompletionIntegers F)) := by
  intro x
  rw [mem_closure_iff_nhds']
  intro s hs
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ x s).mp hs
  obtain ⟨ε, hε⟩ := Valued.mem_nhds.mp hu
  let γ : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom ε
  obtain ⟨a, ha⟩ := exists_ringOfIntegers_adicCompletion_approximation F v x x.property γ
  refine ⟨⟨algebraMap (NumberField.RingOfIntegers F) (v.adicCompletionIntegers F) a,
    ⟨a, rfl⟩⟩, hus ?_⟩
  apply hε
  apply Valued.v.restrict_lt_iff_lt_embedding.mpr
  change Valued.v
    ((algebraMap (NumberField.RingOfIntegers F) (v.adicCompletionIntegers F) a :
      v.adicCompletion F) - x) < _
  exact ha
end DedekindZetaZeroFree

end
