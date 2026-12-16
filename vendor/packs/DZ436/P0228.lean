-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0219
public import DZ436.P0093
public import DZ436.P0220

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ExteriorIdeals.EulerWeights
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical
open UniqueFactorizationMonoid

variable {F : Type} [Field F] [NumberField F]

def idealNorm (I : Ideal (𝓞 F)) : ℝ := (Ideal.absNorm I : ℝ)

def NonzeroIdeal (F : Type) [Field F] [NumberField F] :=
  { I : Ideal (𝓞 F) // I ≠ ⊥ }

def ExteriorIdeal (cS : Ideal (𝓞 F)) :=
  { I : Ideal (𝓞 F) // I ≠ ⊥ ∧ I ⊔ cS = ⊤ }

def ExteriorSquarefreeIdeal (cS : Ideal (𝓞 F)) :=
  { I : ExteriorIdeal cS // Squarefree I.val }

def idealPrimeSupport (I : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (normalizedFactors I).toFinset

def idealPrimeExponent (p I : Ideal (𝓞 F)) : ℕ :=
  (normalizedFactors I).count p

def Powerful (h : Ideal (𝓞 F)) : Prop :=
  ∀ p : Ideal (𝓞 F), Prime p →
    idealPrimeExponent p h = 0 ∨ 2 ≤ idealPrimeExponent p h

def idealRadical (h : Ideal (𝓞 F)) : Ideal (𝓞 F) :=
  ∏ p ∈ idealPrimeSupport h, p

def IdealSupportedOn (a f : Ideal (𝓞 F)) : Prop :=
  idealPrimeSupport a ⊆ idealPrimeSupport f

def betaLocal (Q : ℝ) (e : ℕ) : ℝ :=
  if e = 0 then 1
  else if e % 3 = 1 then Real.rpow Q (-(e / 3 : ℕ) : ℝ)
  else if e % 3 = 0 then Real.rpow Q ((1 / 2 : ℝ) - (e / 3 : ℕ))
  else 0

def betaIdeal {cS : Ideal (𝓞 F)} (f : ExteriorSquarefreeIdeal cS)
    (a : Ideal (𝓞 F)) : ℝ :=
  if a ≠ ⊥ ∧ a ⊔ cS = ⊤ ∧ IdealSupportedOn a f.val.val then
    ∏ p ∈ idealPrimeSupport f.val.val, betaLocal (idealNorm p) (idealPrimeExponent p a)
  else 0

def eulerLocal (Q σ : ℝ) : ℝ :=
  1 + (Real.rpow Q (-σ) + Real.rpow Q (-(1 / 2 : ℝ) - 3 * σ)) /
    (1 - Real.rpow Q (-1 - 3 * σ))

def eulerIdeal {cS : Ideal (𝓞 F)} (f : ExteriorSquarefreeIdeal cS) (σ : ℝ) : ℝ :=
  ∏ p ∈ idealPrimeSupport f.val.val, eulerLocal (idealNorm p) σ

def rowNorm {cS : Ideal (𝓞 F)} (a c n : ExteriorIdeal cS) : ℝ :=
  idealNorm a.val * idealNorm c.val * idealNorm n.val ^ 3

theorem idealNorm_ge_one (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 1 ≤ idealNorm I := by
  have hn : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  change (1 : ℝ) ≤ (Ideal.absNorm I : ℝ)
  exact_mod_cast hn

theorem idealNorm_prime_ge_two (p : Ideal (𝓞 F)) (hp : Prime p) :
    2 ≤ idealNorm p := by
  have hn0 : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have hn1 : Ideal.absNorm p ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr
    (fun ht => hp.not_isUnit (by simpa [ht] using (isUnit_one : IsUnit (1 : Ideal (𝓞 F)))))
  have hn : 2 ≤ Ideal.absNorm p := by omega
  change (2 : ℝ) ≤ (Ideal.absNorm p : ℝ)
  exact_mod_cast hn

private theorem radical_factors (h : Ideal (𝓞 F)) :
    normalizedFactors (idealRadical h) = (idealPrimeSupport h).val := by
  unfold idealRadical
  simp only [Finset.prod_eq_multiset_prod, Multiset.map_id']
  apply normalizedFactors_prod_of_prime
  intro p hp
  exact prime_of_normalized_factor p (by simpa only [idealPrimeSupport, Finset.mem_val, Multiset.mem_toFinset] using hp)

theorem idealPrimeExponent_radical (h : Ideal (𝓞 F)) (hh : h ≠ ⊥)
    (p : Ideal (𝓞 F)) (hp : Prime p) :
    idealPrimeExponent p (idealRadical h) =
      if p ∈ idealPrimeSupport h then 1 else 0 := by
  unfold idealPrimeExponent
  rw [radical_factors]
  exact Multiset.count_eq_of_nodup (idealPrimeSupport h).nodup

theorem idealRadical_squarefree_nonzero (h : Ideal (𝓞 F)) (hh : h ≠ ⊥) :
    Squarefree (idealRadical h) ∧ idealRadical h ≠ ⊥ := by
  have hn : idealRadical h ≠ 0 := by
    unfold idealRadical
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (prime_of_normalized_factor p (by
      simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hp)).ne_zero
  refine ⟨?_, hn⟩
  rw [squarefree_iff_nodup_normalizedFactors hn, radical_factors]
  exact (idealPrimeSupport h).nodup

theorem betaLocal_zero (Q : ℝ) : betaLocal Q 0 = 1 := by
  simp [betaLocal]

theorem betaLocal_one_add_three_mul (Q : ℝ) (hQ : 2 ≤ Q) (k : ℕ) :
    betaLocal Q (1 + 3 * k) = Real.rpow Q (-(k : ℝ)) := by
  have h0 : 1 + 3 * k ≠ 0 := by omega
  have hm : (1 + 3 * k) % 3 = 1 := by omega
  have hd : (1 + 3 * k) / 3 = k := by omega
  simp [betaLocal, h0, hm, hd]

theorem betaLocal_three_mul (Q : ℝ) (hQ : 2 ≤ Q) (k : ℕ) (hk : 1 ≤ k) :
    betaLocal Q (3 * k) = Real.rpow Q ((1 / 2 : ℝ) - k) := by
  have h0 : 3 * k ≠ 0 := by omega
  have hm : (3 * k) % 3 = 0 := by omega
  have hd : (3 * k) / 3 = k := by omega
  simp [betaLocal, h0, hm, hd]

theorem betaLocal_two_add_three_mul (Q : ℝ) (hQ : 2 ≤ Q) (k : ℕ) :
    betaLocal Q (2 + 3 * k) = 0 := by
  have h0 : 2 + 3 * k ≠ 0 := by omega
  have hm : (2 + 3 * k) % 3 = 2 := by omega
  simp [betaLocal, h0, hm]

theorem betaLocal_nonneg (Q : ℝ) (hQ : 2 ≤ Q) (e : ℕ) :
    0 ≤ betaLocal Q e := by
  unfold betaLocal
  split_ifs <;> first | positivity | exact Real.rpow_nonneg (by linarith) _

def exteriorSquarefreeTop (cS : Ideal (𝓞 F)) : ExteriorSquarefreeIdeal cS :=
  ⟨⟨⊤, by simp⟩, by simpa using (squarefree_one : Squarefree (1 : Ideal (𝓞 F)))⟩

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerLocalization.GeneratorValuation
section







open scoped NumberField Classical WithZero
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SIntegerLocalization
noncomputable section
variable {F : Type} [Field F] [NumberField F]

 def boundIdeal (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) (n : ℕ) :
    Ideal ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) where
  carrier := {a | v.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change v.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change v.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property v hv) zero_le).trans (by simpa using hb)

theorem generator_valuation (S : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (r : (S : Set (HeightOneSpectrum (𝓞 F))).integer F) (hr : r ≠ 0)
    (hspan : Ideal.span {r} = Ideal.map (algebraMap (𝓞 F) _) I)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    v.valuation F (r : F) = WithZero.exp (-(idealPrimeExponent v.asIdeal I : ℤ)) := by
  let n := idealPrimeExponent v.asIdeal I
  have hdvd (k : ℕ) : v.asIdeal ^ k ∣ I ↔ k ≤ n := by
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI]
    simp [n, idealPrimeExponent]
  have hIn : I ≤ v.asIdeal ^ n := Ideal.dvd_iff_le.mp ((hdvd n).mpr le_rfl)
  have hnot : ¬ I ≤ v.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, hdvd]; omega
  have hmap : Ideal.map (algebraMap (𝓞 F) _) I ≤ boundIdeal S v hv n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))
    rw [v.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem a n).mpr (hIn ha)
  have hrv : v.valuation F (r : F) ≤ WithZero.exp (-(n : ℤ)) := by
    apply hmap
    rw [← hspan]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨a, ha, han⟩ : ∃ a : 𝓞 F, a ∈ I ∧ a ∉ v.asIdeal ^ (n + 1) := by
    contrapose! hnot
    exact hnot
  have ham : algebraMap (𝓞 F) _ a ∈ Ideal.span ({r} : Set _) := by
    rw [hspan]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ham
  have hav : v.valuation F (a : F) ≤ v.valuation F (r : F) := by
    have hh := congrArg (fun t : (S : Set (HeightOneSpectrum (𝓞 F))).integer F => (t : F)) hy
    change (a : F) = (r : F) * (y : F) at hh
    rw [hh, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property v hv) zero_le).trans (by simp)
  have hrv' : ¬ v.valuation F (r : F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    intro h
    apply han
    apply (v.intValuation_le_pow_iff_mem a (n + 1)).mp
    rw [← v.valuation_of_algebraMap (K := F)]
    exact hav.trans h
  have hnz : v.valuation F (r : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (fun h => hr (Subtype.ext h))
  rw [← WithZero.exp_log hnz, WithZero.exp_le_exp] at hrv hrv'
  have he : WithZero.log (v.valuation F (r : F)) = -(n : ℤ) := by
    push_cast at hrv'
    omega
  rw [← WithZero.exp_log hnz, he]

theorem generator_completion_valuation (S : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (r : (S : Set (HeightOneSpectrum (𝓞 F))).integer F) (hr : r ≠ 0)
    (hspan : Ideal.span {r} = Ideal.map (algebraMap (𝓞 F) _) I)
    (a : Fˣ) (ha : (a : F) = (r : F))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    Valued.v (algebraMap F (v.adicCompletion F) (a : F)) =
      WithZero.exp (-(idealPrimeExponent v.asIdeal I : ℤ)) := by
  change Valued.v ((a : F) : v.adicCompletion F) = _
  rw [HeightOneSpectrum.adicCompletion.valued_coe, ha]
  exact generator_valuation S I hI r hr hspan v hv

end
end DedekindZetaZeroFree.SIntegerLocalization

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveCharactersByCRT
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical
open IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]

def CRTLocalHigherUnits (v : HeightOneSpectrum (𝓞 F)) (k : ℕ)
    (u : (v.adicCompletion F)ˣ) : Prop :=
  ∃ a : (v.adicCompletionIntegers F)ˣ,
    Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom a = u ∧
      (a : v.adicCompletionIntegers F) - 1 ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ^ k

theorem CRTLocalHigherUnits_zero_iff (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    CRTLocalHigherUnits F v 0 u ↔
      ∃ a : (v.adicCompletionIntegers F)ˣ,
        Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom a = u := by
  simp [CRTLocalHigherUnits]

def CRTIdealSupport (m : Ideal (𝓞 F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (idealPrimeSupport m).preimage
    HeightOneSpectrum.asIdeal (fun _ _ _ _ h => HeightOneSpectrum.ext h)

def CRTIntegralLocalUnit (v : HeightOneSpectrum (𝓞 F)) (α : 𝓞 F) (hα : α ≠ 0) :
    (v.adicCompletion F)ˣ :=
  Units.map (NumberField.FinitePlace.embedding v).toMonoidHom
    (Units.mk0 (α : F) (by exact_mod_cast hα))

open Valuation UniqueFactorizationMonoid

theorem CRT_completed_power_mem_iff (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (n : ℕ) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n ↔ a ∈ v.asIdeal ^ n := by
  obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
  let π := algebraMap (𝓞 F) (v.adicCompletionIntegers F) p
  have hπval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1) := by
    exact (v.valuedAdicCompletion_eq_valuation p).trans ((v.valuation_of_algebraMap p).trans hp)
  have hπunif : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer (π : v.adicCompletion F) := by
    rw [Valuation.IsUniformizer.iff, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (v.valuedAdicCompletion_surjective F)]
    exact hπval
  have hπirr : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hπunif.is_generator
  have heq := (HeightOneSpectrum.adicCompletionIntegers.integers F v).maximalIdeal_pow_eq_setOf_le_v_algebraMap_pow hπirr n
  change algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈ (↑(IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n) : Set _) ↔ _
  rw [heq]
  change Valued.v ((algebraMap (𝓞 F) (v.adicCompletion F)) a) ≤ Valued.v (π : v.adicCompletion F) ^ n ↔ _
  rw [hπval, ← WithZero.exp_nsmul]
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  have hval : Valued.v ((algebraMap (𝓞 F) (v.adicCompletion F)) a) = v.intValuation a :=
    (v.valuedAdicCompletion_eq_valuation (K := F) a).trans (v.valuation_of_algebraMap (K := F) a)
  rw [hval]
  exact v.intValuation_le_pow_iff_mem a n

theorem CRT_exists_smaller_exponent (m f : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hf : m < f) :
    ∃ v : ↥(CRTIdealSupport F m), idealPrimeExponent v.val.asIdeal f < idealPrimeExponent v.val.asIdeal m := by
  have hf0 : f ≠ ⊥ := ne_bot_of_le_ne_bot hm hf.le
  have hnot : ¬ normalizedFactors m ≤ normalizedFactors f := by
    intro h
    have hfm := Ideal.dvd_iff_le.mp ((dvd_iff_normalizedFactors_le_normalizedFactors hm hf0).mpr h)
    exact hf.not_ge hfm
  obtain ⟨p, hp⟩ : ∃ p, (normalizedFactors f).count p < (normalizedFactors m).count p := by
    simpa only [Multiset.le_iff_count, not_forall, not_le] using hnot
  have hpm : p ∈ normalizedFactors m := Multiset.count_pos.mp (by omega)
  have hprime := prime_of_normalized_factor p hpm
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
  have hv : v ∈ CRTIdealSupport F m := by
    simpa only [CRTIdealSupport, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hpm
  exact ⟨⟨v, hv⟩, hp⟩

private theorem CRT_power_criterion (v : HeightOneSpectrum (𝓞 F)) (b : v.adicCompletionIntegers F) (n : ℕ) :
 b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n ↔
 Valued.v (b : v.adicCompletion F) ≤ WithZero.exp (-(n : ℤ)) := by
 obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
 let π := algebraMap (𝓞 F) (v.adicCompletionIntegers F) p
 have hπval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1) :=
  (v.valuedAdicCompletion_eq_valuation p).trans ((v.valuation_of_algebraMap p).trans hp)
 have hπunif : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer (π : v.adicCompletion F) := by
  rw [Valuation.IsUniformizer.iff, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (v.valuedAdicCompletion_surjective F)]
  exact hπval
 have hπirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hπunif.is_generator
 have heq := (HeightOneSpectrum.adicCompletionIntegers.integers F v).maximalIdeal_pow_eq_setOf_le_v_algebraMap_pow hπirr n
 change b ∈ (↑(IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n) : Set _) ↔ _
 rw [heq]
 change Valued.v (b : v.adicCompletion F) ≤ Valued.v (π : v.adicCompletion F) ^ n ↔ _
 rw [hπval, ← WithZero.exp_nsmul]
 simp

theorem CRT_completed_residue_representative (v : HeightOneSpectrum (𝓞 F)) (b : v.adicCompletionIntegers F) (n : ℕ) :
 ∃ a : 𝓞 F, algebraMap (𝓞 F) (v.adicCompletionIntegers F) a - b ∈
 IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n := by
 obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
 let z : v.adicCompletion F := algebraMap (𝓞 F) (v.adicCompletion F) p ^ n
 have hz : Valued.v z = WithZero.exp (-(n : ℤ)) := by
  dsimp [z]
  rw [map_pow]
  have hp' : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) p) = WithZero.exp (-1) :=
   (v.valuedAdicCompletion_eq_valuation p).trans ((v.valuation_of_algebraMap p).trans hp)
  rw [hp', ← WithZero.exp_nsmul]
  simp
 have hopen : IsOpen {x : v.adicCompletion F | Valued.v (x - b) < Valued.v z} := by
  simpa only [Valuation.restrict_lt_iff, Set.preimage_setOf_eq, Pi.sub_apply, id_eq] using
   (Valued.isOpen_ball (v.adicCompletion F) (Valued.v.restrict z)).preimage
    (continuous_id.sub (continuous_const (y := (b : v.adicCompletion F))))
 obtain ⟨q, hq⟩ := (v.denseRange_algebraMap F).exists_mem_open hopen ⟨b, by simp [hz]⟩
 have hq' : Valued.v (algebraMap F (v.adicCompletion F) q - b) < WithZero.exp (-(n : ℤ)) := by simpa [hz] using hq
 have hn1 : WithZero.exp (-(n : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega
 have hqi : v.valuation F q ≤ 1 := by
  have hval : Valued.v (algebraMap F (v.adicCompletion F) q) = v.valuation F q := HeightOneSpectrum.adicCompletion.valued_coe F v q
  rw [← hval]
  have hb : Valued.v (b : v.adicCompletion F) ≤ 1 := b.2
  have heq : algebraMap F (v.adicCompletion F) q = (algebraMap F (v.adicCompletion F) q - b) + b := by ring
  rw [heq]
  exact (Valued.v.map_add _ _).trans (max_le (hq'.le.trans hn1) hb)
 obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hqi (Units.mk0 (WithZero.exp (-(n : ℤ))) (by simp))
 refine ⟨a, (CRT_power_criterion F v _ n).mpr ?_⟩
 have ha' : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a - algebraMap F (v.adicCompletion F) q) < WithZero.exp (-(n : ℤ)) := by
  have heq : algebraMap (𝓞 F) (v.adicCompletion F) a - algebraMap F (v.adicCompletion F) q =
   algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a - q) := by
   rw [_root_.map_sub, ← IsScalarTower.algebraMap_apply]
  rw [heq]
  exact (HeightOneSpectrum.adicCompletion.valued_coe F v (algebraMap (𝓞 F) F a - q)).symm ▸ ha
 change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a - b) ≤ _
 have heq : algebraMap (𝓞 F) (v.adicCompletion F) a - b =
  (algebraMap (𝓞 F) (v.adicCompletion F) a - algebraMap F (v.adicCompletion F) q) +
  (algebraMap F (v.adicCompletion F) q - b) := by ring
 rw [heq]
 exact (Valued.v.map_add _ _).trans (max_le ha'.le hq'.le)

theorem CRT_congruent_isUnit (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (hn : n ≠ 0)
 (a : v.adicCompletionIntegers F) (b : (v.adicCompletionIntegers F)ˣ)
 (hab : a - b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n) :
 IsUnit a := by
 by_contra ha
 have ha' : a ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
  simpa [IsLocalRing.mem_maximalIdeal] using ha
 have hd := Ideal.pow_le_self hn hab
 have hb : (b : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
  simpa using (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)).sub_mem ha' hd
 simpa [IsLocalRing.mem_maximalIdeal] using hb

theorem CRT_global_mem (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (a : 𝓞 F)
    (h : ∀ v ∈ CRTIdealSupport F I, a ∈ v.asIdeal ^ idealPrimeExponent v.asIdeal I) : a ∈ I := by
  have heq : I = (idealPrimeSupport I).inf (fun p => p ^ idealPrimeExponent p I) := by
    rw [IsDedekindDomain.inf_pow_eq_prod_of_prime]
    · symm
      exact (Finset.prod_multiset_count _).symm.trans (Ideal.prod_normalizedFactors_eq_self hI)
    · intro p hp
      exact prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    · intro p _ q _ hpq
      exact hpq
  rw [heq]
  rw [Finset.inf_eq_iInf]
  simp only [Submodule.mem_iInf]
  intro p hp
  have hprime := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
  apply h v
  simpa only [CRTIdealSupport, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using (Multiset.mem_toFinset.mp hp)

theorem CRT_global_coprime (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (a : 𝓞 F)
    (h : ∀ v ∈ CRTIdealSupport F I, a ∉ v.asIdeal) : Ideal.span {a} ⊔ I = ⊤ := by
  by_contra hne
  obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists (NumberField.RingOfIntegers.not_isField F) _).mp hne
  have hvI : I ≤ v.asIdeal := le_sup_right.trans hv
  have hvm : v ∈ CRTIdealSupport F I := by
    have hd : v.asIdeal ∣ I := Ideal.dvd_iff_le.mpr hvI
    have hp := (dvd_iff_normalizedFactors_le_normalizedFactors v.ne_bot hI).mp hd
    have hmem : v.asIdeal ∈ normalizedFactors I := (Multiset.subset_of_le hp) (by simp [normalizedFactors_irreducible v.irreducible, normalize_eq])
    simpa only [CRTIdealSupport, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using hmem
  exact h v hvm ((le_sup_left.trans hv) (Ideal.subset_span (by simp)))

theorem CRT_character_eq_of_congruence (v : HeightOneSpectrum (𝓞 F)) (e : ℕ)
    (χ : (v.adicCompletion F)ˣ →* ℂˣ)
    (hχ : ∀ u, CRTLocalHigherUnits F v e u → χ u = 1)
    (a b : (v.adicCompletionIntegers F)ˣ)
    (hab : (a : v.adicCompletionIntegers F) - b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ e) :
    χ (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom a) =
      χ (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom b) := by
  have hcong : ((a * b⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) - 1 ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ e := by
    have heq : ((a * b⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) - 1 =
      ((a : v.adicCompletionIntegers F) - b) * ↑(b⁻¹) := by simp [sub_mul]
    rw [heq]
    exact Ideal.mul_mem_right _ _ hab
  have hh := hχ _ ⟨a * b⁻¹, rfl, hcong⟩
  simpa only [map_mul, _root_.map_inv, mul_inv_eq_one] using hh

private theorem CRT_global_lift (m : Ideal (𝓞 F))
 (b : (v : ↥(CRTIdealSupport F m)) → (v.val.adicCompletionIntegers F)ˣ) :
 ∃ a : 𝓞 F, ∀ v : ↥(CRTIdealSupport F m),
 algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) a - b v ∈
 IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers F) ^ idealPrimeExponent v.val.asIdeal m := by
 choose x hx using fun v : ↥(CRTIdealSupport F m) =>
  CRT_completed_residue_representative F v.val (b v) (idealPrimeExponent v.val.asIdeal m)
 obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
  (s := CRTIdealSupport F m) HeightOneSpectrum.asIdeal
  (fun v => idealPrimeExponent v.asIdeal m) (fun v _ => v.prime)
  (fun v _ w _ h => fun heq => h (HeightOneSpectrum.ext heq)) x
 refine ⟨a, fun v => ?_⟩
 have hc := (CRT_completed_power_mem_iff F v.val (a - x v) _).mpr (ha v.val v.property)
 have hd := (IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers F) ^ idealPrimeExponent v.val.asIdeal m).add_mem hc (hx v)
 simpa only [_root_.map_sub, sub_add_sub_cancel] using hd

private theorem CRT_global_nonmembership (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F)
 (hu : IsUnit (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a)) : a ∉ v.asIdeal := by
 intro ha
 have hm := (CRT_completed_power_mem_iff F v a 1).mpr (by simpa using ha)
 have hm' : algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by simpa using hm
 simpa [IsLocalRing.mem_maximalIdeal, hu] using hm'

private theorem CRT_exponent_le (m f : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hf : m ≤ f) :
 ∀ v : HeightOneSpectrum (𝓞 F), idealPrimeExponent v.asIdeal f ≤ idealPrimeExponent v.asIdeal m := by
 have hf0 : f ≠ ⊥ := ne_bot_of_le_ne_bot hm hf
 have hn := (dvd_iff_normalizedFactors_le_normalizedFactors hf0 hm).mp (Ideal.dvd_iff_le.mpr hf)
 intro v
 exact (Multiset.le_iff_count.mp hn) _

private theorem CRT_support_subset (m f : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hf : m ≤ f) :
 CRTIdealSupport F f ⊆ CRTIdealSupport F m := by
 intro v hv
 have hf0 : f ≠ ⊥ := ne_bot_of_le_ne_bot hm hf
 have hn := (dvd_iff_normalizedFactors_le_normalizedFactors hf0 hm).mp (Ideal.dvd_iff_le.mpr hf)
 simp only [CRTIdealSupport, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] at hv ⊢
 exact Multiset.subset_of_le hn hv

theorem primitive_of_exact_local_exponents
    (htc : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : RayClassCharacter F m)
    (lambda : (v : ↥(CRTIdealSupport F m)) → (v.val.adicCompletion F)ˣ →* ℂˣ)
    (hcontinuous : ∀ v, Continuous (lambda v))
    (htrivial : ∀ v, ∀ u, CRTLocalHigherUnits F v.val (idealPrimeExponent v.val.asIdeal m) u →
      lambda v u = 1)
    (hexact : ∀ v, ∀ k < idealPrimeExponent v.val.asIdeal m,
      ∃ u, CRTLocalHigherUnits F v.val k u ∧ lambda v u ≠ 1)
    (hprincipal : ∀ (α : 𝓞 F) (hα : α ≠ 0), Ideal.span {α} ⊔ m = ⊤ →
      η (Ideal.span {α}) =
        (((∏ v : ↥(CRTIdealSupport F m),
          lambda v (CRTIntegralLocalUnit F v.val α hα)) : ℂˣ) : ℂ)⁻¹) :
    η.IsPrimitive := by
  letI := htc
  intro f hf
  obtain ⟨v₀, hv₀⟩ := CRT_exists_smaller_exponent F m f hm hf
  obtain ⟨u, ⟨c, hcu, hc⟩, hu⟩ := hexact v₀ _ hv₀
  let b : (v : ↥(CRTIdealSupport F m)) → (v.val.adicCompletionIntegers F)ˣ := fun v => by
    by_cases h : v = v₀
    · subst v; exact c
    · exact 1
  have hb₀ : b v₀ = c := by simp [b]
  have hbother : ∀ v, v ≠ v₀ → b v = 1 := by
    intro v hv; simp [b, hv]
  have hbcong : ∀ v : ↥(CRTIdealSupport F m),
      (b v : v.val.adicCompletionIntegers F) - 1 ∈
        IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers F) ^ idealPrimeExponent v.val.asIdeal f := by
    intro v
    by_cases hv : v = v₀
    · subst v; simpa only [hb₀] using hc
    · simp [hbother v hv]
  obtain ⟨a, ha⟩ := CRT_global_lift F m b
  have he : ∀ v : ↥(CRTIdealSupport F m), idealPrimeExponent v.val.asIdeal m ≠ 0 := by
    intro v
    apply Nat.ne_of_gt
    apply Multiset.count_pos.mpr
    simpa only [CRTIdealSupport, Finset.mem_preimage, idealPrimeSupport, Multiset.mem_toFinset] using v.property
  have hai : ∀ v : ↥(CRTIdealSupport F m),
      IsUnit (algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) a) := by
    intro v
    exact CRT_congruent_isUnit F v.val _ (he v) _ (b v) (ha v)
  have ha0 : a ≠ 0 := by
    intro hz
    have h := (hai v₀).ne_zero
    simp [hz] at h
  have haf : a - 1 ∈ f := by
    apply CRT_global_mem F f (ne_bot_of_le_ne_bot hm hf.le)
    intro v hv
    let w : ↥(CRTIdealSupport F m) := ⟨v, CRT_support_subset F m f hm hf.le hv⟩
    apply (CRT_completed_power_mem_iff F v (a - 1) _).mp
    have h1 := Ideal.pow_le_pow_right (CRT_exponent_le F m f hm hf.le v) (ha w)
    have h2 := (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ idealPrimeExponent v.asIdeal f).add_mem h1 (hbcong w)
    simpa only [_root_.map_sub, map_one, sub_add_sub_cancel] using h2
  have hcop : Ideal.span {a} ⊔ m = ⊤ := by
    apply CRT_global_coprime F m hm a
    intro v hv
    exact CRT_global_nonmembership F v a (hai ⟨v, hv⟩)
  let A : (v : ↥(CRTIdealSupport F m)) → (v.val.adicCompletionIntegers F)ˣ := fun v => (hai v).unit
  have hA : ∀ v, (A v : v.val.adicCompletionIntegers F) = algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) a := by
    intro v; exact IsUnit.unit_spec (hai v)
  have hmap : ∀ v, Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom (A v) = CRTIntegralLocalUnit F v.val a ha0 := by
    intro v
    apply Units.ext
    change ((A v : v.val.adicCompletionIntegers F) : v.val.adicCompletion F) = _
    rw [hA]
    rfl
  have hval : ∀ v, lambda v (CRTIntegralLocalUnit F v.val a ha0) =
      lambda v (Units.map (v.val.adicCompletionIntegers F).subtype.toMonoidHom (b v)) := by
    intro v
    rw [← hmap]
    apply CRT_character_eq_of_congruence F v.val _ (lambda v) (htrivial v)
    simpa only [hA] using ha v
  have hprod : (∏ v : ↥(CRTIdealSupport F m), lambda v (CRTIntegralLocalUnit F v.val a ha0)) = lambda v₀ u := by
    rw [Finset.prod_eq_single v₀]
    · rw [hval, hb₀, hcu]
    · intro v _ hv
      rw [hval, hbother v hv, map_one, map_one]
    · simp
  refine ⟨a, ha0, haf, ?_, hcop, ?_⟩
  · intro φ
    exfalso
    apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ)
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext z
    simp [NumberField.ComplexEmbedding.conjugate]
  · rw [hprincipal a ha0 hcop, hprod]
    intro h
    apply hu
    apply Units.ext
    simpa only [inv_eq_one, Units.val_one] using h

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.Counting.NormSeries
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

def normBoundedIdeals (F : Type) [Field F] [NumberField F] (X : ℝ) :
    Set (NonzeroIdeal F) :=
  { I | idealNorm I.val ≤ X }

def normDyadicIdeals (F : Type) [Field F] [NumberField F] (C : ℝ) :
    Set (NonzeroIdeal F) :=
  { I | C ≤ idealNorm I.val ∧ idealNorm I.val < 2 * C }

def idealHarmonicSum (A : Set (NonzeroIdeal F)) (X : ℝ) : ℝ :=
  ∑' I : ↥(A ∩ normBoundedIdeals F X), (idealNorm I.val.val)⁻¹

def idealDyadicHarmonicSum (A : Set (NonzeroIdeal F)) (C : ℝ) : ℝ :=
  ∑' I : ↥(A ∩ normDyadicIdeals F C), (idealNorm I.val.val)⁻¹

theorem normBoundedIdeals_finite (F : Type) [Field F] [NumberField F] (X : ℝ) :
    (normBoundedIdeals F X).Finite := by
  refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌈X⌉₊).preimage
    Subtype.val_injective.injOn).subset ?_
  intro I hI
  exact_mod_cast (show (Ideal.absNorm I.val : ℝ) ≤ (⌈X⌉₊ : ℝ) from
    hI.trans (Nat.le_ceil X))

theorem normBoundedIdealSubset_finite (A : Set (NonzeroIdeal F)) (X : ℝ) :
    (A ∩ normBoundedIdeals F X).Finite := by
  exact (normBoundedIdeals_finite F X).subset Set.inter_subset_right

theorem normDyadicIdealSubset_finite (A : Set (NonzeroIdeal F)) (C : ℝ) :
    (A ∩ normDyadicIdeals F C).Finite := by
  exact (normBoundedIdeals_finite F (2 * C)).subset (fun I hI => hI.2.2.le)

namespace CountsProof
variable {F : Type} [Field F] [NumberField F]
private theorem linear : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
    ((normBoundedIdeals F X).ncard : ℝ) ≤ K * X := by
  have ht := (NumberField.Ideal.tendsto_norm_le_div_atTop F).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨3 * (max B 1), by positivity, ?_⟩
  intro X hX
  have hfin := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌈X⌉₊
  have hc : (normBoundedIdeals F X).ncard ≤
      {I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌈X⌉₊}.ncard :=
    Set.ncard_le_ncard_of_injOn Subtype.val (fun I hI => by
      change Ideal.absNorm I.val ≤ ⌈X⌉₊
      exact_mod_cast (show (Ideal.absNorm I.val : ℝ) ≤ (⌈X⌉₊ : ℝ) from hI.trans (Nat.le_ceil X))) Subtype.val_injective.injOn hfin
  have hceil : 0 < (⌈X⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (hX.trans (Nat.le_ceil X))
  have hn := hB (Set.mem_range_self ⌈X⌉₊)
  simp only [Function.comp_apply, Nat.card_coe_set_eq] at hn
  have hn' : ({I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌈X⌉₊}.ncard : ℝ) ≤
      B * (⌈X⌉₊ : ℝ) := by
    apply (div_le_iff₀ hceil).mp
    have he : {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ (⌈X⌉₊ : ℝ)} =
        ↥{I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌈X⌉₊} := by simp only [Nat.cast_le]; rfl
    rw [he, Nat.card_coe_set_eq] at hn
    exact hn
  have hcX : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
    linarith
  calc _ ≤ ({I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌈X⌉₊}.ncard : ℝ) := by exact_mod_cast hc
       _ ≤ max B 1 * (⌈X⌉₊ : ℝ) := hn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hceil.le)
       _ ≤ max B 1 * (2 * X) := mul_le_mul_of_nonneg_left hcX (by positivity)
       _ ≤ 3 * max B 1 * X := by nlinarith [le_max_right B 1]
private theorem norm_pos (I : NonzeroIdeal F) : 0 < Ideal.absNorm I.val :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property)

private theorem weighted (K : ℝ)
    (hK : ∀ X : ℝ, 1 ≤ X → ((normBoundedIdeals F X).ncard : ℝ) ≤ K * X)
    (u : Finset (NonzeroIdeal F)) (N : ℕ)
    (hN : ∀ I ∈ u, Ideal.absNorm I.val ≤ N)
    (g : ℕ → ℝ) (hg0 : 0 ≤ g) (hg : Antitone g) :
    ∑ I ∈ u, g (Ideal.absNorm I.val - 1) ≤ K * ∑ i ∈ Finset.range N, g i := by
  let f : ℕ → ℝ := fun i => ((u.filter (fun I => Ideal.absNorm I.val - 1 = i)).card : ℝ)
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, f i =
      ((u.filter (fun I => Ideal.absNorm I.val - 1 < k)).card : ℝ) := by
    simp only [f, ← Finset.sum_boole]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I hI
    simp
  have hfc (k : ℕ) (hk : k ≤ N) : ∑ i ∈ Finset.range k, f i ≤
      ∑ i ∈ Finset.range k, K := by
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    by_cases hk0 : k = 0
    · simp [hk0]
    have hsub : (↑(u.filter (fun I => Ideal.absNorm I.val - 1 < k)) : Set (NonzeroIdeal F)) ⊆
        normBoundedIdeals F k := by
      intro I hI
      have hi := (Finset.mem_filter.mp hI).2
      have hp := norm_pos I
      change (Ideal.absNorm I.val : ℝ) ≤ (k : ℝ)
      exact_mod_cast (show Ideal.absNorm I.val ≤ k by omega)
    have hc := Set.ncard_le_ncard hsub (normBoundedIdeals_finite F k)
    have hb := hK k (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk0))
    exact (by exact_mod_cast hc : ((u.filter (fun I => Ideal.absNorm I.val - 1 < k)).card : ℝ) ≤
      ((normBoundedIdeals F k).ncard : ℝ)).trans hb
  have he : ∑ I ∈ u, g (Ideal.absNorm I.val - 1) = ∑ i ∈ Finset.range N, f i * g i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : NonzeroIdeal F => Ideal.absNorm I.val - 1)
      (t := Finset.range N) (fun I hI => Finset.mem_range.mpr (by have := hN I hI; have := norm_pos I; omega))]
    apply Finset.sum_congr rfl
    intro i hi
    calc ∑ I ∈ u with Ideal.absNorm I.val - 1 = i, g (Ideal.absNorm I.val - 1)
        = ∑ I ∈ u with Ideal.absNorm I.val - 1 = i, g i := by
            apply Finset.sum_congr rfl
            intro I hI
            rw [(Finset.mem_filter.mp hI).2]
         _ = f i * g i := by simp [f, nsmul_eq_mul]
  rw [he, Finset.mul_sum]
  exact Finset.sum_mul_le_sum_mul_of_sum_range_le hfc hg0 (hg.antitoneOn _)
private theorem summable_norm (s : ℝ) (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal F => Real.rpow (idealNorm I.val) (-s)) := by
  obtain ⟨K, hK0, hK⟩ := linear (F := F)
  let g : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) ^ (-s)
  have hg0 : 0 ≤ g := fun i => Real.rpow_nonneg (by positivity) _
  have hg : Antitone g := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij) (by linarith)
  have hgs : Summable g := by
    exact (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective (fun i j h => by omega)
  apply summable_of_sum_le (c := K * ∑' i, g i)
    (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro u
  have hw := weighted K hK u (u.sup (fun I => Ideal.absNorm I.val))
    (fun I hI => Finset.le_sup (f := fun J : NonzeroIdeal F => Ideal.absNorm J.val) hI) g hg0 hg
  have he : (fun I : NonzeroIdeal F => g (Ideal.absNorm I.val - 1)) =
      (fun I : NonzeroIdeal F => Real.rpow (idealNorm I.val) (-s)) := by
    funext I
    simp only [g, idealNorm, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (norm_pos I).ne')]
    rfl
  rw [he] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (hgs.sum_le_tsum (Finset.range _) (fun i _ => hg0 i)) hK0.le)
private theorem harmonic_bound (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ X : ℝ, 1 ≤ X → ((normBoundedIdeals F X).ncard : ℝ) ≤ K * X)
    (A : Set (NonzeroIdeal F)) (X : ℝ) (hX : 1 ≤ X) :
    idealHarmonicSum A X ≤ K * (1 + Real.log X) := by
  let u := (normBoundedIdealSubset_finite A X).toFinset
  have hg : Antitone (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) := by
    intro i j hij
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hij)
  have hw := weighted K hK u ⌊X⌋₊ (fun I hI => by
    have hb : idealNorm I.val ≤ X := ((Set.Finite.mem_toFinset _).mp hI).2
    exact (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr hb)
    (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) (fun i => by positivity) hg
  have he : ∑ I ∈ u, ((Ideal.absNorm I.val - 1 + 1 : ℕ) : ℝ)⁻¹ = idealHarmonicSum A X := by
    simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (norm_pos _).ne')]
    haveI := (normBoundedIdealSubset_finite A X).fintype
    rw [idealHarmonicSum, tsum_fintype]
    exact (Finset.sum_subtype u (fun I => (Set.Finite.mem_toFinset _)) (fun I => (idealNorm I.val)⁻¹))
  rw [he] at hw
  have hsum : (∑ i ∈ Finset.range ⌊X⌋₊, ((i + 1 : ℕ) : ℝ)⁻¹) = (harmonic ⌊X⌋₊ : ℝ) := by
    simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [hsum] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log X hX) hK0.le)

private theorem dyadic_bound (K : ℝ) (hK0 : 0 < K)
    (hK : ∀ X : ℝ, 1 ≤ X → ((normBoundedIdeals F X).ncard : ℝ) ≤ K * X)
    (A : Set (NonzeroIdeal F)) (C : ℝ) (hC : 1 ≤ C) :
    idealDyadicHarmonicSum A C ≤ 2 * K := by
  haveI := (normDyadicIdealSubset_finite A C).fintype
  have hc0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hb : ((A ∩ normDyadicIdeals F C).ncard : ℝ) ≤ K * (2 * C) := by
    have hc := Set.ncard_le_ncard (s := A ∩ normDyadicIdeals F C)
      (t := normBoundedIdeals F (2 * C)) (fun I hI => hI.2.2.le)
      (normBoundedIdeals_finite F (2 * C))
    have hc' : ((A ∩ normDyadicIdeals F C).ncard : ℝ) ≤ ((normBoundedIdeals F (2 * C)).ncard : ℝ) := by exact_mod_cast hc
    exact hc'.trans (hK (2 * C) (by linarith))
  calc idealDyadicHarmonicSum A C
      ≤ ∑' I : ↥(A ∩ normDyadicIdeals F C), C⁻¹ := by
        rw [idealDyadicHarmonicSum, tsum_fintype, tsum_fintype]
        exact Finset.sum_le_sum (fun I _ =>
          (inv_le_inv₀ (hc0.trans_le I.property.2.1) hc0).mpr I.property.2.1)
    _ = ((A ∩ normDyadicIdeals F C).ncard : ℝ) * C⁻¹ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    _ ≤ K * (2 * C) * C⁻¹ := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hc0.le)
    _ = 2 * K := by field_simp
private theorem all_bounds :
    ∃ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ A : Set (NonzeroIdeal F),
      (∀ X : ℝ, 1 ≤ X → ((A ∩ normBoundedIdeals F X).ncard : ℝ) ≤ K * X) ∧
      (∀ C : ℝ, 1 ≤ C → idealDyadicHarmonicSum A C ≤ 2 * K) ∧
      (∀ X : ℝ, 1 ≤ X → idealHarmonicSum A X ≤ K' * Real.log (2 * X)) := by
  obtain ⟨K, hK0, hK⟩ := linear (F := F)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, K * (1 + (Real.log 2)⁻¹), hK0, by positivity, ?_⟩
  intro A
  refine ⟨?_, dyadic_bound K hK0 hK A, ?_⟩
  · intro X hX
    have hc := Set.ncard_le_ncard (s := A ∩ normBoundedIdeals F X) Set.inter_subset_right (normBoundedIdeals_finite F X)
    exact (Nat.cast_le.mpr hc).trans (hK X hX)
  · intro X hX
    refine (harmonic_bound K hK0 hK A X hX).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)]
    have hx : 0 ≤ Real.log X := Real.log_nonneg hX
    have hinv := mul_inv_cancel₀ hl.ne'
    nlinarith [mul_nonneg (inv_nonneg.mpr hl.le) hx]
end CountsProof

theorem ideal_counting_harmonic_bounds (F : Type) [Field F] [NumberField F] :
    ∃ K K' : ℝ, 0 < K ∧ 0 < K' ∧
      ∀ A : Set (NonzeroIdeal F),
        (∀ X : ℝ, 1 ≤ X →
          ((A ∩ normBoundedIdeals F X).ncard : ℝ) ≤ K * X) ∧
        (∀ C : ℝ, 1 ≤ C → idealDyadicHarmonicSum A C ≤ 2 * K) ∧
        (∀ X : ℝ, 1 ≤ X → idealHarmonicSum A X ≤ K' * Real.log (2 * X)) := by
  exact CountsProof.all_bounds

theorem ideal_norm_rpow_summable (F : Type) [Field F] [NumberField F]
    (s : ℝ) (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal F => Real.rpow (idealNorm I.val) (-s)) := by
  exact CountsProof.summable_norm s hs

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ExteriorEulerProducts.PrimeExponentCoordinates
section






namespace DedekindZetaZeroFree.ExteriorEulerPrimeIndex
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]

def exteriorPrimeRawIndex (cS : Ideal (𝓞 F)) :=
  {p : ExteriorIdeal cS // Prime p.val}

def rawOne (cS : Ideal (𝓞 F)) : ExteriorIdeal cS := ⟨⊤, by simp⟩

def rawMul {cS : Ideal (𝓞 F)} (I J : ExteriorIdeal cS) : ExteriorIdeal cS :=
  ⟨I.val * J.val, mul_ne_zero I.property.1 J.property.1,
    by rw [Ideal.mul_sup_eq_of_coprime_left I.property.2]; exact J.property.2⟩

def rawPow {cS : Ideal (𝓞 F)} (I : ExteriorIdeal cS) (k : ℕ) : ExteriorIdeal cS :=
  ⟨I.val ^ k, pow_ne_zero k I.property.1, Ideal.pow_sup_eq_top I.property.2⟩

def primeEmbedding {cS : Ideal (𝓞 F)} :
    exteriorPrimeRawIndex cS ↪ Ideal (𝓞 F) where
  toFun p := p.val.val
  inj' := by
    intro p q h
    exact Subtype.ext (Subtype.ext h)

def rawExponent {cS : Ideal (𝓞 F)} (I : ExteriorIdeal cS) :
    exteriorPrimeRawIndex cS →₀ ℕ :=
  Finsupp.comapDomain primeEmbedding (factorization I.val) primeEmbedding.injective.injOn

private theorem factor_support {cS : Ideal (𝓞 F)} (I : ExteriorIdeal cS) :
    ↑(factorization I.val).support ⊆ Set.range (primeEmbedding (cS := cS)) := by
  intro p hp
  have hm : p ∈ UniqueFactorizationMonoid.normalizedFactors I.val := by
    have hp' : p ∈ (factorization I.val).support := hp
    simpa only [support_factorization, Multiset.mem_toFinset] using hp'
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm
  have hc : p ⊔ cS = ⊤ := top_unique (I.property.2 ▸
    sup_le_sup_right (Ideal.dvd_iff_le.mp hd) cS)
  exact ⟨⟨⟨p, (UniqueFactorizationMonoid.prime_of_normalized_factor p hm).ne_zero, hc⟩,
    UniqueFactorizationMonoid.prime_of_normalized_factor p hm⟩, rfl⟩

def fromExponent {cS : Ideal (𝓞 F)}
    (v : exteriorPrimeRawIndex cS →₀ ℕ) : ExteriorIdeal cS :=
  ⟨(v.toMultiset.map primeEmbedding).prod, by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp h
    exact p.property.ne_zero hp,
    by
      rw [sup_comm]
      apply Ideal.sup_multiset_prod_eq_top
      intro p hp
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
      exact sup_comm q.val.val cS ▸ q.val.property.2⟩

private theorem factorization_fromExponent {cS : Ideal (𝓞 F)}
    (v : exteriorPrimeRawIndex cS →₀ ℕ) :
    factorization (fromExponent v).val = v.embDomain primeEmbedding := by
  unfold factorization fromExponent
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_of_prime]
  · rw [Finsupp.toMultiset_map, Finsupp.toMultiset_toFinsupp]
    exact (Finsupp.embDomain_eq_mapDomain _ _).symm
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
    exact q.property

theorem rawExponent_bijective (cS : Ideal (𝓞 F)) :
    Function.Bijective (rawExponent (cS := cS)) := by
  constructor
  · intro I J h
    apply Subtype.ext
    apply associated_iff_eq.mp
    apply associated_of_factorization_eq _ _ I.property.1 J.property.1
    have hi := Finsupp.embDomain_comapDomain (factor_support I)
    have hj := Finsupp.embDomain_comapDomain (factor_support J)
    exact hi.symm.trans ((congrArg (Finsupp.embDomain primeEmbedding) h).trans hj)
  · intro v
    refine ⟨fromExponent v, ?_⟩
    ext p
    simp only [rawExponent, Finsupp.comapDomain_apply, factorization_fromExponent,
      Finsupp.embDomain_apply_self]

def exponentEquiv (cS : Ideal (𝓞 F)) :
    ExteriorIdeal cS ≃ (exteriorPrimeRawIndex cS →₀ ℕ) :=
  Equiv.ofBijective rawExponent (rawExponent_bijective cS)

private theorem fromExponent_zero {cS : Ideal (𝓞 F)} :
    fromExponent (0 : exteriorPrimeRawIndex cS →₀ ℕ) = rawOne cS := by
  apply Subtype.ext
  simp [fromExponent, rawOne]

private theorem fromExponent_single {cS : Ideal (𝓞 F)}
    (p : exteriorPrimeRawIndex cS) (k : ℕ) :
    fromExponent (Finsupp.single p k) = rawPow p.val k := by
  apply Subtype.ext
  simp only [fromExponent, rawPow, Finsupp.toMultiset_single, Multiset.map_nsmul,
    Multiset.map_singleton, Multiset.prod_nsmul, Multiset.prod_singleton]
  rfl

private theorem fromExponent_add {cS : Ideal (𝓞 F)}
    (v w : exteriorPrimeRawIndex cS →₀ ℕ) :
    fromExponent (v + w) = rawMul (fromExponent v) (fromExponent w) := by
  apply Subtype.ext
  simp [fromExponent, rawMul, Finsupp.toMultiset_add]

private theorem fromExponent_coprime {cS : Ideal (𝓞 F)}
    (p : exteriorPrimeRawIndex cS) (v : exteriorPrimeRawIndex cS →₀ ℕ)
    (hp : p ∉ v.support) (k : ℕ) :
    (rawPow p.val k).val ⊔ (fromExponent v).val = ⊤ := by
  apply Ideal.pow_sup_eq_top
  apply Ideal.sup_multiset_prod_eq_top
  intro q hq
  obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.mp hq
  have hne : p.val.val ≠ q'.val.val := by
    intro h
    have he : p = q' := primeEmbedding.injective h
    exact hp (he ▸ (Finsupp.mem_toMultiset v q').mp hq')
  exact (Ideal.isPrime_of_prime p.property).isMaximal p.property.ne_zero |>.coprime_of_ne
    ((Ideal.isPrime_of_prime q'.property).isMaximal q'.property.ne_zero) hne

theorem coefficient_factorization {cS : Ideal (𝓞 F)}
    (f : ExteriorIdeal cS → ℂ)
    (h1 : f (rawOne cS) = 1)
    (hmul : ∀ I J : ExteriorIdeal cS, I.val ⊔ J.val = ⊤ →
      f (rawMul I J) = f I * f J)
    (hpow : ∀ (p : exteriorPrimeRawIndex cS) (k : ℕ),
      f (rawPow p.val k) = f p.val ^ k)
    (I : ExteriorIdeal cS) :
    f I = (rawExponent I).prod (fun p k => f p.val ^ k) := by
  have hv (v : exteriorPrimeRawIndex cS →₀ ℕ) :
      f (fromExponent v) = v.prod (fun p k => f p.val ^ k) := by
    induction v using Finsupp.induction with
    | zero => simpa only [fromExponent_zero, Finsupp.prod_zero_index] using h1
    | @single_add p k v hp hk ih =>
      rw [fromExponent_add, fromExponent_single,
        hmul _ _ (fromExponent_coprime p v hp k), hpow, ih]
      rw [Finsupp.prod_add_index' (fun (p : exteriorPrimeRawIndex cS) => pow_zero (f p.val))
        (fun (p : exteriorPrimeRawIndex cS) m n => pow_add (f p.val) m n),
        Finsupp.prod_single_index]
      exact pow_zero _
  have he : fromExponent (rawExponent I) = I := by
    apply Subtype.ext
    apply associated_iff_eq.mp
    apply associated_of_factorization_eq _ _ (fromExponent _).property.1 I.property.1
    rw [factorization_fromExponent]
    exact Finsupp.embDomain_comapDomain (factor_support I)
  simpa only [he] using hv (rawExponent I)

end
end DedekindZetaZeroFree.ExteriorEulerPrimeIndex

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PowerfulSquarefreeFactorization
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

theorem unique_coprime_powerful_squarefree_decomposition
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    ∃! hd : NonzeroIdeal F × NonzeroIdeal F,
      m = hd.1.val * hd.2.val ∧ Powerful hd.1.val ∧
        Squarefree hd.2.val ∧ hd.1.val ⊔ hd.2.val = ⊤ := by
  classical
  let t := UniqueFactorizationMonoid.normalizedFactors m
  let H := t.filter (fun p => t.count p ≠ 1)
  let D := t.filter (fun p => t.count p = 1)
  let h := H.prod
  let d := D.prod
  have hH : H ⊆ UniqueFactorizationMonoid.normalizedFactors m := Multiset.filter_subset _ _
  have hD : D ⊆ UniqueFactorizationMonoid.normalizedFactors m := Multiset.filter_subset _ _
  have hh0 : h ≠ 0 := Multiset.prod_ne_zero (fun hz =>
    (UniqueFactorizationMonoid.prime_of_normalized_factor 0 (hH hz)).ne_zero rfl)
  have hd0 : d ≠ 0 := Multiset.prod_ne_zero (fun hz =>
    (UniqueFactorizationMonoid.prime_of_normalized_factor 0 (hD hz)).ne_zero rfl)
  have hhf : UniqueFactorizationMonoid.normalizedFactors h = H :=
    UniqueFactorizationMonoid.normalizedFactors_prod_eq_self_of_subset hH
  have hdf : UniqueFactorizationMonoid.normalizedFactors d = D :=
    UniqueFactorizationMonoid.normalizedFactors_prod_eq_self_of_subset hD
  have hhc : ∀ p, idealPrimeExponent p h = if t.count p ≠ 1 then t.count p else 0 := by
    intro p
    simp only [idealPrimeExponent, hhf, H, Multiset.count_filter]
  have hdc : ∀ p, idealPrimeExponent p d = if t.count p = 1 then t.count p else 0 := by
    intro p
    simp only [idealPrimeExponent, hdf, D, Multiset.count_filter]
  have hfac : m = h * d := by
    have ht : H + D = t := by
      simpa only [H, D, not_not] using Multiset.filter_add_not (fun p => t.count p ≠ 1) t
    have heq := UniqueFactorizationMonoid.prod_normalizedFactors_eq hm
    rw [normalize_eq] at heq
    calc
      m = t.prod := heq.symm
      _ = (H + D).prod := congrArg Multiset.prod ht.symm
      _ = h * d := Multiset.prod_add _ _
  have hpower : Powerful h := by
    intro p hp
    rw [hhc]
    split_ifs with hc
    · omega
    · exact Or.inl rfl
  have dsq : Squarefree d := by
    apply (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hd0).mpr
    apply Multiset.nodup_iff_count_le_one.mpr
    intro p
    change idealPrimeExponent p d ≤ 1
    rw [hdc]
    split_ifs <;> omega
  have hrel : IsRelPrime h d := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hh0).mpr
    intro p hph hpd hp
    have hpmh := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hh0).mpr
      ⟨hp.irreducible, normalize_eq p, hph⟩
    have hpmd := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hd0).mpr
      ⟨hp.irreducible, normalize_eq p, hpd⟩
    rw [hhf] at hpmh
    rw [hdf] at hpmd
    exact (Multiset.mem_filter.mp hpmh).2 (Multiset.mem_filter.mp hpmd).2
  have hcop : h ⊔ d = ⊤ := by
    simpa only [Ideal.gcd_eq_sup, Ideal.one_eq_top] using
      (gcd_isUnit_iff_isRelPrime.mpr hrel).eq_one
  refine ⟨(⟨h, hh0⟩, ⟨d, hd0⟩), ⟨hfac, hpower, dsq, hcop⟩, ?_⟩
  rintro ⟨⟨h', hh'⟩, ⟨d', hd'⟩⟩ ⟨hfac', hpower', dsq', hcop'⟩
  have dc' := Multiset.nodup_iff_count_le_one.mp
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hd').mp dsq')
  have hdis := UniqueFactorizationMonoid.disjoint_normalizedFactors
    ((Ideal.isCoprime_iff_sup_eq.mpr hcop').isRelPrime)
  have hc' : ∀ p, idealPrimeExponent p h' = idealPrimeExponent p h ∧
      idealPrimeExponent p d' = idealPrimeExponent p d := by
    intro p
    have he : t.count p = idealPrimeExponent p h' + idealPrimeExponent p d' := by
      change idealPrimeExponent p m = _
      rw [hfac']
      simp only [idealPrimeExponent,
        UniqueFactorizationMonoid.normalizedFactors_mul hh' hd', Multiset.count_add]
    have hdle : idealPrimeExponent p d' ≤ 1 := dc' p
    have hdz : idealPrimeExponent p h' = 0 ∨ idealPrimeExponent p d' = 0 := by
      by_cases hz : idealPrimeExponent p h' = 0
      · exact Or.inl hz
      · right
        apply Multiset.count_eq_zero_of_notMem
        exact Multiset.disjoint_left.mp hdis
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero hz))
    rw [hhc, hdc]
    by_cases ht0 : t.count p = 0
    · simp only [ht0, ne_eq, Nat.zero_ne_one, not_false_eq_true, if_true, if_false]
      omega
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero ht0))
    have hpp : idealPrimeExponent p h' = 0 ∨ 2 ≤ idealPrimeExponent p h' := hpower' p hp
    by_cases ht1 : t.count p = 1
    · simp only [ht1, ne_eq, not_true_eq_false, if_false, if_true]
      omega
    · simp only [ht1, ne_eq, not_false_eq_true, if_true, if_false]
      omega
  have heq : h' = h := associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hh' hh0).mpr
      (Multiset.ext.mpr fun p => (hc' p).1))
  have deq : d' = d := associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hd' hd0).mpr
      (Multiset.ext.mpr fun p => (hc' p).2))
  exact Prod.ext (Subtype.ext heq) (Subtype.ext deq)

theorem exterior_of_powerful_squarefree_factorization
    {cS m h d : Ideal (𝓞 F)}
    (hm : m ⊔ cS = ⊤) (hmd : m = h * d) :
    h ⊔ cS = ⊤ ∧ d ⊔ cS = ⊤ := by
  constructor
  · apply top_unique
    rw [← hm, hmd]
    exact sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right
  · apply top_unique
    rw [← hm, hmd]
    exact sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right

theorem squarefree_radical_divisor_pow_two_le_powerful
    (h : Ideal (𝓞 F)) (hh : h ≠ ⊥) (hpower : Powerful h)
    (f : Ideal (𝓞 F)) (hf : Squarefree f)
    (hdiv : f ∣ idealRadical h) :
    f ^ 2 ∣ h ∧ idealNorm f ^ 2 ≤ idealNorm h := by
  have hr := idealRadical_squarefree_nonzero h hh
  have hf0 : f ≠ 0 := ne_zero_of_dvd_ne_zero hr.2 hdiv
  have hcounts := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    hf0 hr.2).mp hdiv
  have hsq := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf0).mp hf
  have hpow : f ^ 2 ∣ h := by
    apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hf0) hh).mpr
    apply Multiset.le_iff_count.mpr
    intro p
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    by_cases hp0 : (UniqueFactorizationMonoid.normalizedFactors f).count p = 0
    · simp [hp0]
    have hpmem := Multiset.count_pos.mp (Nat.pos_of_ne_zero hp0)
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor p hpmem
    have hrad : 0 < idealPrimeExponent p (idealRadical h) :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hp0) ((Multiset.le_iff_count.mp hcounts) p)
    rw [idealPrimeExponent_radical h hh p hp] at hrad
    have hph : p ∈ idealPrimeSupport h := by
      by_contra hn
      simp [hn] at hrad
    have hhpos : 0 < idealPrimeExponent p h := by
      exact Multiset.count_pos.mpr (by simpa only [idealPrimeSupport, Multiset.mem_toFinset] using hph)
    have he := (hpower p hp).resolve_left (Nat.ne_of_gt hhpos)
    have hc := (Multiset.nodup_iff_count_le_one.mp hsq) p
    change 2 * (UniqueFactorizationMonoid.normalizedFactors f).count p ≤ idealPrimeExponent p h
    omega
  refine ⟨hpow, ?_⟩
  have hn : Ideal.absNorm (f ^ 2) ≤ Ideal.absNorm h :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hh))
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hpow))
  have hn' : (Ideal.absNorm (f ^ 2) : ℝ) ≤ (Ideal.absNorm h : ℝ) := by exact_mod_cast hn
  simpa [idealNorm, map_pow] using hn'

theorem unique_powerful_square_cube_decomposition
    (h : Ideal (𝓞 F)) (hh : h ≠ ⊥) (hpower : Powerful h) :
    ∃! rs : NonzeroIdeal F × NonzeroIdeal F,
      h = rs.1.val ^ 2 * rs.2.val ^ 3 ∧ Squarefree rs.2.val := by
  classical
  obtain ⟨e, s, hes, hs⟩ := exists_sq_mul_squarefree h
  have he0 : e ≠ 0 := by intro he; simp [he] at hes; exact hh hes.symm
  have hs0 : s ≠ 0 := by intro he; simp [he] at hes; exact hh hes.symm
  have hscount := Multiset.nodup_iff_count_le_one.mp
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs0).mp hs)
  have hse : s ∣ e := by
    apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hs0 he0).mpr
    apply Multiset.le_iff_count.mpr
    intro p
    by_cases hp0 : (UniqueFactorizationMonoid.normalizedFactors s).count p = 0
    · simp [hp0]
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.count_pos.mp (Nat.pos_of_ne_zero hp0))
    have hc := hscount p
    have hpc := hpower p hp
    have hexp : idealPrimeExponent p h =
        2 * (UniqueFactorizationMonoid.normalizedFactors e).count p +
        (UniqueFactorizationMonoid.normalizedFactors s).count p := by
      rw [← hes]
      simp [idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_mul
        (pow_ne_zero _ he0) hs0, Multiset.count_nsmul]
    rw [hexp] at hpc
    omega
  obtain ⟨r, her⟩ := hse
  have hr0 : r ≠ 0 := by intro hr; simp [hr] at her; exact he0 her
  have hfactor : h = r ^ 2 * s ^ 3 := by
    rw [← hes, her]
    ring
  refine ⟨(⟨r, hr0⟩, ⟨s, hs0⟩), ⟨hfactor, hs⟩, ?_⟩
  rintro ⟨⟨r', hr'⟩, ⟨s', hs'⟩⟩ ⟨hfactor', hsq'⟩
  have hscount' := Multiset.nodup_iff_count_le_one.mp
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs').mp hsq')
  have hcount : ∀ p : Ideal (𝓞 F),
      (UniqueFactorizationMonoid.normalizedFactors r').count p =
        (UniqueFactorizationMonoid.normalizedFactors r).count p ∧
      (UniqueFactorizationMonoid.normalizedFactors s').count p =
        (UniqueFactorizationMonoid.normalizedFactors s).count p := by
    intro p
    have hexp := congrArg (fun I => idealPrimeExponent p I) (hfactor'.symm.trans hfactor)
    simp only [idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hr') (pow_ne_zero _ hs'),
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hr0) (pow_ne_zero _ hs0),
      UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_add,
      Multiset.count_nsmul] at hexp
    have hc := hscount p
    have hc' := hscount' p
    omega
  have hre : r' = r := associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hr' hr0).mpr
      (Multiset.ext.mpr fun p => (hcount p).1))
  have hse' : s' = s := associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hs' hs0).mpr
      (Multiset.ext.mpr fun p => (hcount p).2))
  exact Prod.ext (Subtype.ext hre) (Subtype.ext hse')

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.Counting.PowerfulIdeals
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

def normPowerfulIdeals (F : Type) [Field F] [NumberField F] (X : ℝ) :
    Set (NonzeroIdeal F) :=
  { h | Powerful h.val ∧ idealNorm h.val < X }

def exteriorPowerfulDyad (cS : Ideal (𝓞 F)) (P : ℝ) : Set (ExteriorIdeal cS) :=
  { h | Powerful h.val ∧ P ≤ idealNorm h.val ∧ idealNorm h.val < 2 * P }

theorem normPowerfulIdeals_finite (F : Type) [Field F] [NumberField F] (X : ℝ) :
    (normPowerfulIdeals F X).Finite := by
  exact (normBoundedIdeals_finite F X).subset (fun _ h => h.2.le)

theorem exteriorPowerfulDyad_finite (cS : Ideal (𝓞 F)) (P : ℝ) :
    (exteriorPowerfulDyad cS P).Finite := by
  let f : ExteriorIdeal cS → NonzeroIdeal F := fun h => ⟨h.val, h.property.1⟩
  apply Set.Finite.of_injOn (f := f) (t := normPowerfulIdeals F (2 * P))
  · intro h hh
    exact ⟨hh.1, hh.2.2⟩
  · intro a _ b _ hab
    exact Subtype.ext (congrArg (fun h : NonzeroIdeal F => h.val) hab)
  · exact normPowerfulIdeals_finite F (2 * P)

private theorem powerful_norm_factor (r s : NonzeroIdeal F) :
    idealNorm (r.val ^ 2 * s.val ^ 3) = idealNorm r.val ^ 2 * idealNorm s.val ^ 3 := by
  simp [idealNorm, map_mul, map_pow]

private theorem powerful_cutoff_eq (X q : ℝ) (hX : 0 ≤ X) (hq : 0 < q) :
    Real.sqrt (X / q ^ 3) = Real.sqrt X * Real.rpow q (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_div hX, Real.sqrt_eq_rpow (q ^ 3),
    ← Real.rpow_natCast q 3, ← Real.rpow_mul hq.le]
  norm_num
  rw [Real.rpow_neg hq.le]
  simp [div_eq_mul_inv]

private theorem powerful_factor_norm_le (r s : NonzeroIdeal F) (X : ℝ)
    (hX : 0 ≤ X) (h : idealNorm (r.val ^ 2 * s.val ^ 3) < X) :
    idealNorm r.val ≤ Real.sqrt (X / idealNorm s.val ^ 3) := by
  have hr := idealNorm_ge_one r.val r.property
  have hs := idealNorm_ge_one s.val s.property
  apply (Real.le_sqrt (by linarith) (div_nonneg hX (by positivity))).2
  apply (le_div_iff₀ (by positivity : 0 < idealNorm s.val ^ 3)).2
  exact (powerful_norm_factor r s ▸ h).le

def powerfulFactors (h : NonzeroIdeal F) : NonzeroIdeal F × NonzeroIdeal F :=
  if hp : Powerful h.val then
    (unique_powerful_square_cube_decomposition h.val h.property hp).exists.choose
  else (⟨⊤, by simp⟩, ⟨⊤, by simp⟩)

private theorem powerfulFactors_spec (h : NonzeroIdeal F) (hp : Powerful h.val) :
    h.val = (powerfulFactors h).1.val ^ 2 * (powerfulFactors h).2.val ^ 3 := by
  simpa [powerfulFactors, hp] using
    ((unique_powerful_square_cube_decomposition h.val h.property hp).exists.choose_spec).1

private theorem powerfulFactors_inj (X : ℝ) :
    Set.InjOn (powerfulFactors (F := F)) (normPowerfulIdeals F X) := by
  intro a ha b hb hab
  apply Subtype.ext
  rw [powerfulFactors_spec a ha.1, powerfulFactors_spec b hb.1, hab]

theorem powerful_ideal_count_bound (F : Type) [Field F] [NumberField F] :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      ((normPowerfulIdeals F X).ncard : ℝ) ≤ K * Real.sqrt X := by
  obtain ⟨C, C', hC, _, hcounts⟩ := ideal_counting_harmonic_bounds F
  have hc : ∀ Y : ℝ, 0 ≤ Y →
      ((normBoundedIdeals F Y).ncard : ℝ) ≤ C * Y := by
    intro Y hY
    by_cases h : 1 ≤ Y
    · simpa using (hcounts Set.univ).1 Y h
    · have he : normBoundedIdeals F Y = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro r hr
        exact h ((idealNorm_ge_one r.val r.property).trans hr)
      rw [he, Set.ncard_empty, Nat.cast_zero]
      exact mul_nonneg hC.le hY
  let w : NonzeroIdeal F → ℝ := fun s => Real.rpow (idealNorm s.val) (-(3 / 2 : ℝ))
  have hw : Summable w := ideal_norm_rpow_summable F (3 / 2) (by norm_num)
  have hw0 : ∀ s, 0 ≤ w s := fun s => Real.rpow_nonneg
    (le_trans (by norm_num) (idealNorm_ge_one s.val s.property)) _
  have hsum : 0 ≤ ∑' s, w s := tsum_nonneg hw0
  refine ⟨C * ((∑' s, w s) + 1), mul_pos hC (by linarith), ?_⟩
  intro X hX
  have hX0 : 0 ≤ X := by linarith
  let a := (normPowerfulIdeals_finite F X).toFinset
  let t := a.image (powerfulFactors (F := F))
  have ht : ∀ rs ∈ t, idealNorm (rs.1.val ^ 2 * rs.2.val ^ 3) < X := by
    intro rs hrs
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hrs
    have hh' : h ∈ normPowerfulIdeals F X := by simpa [a] using hh
    rw [← powerfulFactors_spec h hh'.1]
    exact hh'.2
  have hcard : (normPowerfulIdeals F X).ncard = t.card := by
    rw [Finset.card_image_of_injOn]
    · exact Set.ncard_eq_toFinset_card _ (normPowerfulIdeals_finite F X)
    · simpa [a] using powerfulFactors_inj (F := F) X
  have hfiber : ∀ s ∈ t.image Prod.snd,
      ((t.filter (fun rs => rs.2 = s)).card : ℝ) ≤ C * Real.sqrt X * w s := by
    intro s _
    let u := t.filter (fun rs => rs.2 = s)
    let Y := Real.sqrt (X / idealNorm s.val ^ 3)
    have hu : ∀ rs ∈ u, rs.1 ∈ normBoundedIdeals F Y := by
      intro rs hrs
      obtain ⟨hrs, hs⟩ := Finset.mem_filter.1 hrs
      change idealNorm rs.1.val ≤ Y
      dsimp [Y]
      rw [← hs]
      exact powerful_factor_norm_le rs.1 rs.2 X hX0 (ht rs hrs)
    have hi : Set.InjOn Prod.fst (↑u : Set (NonzeroIdeal F × NonzeroIdeal F)) := by
      intro rs hrs rs' hrs' he
      apply Prod.ext he
      exact (Finset.mem_filter.1 hrs).2.trans (Finset.mem_filter.1 hrs').2.symm
    have huCard : u.card ≤ (normBoundedIdeals F Y).ncard := by
      have := Set.ncard_le_ncard_of_injOn Prod.fst hu hi (normBoundedIdeals_finite F Y)
      simpa using this
    calc
      (u.card : ℝ) ≤ ((normBoundedIdeals F Y).ncard : ℝ) := by exact_mod_cast huCard
      _ ≤ C * Y := hc Y (Real.sqrt_nonneg _)
      _ = C * Real.sqrt X * w s := by
        dsimp [Y, w]
        rw [powerful_cutoff_eq X _ hX0 (by
          have := idealNorm_ge_one s.val s.property
          linarith)]
        change C * (Real.sqrt X * Real.rpow (idealNorm s.val) (-(3 / 2 : ℝ))) =
          C * Real.sqrt X * Real.rpow (idealNorm s.val) (-(3 / 2 : ℝ))
        exact (mul_assoc _ _ _).symm
  calc
    ((normPowerfulIdeals F X).ncard : ℝ) =
        ∑ s ∈ t.image Prod.snd, ((t.filter (fun rs => rs.2 = s)).card : ℝ) := by
      rw [hcard, Finset.card_eq_sum_card_image Prod.snd t, Nat.cast_sum]
    _ ≤ ∑ s ∈ t.image Prod.snd, C * Real.sqrt X * w s := Finset.sum_le_sum hfiber
    _ = C * Real.sqrt X * ∑ s ∈ t.image Prod.snd, w s := by rw [Finset.mul_sum]
    _ ≤ C * Real.sqrt X * ∑' s, w s := mul_le_mul_of_nonneg_left
      (hw.sum_le_tsum _ (fun s _ => hw0 s)) (by positivity)
    _ ≤ (C * ((∑' s, w s) + 1)) * Real.sqrt X := by
      nlinarith [Real.sqrt_nonneg X]

theorem exterior_powerful_dyad_count_bound (F : Type) [Field F] [NumberField F] :
    ∃ K' : ℝ, 0 < K' ∧ ∀ cS : Ideal (𝓞 F), cS ≠ ⊥ →
      ∀ P : ℝ, 1 ≤ P →
        ((exteriorPowerfulDyad cS P).ncard : ℝ) ≤ K' * Real.sqrt P := by
  obtain ⟨K, hK, hbound⟩ := powerful_ideal_count_bound F
  refine ⟨K * Real.sqrt 2, mul_pos hK (Real.sqrt_pos.2 (by norm_num)), ?_⟩
  intro cS _ P hP
  let f : ExteriorIdeal cS → NonzeroIdeal F := fun h => ⟨h.val, h.property.1⟩
  have hc : (exteriorPowerfulDyad cS P).ncard ≤
      (normPowerfulIdeals F (2 * P)).ncard := by
    apply Set.ncard_le_ncard_of_injOn f (ht := normPowerfulIdeals_finite F (2 * P))
    · intro h hh
      exact ⟨hh.1, hh.2.2⟩
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (fun h : NonzeroIdeal F => h.val) hab)
  calc
    ((exteriorPowerfulDyad cS P).ncard : ℝ) ≤
        ((normPowerfulIdeals F (2 * P)).ncard : ℝ) := by exact_mod_cast hc
    _ ≤ K * Real.sqrt (2 * P) := hbound _ (by linarith)
    _ = (K * Real.sqrt 2) * Real.sqrt P := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.OmittedEulerProductBounds
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField BigOperators
open UniqueFactorizationMonoid

private lemma rpow_two_inv_mul_self (ε : ℝ) (hε : ε ≠ 0) : ((2 : ℝ) ^ (1 / ε)) ^ ε = 2 := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ 1 hε, Real.rpow_one]

private lemma threshold_bound (σ₀ ε : ℝ) (hσ₀ : 0 < σ₀) (hε : 0 < ε) (x : ℝ)
    (hx : (2 : ℝ) ^ (1 / ε) + (2 : ℝ) ^ (1 / σ₀) ≤ x) :
    1 + x ^ (-σ₀) ≤ x ^ ε ∧ (1 - x ^ (-σ₀))⁻¹ ≤ x ^ ε := by
  have hεnn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / ε) := Real.rpow_nonneg (by norm_num) _
  have hσnn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / σ₀) := Real.rpow_nonneg (by norm_num) _
  have hxε : (2 : ℝ) ^ (1 / ε) ≤ x := (le_add_of_nonneg_right hσnn).trans hx
  have hxσ : (2 : ℝ) ^ (1 / σ₀) ≤ x := (le_add_of_nonneg_left hεnn).trans hx
  have h2ε : (2 : ℝ) ≤ x ^ ε := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hxε hε.le
    rwa [rpow_two_inv_mul_self ε hε.ne'] at h
  have h2σ : (2 : ℝ) ≤ x ^ σ₀ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hxσ hσ₀.le
    rwa [rpow_two_inv_mul_self σ₀ hσ₀.ne'] at h
  have hx1 : 1 < x := lt_of_lt_of_le
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hσ₀)) hxσ
  have hxpos : 0 < x := lt_trans zero_lt_one hx1
  have hhalf : x ^ (-σ₀) ≤ 1 / 2 := by
    rw [Real.rpow_neg hxpos.le σ₀]
    calc (x ^ σ₀)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2σ
      _ = 1 / 2 := by norm_num
  constructor
  · linarith
  · have hpos : 0 < 1 - x ^ (-σ₀) := by linarith
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith :
      (1 : ℝ) / 2 ≤ 1 - x ^ (-σ₀))
    have h2 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    linarith

private lemma small_case (σ₀ : ℝ) (hσ₀ : 0 < σ₀) (x : ℝ) (hx : 2 ≤ x) :
    1 + x ^ (-σ₀) ≤ 1 + (2 : ℝ) ^ (-σ₀) ∧
      (1 - x ^ (-σ₀))⁻¹ ≤ (1 - (2 : ℝ) ^ (-σ₀))⁻¹ := by
  have hle : x ^ (-σ₀) ≤ (2 : ℝ) ^ (-σ₀) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
  have h2lt : (2 : ℝ) ^ (-σ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb : 0 < 1 - (2 : ℝ) ^ (-σ₀) := by linarith
  exact ⟨by linarith, inv_anti₀ hb (by linarith)⟩

private lemma support_norm_prod_le {F : Type} [Field F] [NumberField F]
    (𝔲 : Ideal (𝓞 F)) (h𝔲 : 𝔲 ≠ ⊥) :
    (∏ p ∈ idealPrimeSupport 𝔲, idealNorm p) ≤ idealNorm 𝔲 := by
  have hd : idealRadical 𝔲 ∣ 𝔲 := by
    have H := Multiset.prod_dvd_prod_of_le (Multiset.dedup_le (normalizedFactors 𝔲))
    have Heq : (normalizedFactors 𝔲).prod = 𝔲 := by
      simpa only [associated_eq_eq] using prod_normalizedFactors h𝔲
    simpa only [idealRadical, idealPrimeSupport, Finset.prod_eq_multiset_prod,
      Multiset.map_id', Multiset.toFinset_val, Heq] using H
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd)
  have hpos : 0 < Ideal.absNorm 𝔲 :=
    Nat.pos_of_ne_zero (fun hz => h𝔲 (Ideal.absNorm_eq_zero_iff.mp hz))
  have H : idealNorm (idealRadical 𝔲) ≤ idealNorm 𝔲 := by
    unfold idealNorm
    exact_mod_cast Nat.le_of_dvd hpos hnorm
  simpa only [idealNorm, idealRadical, map_prod, Nat.cast_prod] using H

private lemma prod_norm_le_of_dvd {F : Type} [Field F] [NumberField F]
    (𝔲 : Ideal (𝓞 F)) (h𝔲 : 𝔲 ≠ ⊥) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ 𝔭 ∈ T, Prime 𝔭 ∧ 𝔭 ∣ 𝔲) :
    (∏ 𝔭 ∈ T, idealNorm 𝔭) ≤ idealNorm 𝔲 := by
  have h𝔲0 : 𝔲 ≠ 0 := fun h => h𝔲 (by simpa using h)
  have hsub : T ⊆ idealPrimeSupport 𝔲 := fun p hp =>
    Multiset.mem_toFinset.mpr
      ((UniqueFactorizationMonoid.mem_normalizedFactors_iff (α := Ideal (𝓞 F)) h𝔲0).mpr
        ⟨(hT p hp).1, (hT p hp).2⟩)
  refine (Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_).trans (support_norm_prod_le 𝔲 h𝔲)
  · intro p hp
    exact le_trans (by norm_num) (idealNorm_prime_ge_two p (hT p hp).1)
  · intro p hp _
    exact le_trans (by norm_num)
      (idealNorm_prime_ge_two p (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)))

theorem omitted_prime_euler_subpolynomial
    (F : Type) [Field F] [NumberField F]
    (σ₀ : ℝ) (hσ₀ : 0 < σ₀) (hσ₀_one : σ₀ < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝔲 : Ideal (𝓞 F)), 𝔲 ≠ ⊥ →
      ∀ (T : Finset (Ideal (𝓞 F))),
        (∀ (𝔭 : Ideal (𝓞 F)), 𝔭 ∈ T → Prime 𝔭 ∧ 𝔭 ∣ 𝔲) →
        (∏ 𝔭 ∈ T, (1 + (idealNorm 𝔭) ^ (-σ₀))) ≤ C * (idealNorm 𝔲) ^ ε ∧
        (∏ 𝔭 ∈ T, (1 - (idealNorm 𝔭) ^ (-σ₀))⁻¹) ≤ C * (idealNorm 𝔲) ^ ε := by
  classical
  set Q : ℝ := (2 : ℝ) ^ (1 / ε) + (2 : ℝ) ^ (1 / σ₀) with hQdef
  have hQeq : (2 : ℝ) ^ (1 / ε) + (2 : ℝ) ^ (1 / σ₀) = Q := hQdef.symm
  let B : ℝ := max (1 + (2 : ℝ) ^ (-σ₀)) ((1 - (2 : ℝ) ^ (-σ₀))⁻¹)
  have hB1 : 1 ≤ B := by
    refine le_trans ?_ (le_max_left _ _)
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-σ₀)
    linarith
  have hefin : (Subtype.val '' normBoundedIdeals F Q).Finite :=
    (normBoundedIdeals_finite F Q).image Subtype.val
  let e : Finset (Ideal (𝓞 F)) := hefin.toFinset
  refine ⟨B ^ e.card, pow_pos (lt_of_lt_of_le zero_lt_one hB1) _, ?_⟩
  intro 𝔲 h𝔲 T hT
  have hnorm : (∏ 𝔭 ∈ T, idealNorm 𝔭) ≤ idealNorm 𝔲 := prod_norm_le_of_dvd 𝔲 h𝔲 T hT
  have hmem_e : ∀ 𝔭 : Ideal (𝓞 F), Prime 𝔭 → idealNorm 𝔭 ≤ Q → 𝔭 ∈ e := fun 𝔭 hp hle =>
    hefin.mem_toFinset.mpr ⟨⟨𝔭, by simpa using hp.ne_zero⟩, hle, rfl⟩
  have hloc1 : ∀ 𝔭 ∈ T, 1 + (idealNorm 𝔭) ^ (-σ₀) ≤
      (if 𝔭 ∈ e then B else 1) * (idealNorm 𝔭) ^ ε := by
    intro 𝔭 h𝔭
    have hp := (hT 𝔭 h𝔭).1
    have hp2 : (2 : ℝ) ≤ idealNorm 𝔭 := idealNorm_prime_ge_two 𝔭 hp
    have hpow : 1 ≤ (idealNorm 𝔭) ^ ε := Real.one_le_rpow (by linarith) hε.le
    split_ifs with hpe
    · have hb : 1 + (idealNorm 𝔭) ^ (-σ₀) ≤ B :=
        (small_case σ₀ hσ₀ (idealNorm 𝔭) hp2).1.trans (le_max_left _ _)
      exact hb.trans (le_mul_of_one_le_right (le_trans zero_le_one hB1) hpow)
    · have hlarge : Q ≤ idealNorm 𝔭 := by
        by_contra H
        exact hpe (hmem_e 𝔭 hp (le_of_lt (lt_of_not_ge H)))
      have := (threshold_bound σ₀ ε hσ₀ hε (idealNorm 𝔭) (hQeq.le.trans hlarge)).1
      simpa using this
  have hloc2 : ∀ 𝔭 ∈ T, (1 - (idealNorm 𝔭) ^ (-σ₀))⁻¹ ≤
      (if 𝔭 ∈ e then B else 1) * (idealNorm 𝔭) ^ ε := by
    intro 𝔭 h𝔭
    have hp := (hT 𝔭 h𝔭).1
    have hp2 : (2 : ℝ) ≤ idealNorm 𝔭 := idealNorm_prime_ge_two 𝔭 hp
    have hpow : 1 ≤ (idealNorm 𝔭) ^ ε := Real.one_le_rpow (by linarith) hε.le
    split_ifs with hpe
    · have hb : (1 - (idealNorm 𝔭) ^ (-σ₀))⁻¹ ≤ B :=
        (small_case σ₀ hσ₀ (idealNorm 𝔭) hp2).2.trans (le_max_right _ _)
      exact hb.trans (le_mul_of_one_le_right (le_trans zero_le_one hB1) hpow)
    · have hlarge : Q ≤ idealNorm 𝔭 := by
        by_contra H
        exact hpe (hmem_e 𝔭 hp (le_of_lt (lt_of_not_ge H)))
      have := (threshold_bound σ₀ ε hσ₀ hε (idealNorm 𝔭) (hQeq.le.trans hlarge)).2
      simpa using this
  have hconst : (∏ 𝔭 ∈ T, (if 𝔭 ∈ e then B else 1)) ≤ B ^ e.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact pow_le_pow_right₀ hB1 (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2)
  have hnn : ∀ 𝔭 ∈ T, 0 ≤ idealNorm 𝔭 := fun 𝔭 h𝔭 =>
    le_trans (by norm_num) (idealNorm_prime_ge_two 𝔭 (hT 𝔭 h𝔭).1)
  have hstep : ∀ (f : Ideal (𝓞 F) → ℝ), (∀ 𝔭 ∈ T, 0 ≤ f 𝔭) →
      (∀ 𝔭 ∈ T, f 𝔭 ≤ (if 𝔭 ∈ e then B else 1) * (idealNorm 𝔭) ^ ε) →
      (∏ 𝔭 ∈ T, f 𝔭) ≤ B ^ e.card * (idealNorm 𝔲) ^ ε := by
    intro f hf0 hf
    calc ∏ 𝔭 ∈ T, f 𝔭
        ≤ ∏ 𝔭 ∈ T, (if 𝔭 ∈ e then B else 1) * (idealNorm 𝔭) ^ ε :=
          Finset.prod_le_prod₀ hf0 hf
      _ = (∏ 𝔭 ∈ T, (if 𝔭 ∈ e then B else 1)) * (∏ 𝔭 ∈ T, (idealNorm 𝔭) ^ ε) :=
          Finset.prod_mul_distrib
      _ = (∏ 𝔭 ∈ T, (if 𝔭 ∈ e then B else 1)) * (∏ 𝔭 ∈ T, idealNorm 𝔭) ^ ε := by
          rw [Real.finsetProd_rpow T idealNorm hnn ε]
      _ ≤ B ^ e.card * (idealNorm 𝔲) ^ ε := by
          refine mul_le_mul hconst (Real.rpow_le_rpow (Finset.prod_nonneg hnn) hnorm hε.le)
            (Real.rpow_nonneg (Finset.prod_nonneg hnn) _) ?_
          exact pow_nonneg (le_trans zero_le_one hB1) _
  constructor
  · refine hstep _ ?_ hloc1
    intro 𝔭 h𝔭
    have := Real.rpow_nonneg (hnn 𝔭 h𝔭) (-σ₀)
    linarith
  · refine hstep _ ?_ hloc2
    intro 𝔭 h𝔭
    have hp2 := idealNorm_prime_ge_two 𝔭 (hT 𝔭 h𝔭).1
    have hlt : (idealNorm 𝔭) ^ (-σ₀) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact inv_nonneg.mpr (by linarith)

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SIntegerLocalization.GeneratorNorm
section






open scoped NumberField Classical WithZero
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SIntegerLocalization
noncomputable section
variable {F : Type} [Field F] [NumberField F]

private theorem exponent_eq_zero (S : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hext : I ⊔ (∏ v ∈ S, v.asIdeal) = ⊤)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ S) : idealPrimeExponent v.asIdeal I = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hf
  have hle := (Ideal.mem_normalizedFactors_iff hI).mp hf |>.2
  have hs : (∏ w ∈ S, w.asIdeal) ≤ v.asIdeal := v.isPrime.prod_le.mpr ⟨v, hv, le_rfl⟩
  exact v.isPrime.ne_top (top_le_iff.mp (hext ▸ sup_le hle hs))

theorem finite_norm_compensation (S : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hext : I ⊔ (∏ v ∈ S, v.asIdeal) = ⊤)
    (r : (S : Set (HeightOneSpectrum (𝓞 F))).integer F) (hr : r ≠ 0)
    (hspan : Ideal.span {r} = Ideal.map (algebraMap (𝓞 F) _) I) :
    (∏ᶠ w : FinitePlace F, w (r : F)) * (Ideal.absNorm I : ℝ) =
      ∏ v : S, HeightOneSpectrum.adicAbv F v.val (r : F) := by
  let f (v : HeightOneSpectrum (𝓞 F)) : ℝ := HeightOneSpectrum.adicAbv F v (r : F)
  let g (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
    (Ideal.absNorm (v.maxPowDividing I) : ℝ)
  have hf : f.HasFiniteMulSupport := by
    have hh := FinitePlace.hasFiniteMulSupport (fun h => hr (Subtype.ext h))
    have heq : Function.mulSupport f =
        FinitePlace.equivHeightOneSpectrum.symm ⁻¹' (Function.mulSupport fun w : FinitePlace F => w (r : F)) := by
      ext v
      simp only [Set.mem_preimage, Function.mem_mulSupport, f,
        FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
    rw [Function.HasFiniteMulSupport, heq]
    exact hh.preimage (FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  have hg : g.HasFiniteMulSupport := by
    apply (Ideal.finite_factors hI).subset
    intro v hv
    by_contra hn
    have hzero : idealPrimeExponent v.asIdeal I = 0 := by
      apply Multiset.count_eq_zero.mpr
      exact fun h => hn (Ideal.mem_normalizedFactors_iff hI |>.mp h |>.2 |> Ideal.dvd_iff_le.mpr)
    apply hv
    change g v = 1
    simp only [g, HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count _ hI]
    change (Ideal.absNorm (v.asIdeal ^ idealPrimeExponent v.asIdeal I) : ℝ) = 1
    rw [hzero, pow_zero]
    simp
  have hgnorm : ∏ᶠ v, g v = (Ideal.absNorm I : ℝ) := by
    have hmap := ((Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom).map_finprod_of_preimage_one
      (by simp) (fun v : HeightOneSpectrum (𝓞 F) => v.maxPowDividing I)
    rw [Ideal.finprod_heightOneSpectrum_factorization hI] at hmap
    exact hmap.symm
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  change (∏ᶠ v, f v) * (Ideal.absNorm I : ℝ) = _
  rw [← hgnorm, ← finprod_mul_distrib hf hg]
  have hgone (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ S) : g v = 1 := by
    simp only [g, HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count _ hI]
    change (Ideal.absNorm (v.asIdeal ^ idealPrimeExponent v.asIdeal I) : ℝ) = 1
    rw [exponent_eq_zero S I hI hext v hv, pow_zero]
    simp
  have hout (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) : f v * g v = 1 := by
    change HeightOneSpectrum.adicAbv F v (r : F) *
      (Ideal.absNorm (v.maxPowDividing I) : ℝ) = 1
    rw [HeightOneSpectrum.adicAbv_def, generator_valuation S I hI r hr hspan v hv,
      HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count _ hI]
    simp only [map_pow, Nat.cast_pow]
    rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp [idealPrimeExponent])]
    simp only [NNReal.coe_zpow]
    change (Ideal.absNorm v.asIdeal : ℝ) ^ (-(idealPrimeExponent v.asIdeal I : ℤ)) *
      (Ideal.absNorm v.asIdeal : ℝ) ^ idealPrimeExponent v.asIdeal I = 1
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀]
    exact pow_ne_zero _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
  · rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro v hv
    simp only [hgone v.val v.property, mul_one, f]
  · intro v hv
    by_contra hn
    exact hv (hout v hn)

theorem generator_norm (S : Finset (HeightOneSpectrum (𝓞 F)))
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hext : I ⊔ (∏ v ∈ S, v.asIdeal) = ⊤)
    (r : (S : Set (HeightOneSpectrum (𝓞 F))).integer F) (hr : r ≠ 0)
    (hspan : Ideal.span {r} = Ideal.map (algebraMap (𝓞 F) _) I) :
    (∏ w : InfinitePlace F, w (r : F) ^ w.mult) *
      (∏ v : S, HeightOneSpectrum.adicAbv F v.val (r : F)) = (Ideal.absNorm I : ℝ) := by
  have hprod := NumberField.prod_abs_eq_one (fun h => hr (Subtype.ext h))
  rw [← finite_norm_compensation S I hI hext r hr hspan,
    ← mul_assoc, hprod, one_mul]

end
end DedekindZetaZeroFree.SIntegerLocalization

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Units.SArithmeticData
section








open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

noncomputable section
set_option maxHeartbeats 800000

structure SArithmeticData (F : Type) [Field F] [NumberField F] where
  zeta12 : F
  primitive_zeta12 : IsPrimitiveRoot zeta12 12
  Sf : Finset (HeightOneSpectrum (𝓞 F))
  S₀ : Finset (HeightOneSpectrum (𝓞 F))
  bad_subset : S₀ ⊆ Sf
  modulus : Ideal (𝓞 F)
  modulus_ne_zero : modulus ≠ ⊥
  above_six : ∀ v : HeightOneSpectrum (𝓞 F), (6 : 𝓞 F) ∈ v.asIdeal → v ∈ Sf
  modulus_support : ∀ v : HeightOneSpectrum (𝓞 F), modulus ≤ v.asIdeal → v ∈ Sf

namespace SArithmeticData

variable {F : Type} [Field F] [NumberField F]

abbrev R (A : SArithmeticData F) := (A.Sf : Set (HeightOneSpectrum (𝓞 F))).integer F

abbrev U (A : SArithmeticData F) := (A.Sf : Set (HeightOneSpectrum (𝓞 F))).unit F

def unitEquiv (A : SArithmeticData F) : A.U ≃* A.Rˣ :=
  Set.unitEquivUnitsInteger _ _

abbrev Place (A : SArithmeticData F) := InfinitePlace F ⊕ {v // v ∈ A.Sf}

abbrev Completion (A : SArithmeticData F) (v : A.Place) : Type :=
  match v with
  | Sum.inl w => w.Completion
  | Sum.inr w => w.val.adicCompletion F

instance completionField (A : SArithmeticData F) (v : A.Place) : Field (A.Completion v) := by
  cases v <;> dsimp [Completion] <;> infer_instance

abbrev G (A : SArithmeticData F) :=
  ((w : InfinitePlace F) → w.Completionˣ) ×
    ((v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ)

def diagonal (A : SArithmeticData F) : Fˣ →* A.G where
  toFun u := (fun w => Units.map (algebraMap F w.Completion).toMonoidHom u,
    fun v => Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom u)
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp

def norm (A : SArithmeticData F) (x : A.G) : ℝ :=
  (∏ w : InfinitePlace F, ‖(x.1 w : w.Completion)‖ ^ (2 : ℕ)) *
    ∏ v : {v // v ∈ A.Sf}, ‖(x.2 v : v.val.adicCompletion F)‖

def G1 (A : SArithmeticData F) : Subgroup A.G where
  carrier := {x | A.norm x = 1}
  one_mem' := by simp [norm]
  mul_mem' := by
    intro x y hx hy
    change A.norm x = 1 at hx
    change A.norm y = 1 at hy
    change A.norm (x * y) = 1
    refine Eq.trans (b := A.norm x * A.norm y) ?_ (by rw [hx, hy, one_mul])
    simp only [norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul,
      norm_mul, mul_pow, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    change A.norm x⁻¹ = 1
    change A.norm x = 1 at hx
    simpa only [norm, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, Units.val_inv_eq_inv_val,
      norm_inv, inv_pow, Finset.prod_inv_distrib, ← mul_inv, inv_one] using
      congrArg Inv.inv hx

def sixthPowers (A : SArithmeticData F) : Subgroup A.G := (powMonoidHom 6).range

abbrev V (A : SArithmeticData F) := A.G ⧸ A.sixthPowers

def unitSixthPowers (A : SArithmeticData F) : Subgroup A.U := (powMonoidHom 6).range

abbrev UnitQuotient (A : SArithmeticData F) := A.U ⧸ A.unitSixthPowers

def E (A : SArithmeticData F) : Subgroup A.V :=
  (A.U.map A.diagonal).map (QuotientGroup.mk' A.sixthPowers)

def Gamma (A : SArithmeticData F) : Subgroup A.G :=
  (A.U.map (powMonoidHom 6)).map A.diagonal

def cS (A : SArithmeticData F) : Ideal (𝓞 F) := ∏ v ∈ A.Sf, v.asIdeal

abbrev Exterior (A : SArithmeticData F) := ExteriorIdeal A.cS

def extendIdeal (A : SArithmeticData F) (I : A.Exterior) : Ideal A.R :=
  Ideal.map (algebraMap (𝓞 F) A.R) I.val

def Generates (A : SArithmeticData F) (I : A.Exterior) (r : A.R) : Prop :=
  r ≠ 0 ∧ Ideal.span {r} = A.extendIdeal I

abbrev exteriorNorm (A : SArithmeticData F) (I : A.Exterior) : ℝ := idealNorm I.val

theorem primitive_sixth_root (A : SArithmeticData F) :
    (primitiveRoots 6 F).Nonempty := by
  exact ⟨A.zeta12 ^ 2, (mem_primitiveRoots (by decide)).2
    (A.primitive_zeta12.pow (by decide) (by decide : 12 = 2 * 6))⟩

theorem complex_place (A : SArithmeticData F) (w : InfinitePlace F) : w.IsComplex := by
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hw
  have hcard := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 12) A.primitive_zeta12
  have hempty : IsEmpty {w : InfinitePlace F // w.IsReal} :=
    Fintype.card_eq_zero_iff.mp hcard
  exact hempty.false ⟨w, hw⟩

theorem zeta12_pow_six (A : SArithmeticData F) : A.zeta12 ^ 6 = -1 :=
  (A.primitive_zeta12.pow (by decide) (by decide : 12 = 6 * 2)).eq_neg_one_of_two_right

theorem cS_ne_zero (A : SArithmeticData F) : A.cS ≠ ⊥ := by
  change (∏ v ∈ A.Sf, v.asIdeal) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => v.ne_bot)

theorem exterior_iff (A : SArithmeticData F) (I : NonzeroIdeal F) :
    I.val ⊔ A.cS = ⊤ ↔ ∀ v : HeightOneSpectrum (𝓞 F), v ∈ A.Sf →
      I.val ⊔ v.asIdeal = ⊤ := by
  constructor
  · intro h v hv
    apply top_unique
    rw [← h]
    exact sup_le_sup_left
      ((Ideal.prod_le_inf : (∏ w ∈ A.Sf, w.asIdeal) ≤ A.Sf.inf (fun w => w.asIdeal)).trans
        (Finset.inf_le hv)) _
  · intro h
    exact Ideal.sup_prod_eq_top h

theorem extendIdeal_ne_zero (A : SArithmeticData F) (I : A.Exterior) :
    A.extendIdeal I ≠ ⊥ := by
  apply (Ideal.map_eq_bot_iff_of_injective ?_).not.mpr I.property.1
  intro x y h
  apply (IsFractionRing.injective (𝓞 F) F)
  exact congrArg (fun r : A.R => (r : F)) h

def exteriorIdealEquiv (A : SArithmeticData F) :
    A.Exterior ≃ {J : Ideal A.R // J ≠ ⊥} :=
  Equiv.ofBijective (fun I => ⟨A.extendIdeal I, A.extendIdeal_ne_zero I⟩) (by
    constructor
    · intro I J h
      apply Subtype.ext
      have hh := congrArg (fun K : {J : Ideal A.R // J ≠ ⊥} => K.val.under (𝓞 F)) h
      dsimp only [extendIdeal] at hh
      simpa only [SIntegerLocalization.under_map_exterior A.Sf I.val I.property.2,
        SIntegerLocalization.under_map_exterior A.Sf J.val J.property.2] using hh
    · intro J
      let I : A.Exterior := ⟨J.val.under (𝓞 F),
        SIntegerLocalization.under_ne_zero A.Sf J.val J.property,
        SIntegerLocalization.under_exterior A.Sf J.val J.property⟩
      refine ⟨I, Subtype.ext ?_⟩
      letI := SIntegerLocalization.isLocalization_away A.Sf
      exact IsLocalization.map_under (Submonoid.powers (SIntegerLocalization.denominator A.Sf)) _ J.val)

theorem exteriorIdealEquiv_apply (A : SArithmeticData F) (I : A.Exterior) :
    (A.exteriorIdealEquiv I).val = A.extendIdeal I := by
  rfl

theorem norm_diagonal_unit (A : SArithmeticData F) (u : A.U) :
    A.norm (A.diagonal u.val) = 1 := by
  have hp := NumberField.prod_abs_eq_one (Units.ne_zero u.val)
  rw [SUnitGroup.finprod_finitePlace_eq_prod_adicAbv A.Sf u] at hp
  have hinf (w : InfinitePlace F) (x : F) :
      ‖algebraMap F w.Completion x‖ = w x := by
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe] <;> rfl
  have hfin (v : HeightOneSpectrum (𝓞 F)) (x : F) :
      ‖algebraMap F (v.adicCompletion F) x‖ = HeightOneSpectrum.adicAbv F v x := by
    exact FinitePlace.norm_embedding _ _
  change (∏ w : InfinitePlace F, ‖algebraMap F w.Completion (u.val : F)‖ ^ 2) *
    (∏ v : {v // v ∈ A.Sf}, ‖algebraMap F (v.val.adicCompletion F) (u.val : F)‖) = 1
  simp_rw [hinf, hfin]
  simpa only [InfinitePlace.mult,
    InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place _), if_false] using hp

theorem Gamma_le_G1 (A : SArithmeticData F) : A.Gamma ≤ A.G1 := by
  rintro x ⟨y, ⟨u, hu, rfl⟩, rfl⟩
  exact A.norm_diagonal_unit ⟨u ^ 6, A.U.pow_mem hu 6⟩

def Gamma1 (A : SArithmeticData F) : Subgroup A.G1 := A.Gamma.subgroupOf A.G1

theorem generator_norm (A : SArithmeticData F) (I : A.Exterior) (r : A.R)
    (hr : A.Generates I r) (u : Fˣ) (hu : (u : F) = (r : F)) :
    A.norm (A.diagonal u) = A.exteriorNorm I := by
  have hp := SIntegerLocalization.generator_norm A.Sf I.val I.property.1 I.property.2 r hr.1 hr.2
  have hinf (w : InfinitePlace F) (x : F) :
      ‖algebraMap F w.Completion x‖ = w x := by
    rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe] <;> rfl
  have hfin (v : HeightOneSpectrum (𝓞 F)) (x : F) :
      ‖algebraMap F (v.adicCompletion F) x‖ = HeightOneSpectrum.adicAbv F v x := by
    exact FinitePlace.norm_embedding _ _
  change (∏ w : InfinitePlace F, ‖algebraMap F w.Completion (u : F)‖ ^ 2) *
    (∏ v : {v // v ∈ A.Sf}, ‖algebraMap F (v.val.adicCompletion F) (u : F)‖) = _
  simp_rw [hinf, hfin, hu]
  simpa only [InfinitePlace.mult,
    InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place _), if_false,
    exteriorNorm, idealNorm] using hp

theorem exterior_norm_mod_twelve (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    Ideal.absNorm v.asIdeal % 12 = 1 := by
  have h6 : (6 : 𝓞 F) ∉ v.asIdeal := fun h => hv (A.above_six v h)
  have hp (p : ℕ) (hprime : Nat.Prime p) (hpd : p ∣ 6) :
      ¬ p ∣ Ideal.absNorm v.asIdeal := by
    intro hpn
    obtain ⟨P, hP, hunder, hPv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hprime v.asIdeal hpn
    have heq : P = v.asIdeal := (v.isMaximal.eq_of_le hP.ne_top (Ideal.le_of_dvd hPv)).symm
    have hmem : (p : 𝓞 F) ∈ v.asIdeal := by
      rw [← heq]
      have : (p : ℤ) ∈ P.under ℤ := by
        rw [hunder]
        exact Ideal.subset_span (Set.mem_singleton _)
      change algebraMap ℤ (𝓞 F) (p : ℤ) ∈ P at this
      simpa using this
    apply h6
    obtain ⟨n, hn⟩ := hpd
    have hn' := congrArg (fun k : ℕ => (k : 𝓞 F)) hn
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hn'
    rw [hn']
    exact v.asIdeal.mul_mem_right _ hmem
  have hc : (Ideal.absNorm v.asIdeal).Coprime 12 := by
    rw [Nat.coprime_comm, show 12 = 2 ^ 2 * 3 from rfl, Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide)]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd).mpr (hp 2 Nat.prime_two (by decide)),
      (Nat.prime_three.coprime_iff_not_dvd).mpr (hp 3 Nat.prime_three (by decide))⟩
  have hd := AlgebraicNumberTheory.PowerResidueSymbols.dvd_absNorm_sub_one_of_primitiveRoots
    F v ⟨12, by decide⟩ ⟨A.zeta12, (mem_primitiveRoots (by decide)).mpr A.primitive_zeta12⟩ hc
  have hn := NumberField.HeightOneSpectrum.one_lt_absNorm v
  change 12 ∣ Ideal.absNorm v.asIdeal - 1 at hd
  have hmod := Nat.mod_eq_zero_of_dvd hd
  omega

end SArithmeticData
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SClassPrincipalization
section






open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

noncomputable section

namespace ClassKillProof
variable (F : Type) [Field F] [NumberField F]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
 abbrev extHom : FractionalIdeal (𝓞 F)⁰ F →+* FractionalIdeal (S.integer F)⁰ F :=
  FractionalIdeal.extendedHom (K := F) F (S.integer F)
private lemma map_id : IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 F) (S.integer F)) = RingHom.id F := by
  apply IsLocalization.ringHom_ext (𝓞 F)⁰
  ext a
  simp [IsFractionRing.map, IsLocalization.map_eq, IsScalarTower.algebraMap_apply]
private lemma ext_span (x : F) : extHom F S (FractionalIdeal.spanSingleton (𝓞 F)⁰ x) =
    FractionalIdeal.spanSingleton (S.integer F)⁰ x := by
  rw [extHom, FractionalIdeal.extendedHom_spanSingleton, map_id]
  rfl
private lemma ext_coe (I : FractionalIdeal (𝓞 F)⁰ F) :
    (extHom F S I : Submodule (S.integer F) F) = Submodule.span (S.integer F) (I : Set F) := by
  simp only [extHom, FractionalIdeal.extendedHom, FractionalIdeal.extendedHom'_apply,
    FractionalIdeal.coe_extended_eq_span]
  change Submodule.span (S.integer F) ((IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 F) (S.integer F))) '' (I : Set F)) = _
  rw [map_id]
  simp
private lemma same_class (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (h : ClassGroup.mk F I = ClassGroup.mk F J) :
    ∃ x : Fˣ, I * toPrincipalIdeal (𝓞 F) F x = J := by
  have h' := congrArg (ClassGroup.equiv F) h
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    RingEquiv.coe_mulEquiv_refl] at h'
  change (QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range) I =
    (QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range) J at h'
  rw [QuotientGroup.mk'_eq_mk'] at h'
  rcases h' with ⟨z, hz, h⟩
  rcases hz with ⟨x, rfl⟩
  exact ⟨x, h⟩
private lemma descent (I : FractionalIdeal (S.integer F)⁰ F) (hI : IsUnit I) :
    ∃ J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, extHom F S J = I := by
  classical
  obtain ⟨s, hs⟩ := I.fg_of_isUnit hI
  let J := FractionalIdeal.spanFinset (𝓞 F) s id
  have hext : extHom F S J = I := by
    apply FractionalIdeal.coeToSubmodule_injective
    change (extHom F S J : Submodule (S.integer F) F) = (I : Submodule (S.integer F) F)
    rw [ext_coe]
    change Submodule.span (S.integer F) (Submodule.span (𝓞 F) ((id : F → F) '' (s : Set F)) : Set F) = _
    rw [Submodule.span_span_of_tower]
    simpa using hs
  have hJ : J ≠ 0 := by
    intro h
    rw [h, map_zero] at hext
    exact hI.ne_zero hext.symm
  exact ⟨Units.mk0 J hJ, hext⟩
private lemma inv_mem (a : 𝓞 F) (hS : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S) :
    (algebraMap (𝓞 F) F a)⁻¹ ∈ S.integer F := by
  intro v hv
  have h : v.valuation F (algebraMap (𝓞 F) F a) = 1 :=
    (v.valuation_eq_one_iff_notMem).mpr (fun ha => hv (hS v ha))
  simp [map_inv₀, h]
private lemma kill (J : Ideal (𝓞 F)) (a : 𝓞 F) (ha : a ∈ J) (ha0 : a ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S) :
    extHom F S (J : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
  apply le_antisymm
  · exact FractionalIdeal.extended_le_one_of_le_one _ _ _ FractionalIdeal.coeIdeal_le_one
  · rw [FractionalIdeal.one_le]
    rw [← FractionalIdeal.mem_coe, ext_coe]
    have hm : algebraMap (𝓞 F) F a ∈ Submodule.span (S.integer F) ((J : FractionalIdeal (𝓞 F)⁰ F) : Set F) :=
      Submodule.subset_span ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a, ha, rfl⟩)
    have := (Submodule.span (S.integer F) ((J : FractionalIdeal (𝓞 F)⁰ F) : Set F)).smul_mem
      (⟨(algebraMap (𝓞 F) F a)⁻¹, inv_mem F S a hS⟩ : S.integer F) hm
    have haF : algebraMap (𝓞 F) F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha0
    simpa [Algebra.smul_def, inv_mul_cancel₀ haF] using this
private lemma principalize (J : FractionalIdeal (𝓞 F)⁰ F) (a : Fˣ)
    (h : extHom F S J * FractionalIdeal.spanSingleton (S.integer F)⁰ (a : F) = 1) :
    extHom F S J = FractionalIdeal.spanSingleton (S.integer F)⁰ ((a⁻¹ : Fˣ) : F) := by
  have h' := congrArg (fun I => I * FractionalIdeal.spanSingleton (S.integer F)⁰ ((a⁻¹ : Fˣ) : F)) h
  simpa only [mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
    Units.mul_inv, FractionalIdeal.spanSingleton_one, mul_one, one_mul] using h'
private lemma principal_of_reps
    (rep : ClassGroup (𝓞 F) → (Ideal (𝓞 F))⁰)
    (hrep : ∀ C, ClassGroup.mk0 (rep C) = C)
    (hkill : ∀ C, extHom F S (rep C : Ideal (𝓞 F)) = 1)
    (I : FractionalIdeal (S.integer F)⁰ F) (hI : IsUnit I) :
    ∃ x : Fˣ, I = FractionalIdeal.spanSingleton (S.integer F)⁰ (x : F) := by
  obtain ⟨J, hJ⟩ := descent F S I hI
  let C := ClassGroup.mk F J
  have hclass : ClassGroup.mk F J = ClassGroup.mk F (FractionalIdeal.mk0 F (rep C)) := by
    rw [ClassGroup.mk_mk0, hrep]
  obtain ⟨x, hx⟩ := same_class F J (FractionalIdeal.mk0 F (rep C)) hclass
  have hx' := congrArg (fun J : (FractionalIdeal (𝓞 F)⁰ F)ˣ => extHom F S (J : FractionalIdeal (𝓞 F)⁰ F)) hx
  simp only [Units.val_mul, coe_toPrincipalIdeal, map_mul, ext_span, FractionalIdeal.coe_mk0] at hx'
  rw [hkill] at hx'
  exact ⟨x⁻¹, hJ ▸ principalize F S J x hx'⟩
end ClassKillProof

open ClassKillProof

lemma exists_unit_of_isPrincipal {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra R K]
    [IsLocalization R⁰ K] (I : FractionalIdeal R⁰ K)
    (h : (I : Submodule R K).IsPrincipal) (h0 : I ≠ 0) :
    ∃ x : Kˣ, I = FractionalIdeal.spanSingleton R⁰ (x : K) := by
  obtain ⟨x, hx⟩ := h.principal
  have hIeq : I = FractionalIdeal.spanSingleton R⁰ x := by
    apply FractionalIdeal.coeToSubmodule_injective
    simp only [FractionalIdeal.val_eq_coe, hx, FractionalIdeal.coe_spanSingleton]
  have hx0 : x ≠ 0 := fun hxz => h0 (by rw [hIeq, hxz, FractionalIdeal.spanSingleton_zero])
  exact ⟨Units.mk0 x hx0, by rw [hIeq, Units.val_mk0]⟩

theorem exists_principalizing_finite_set (F : Type) [Field F] [NumberField F]
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥) :
    ∃ Sf : Finset (HeightOneSpectrum (𝓞 F)),
      S₀ ⊆ Sf ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (6 : 𝓞 F) ∈ v.asIdeal → v ∈ Sf) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), 𝔪 ≤ v.asIdeal → v ∈ Sf) ∧
      (∀ I : FractionalIdeal ((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F)⁰ F,
        IsUnit I → ∃ x : Fˣ,
          I = FractionalIdeal.spanSingleton
            ((Sf : Set (HeightOneSpectrum (𝓞 F))).integer F)⁰ (x : F)) := by
  classical
  choose rep hrep using (fun C : ClassGroup (𝓞 F) => ClassGroup.mk0_surjective C)
  have hnz (C : ClassGroup (𝓞 F)) : (rep C : Ideal (𝓞 F)) ≠ ⊥ :=
    mem_nonZeroDivisors_iff_ne_zero.mp (rep C).property
  choose a ha ha0 using fun C => (Submodule.ne_bot_iff (rep C : Ideal (𝓞 F))).mp (hnz C)
  let supp (x : 𝓞 F) (hx : x ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
    (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hx)).toFinset
  let six := supp 6 (by norm_num)
  let modSupp := (Ideal.finite_factors h𝔪).toFinset
  let classSupp := Finset.univ.biUnion (fun C => supp (a C) (ha0 C))
  let Sf := S₀ ∪ six ∪ modSupp ∪ classSupp
  have hbad : S₀ ⊆ Sf := by intro v hv; simp [Sf, hv]
  have hsix : ∀ v : HeightOneSpectrum (𝓞 F), (6 : 𝓞 F) ∈ v.asIdeal → v ∈ Sf := by
    intro v hv
    have hv' : v ∈ six := by simpa [six, supp, Ideal.dvd_span_singleton] using hv
    simp [Sf, hv']
  have hmod : ∀ v : HeightOneSpectrum (𝓞 F), 𝔪 ≤ v.asIdeal → v ∈ Sf := by
    intro v hv
    have hv' : v ∈ modSupp := by simpa [modSupp, Ideal.dvd_iff_le] using hv
    simp [Sf, hv']
  refine ⟨Sf, hbad, hsix, hmod, ?_⟩
  apply principal_of_reps F (Sf : Set _) rep hrep
  intro C
  apply kill F (Sf : Set _) (rep C) (a C) (ha C) (ha0 C)
  intro v hv
  have hv' : v ∈ supp (a C) (ha0 C) := by simpa [supp, Ideal.dvd_span_singleton] using hv
  have hv'' : v ∈ classSupp := Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hv'⟩
  simp [Sf, hv'']

theorem exists_principalizing_sArithmeticData (F : Type) [Field F] [NumberField F]
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (𝔪 : Ideal (𝓞 F)) (h𝔪 : 𝔪 ≠ ⊥)
    (zeta12 : F) (hzeta12 : IsPrimitiveRoot zeta12 12) :
    ∃ A : SArithmeticData F,
      A.S₀ = S₀ ∧ A.modulus = 𝔪 ∧ A.zeta12 = zeta12 ∧
      (∀ I : FractionalIdeal A.R⁰ F, IsUnit I →
        ∃ x : Fˣ, I = FractionalIdeal.spanSingleton A.R⁰ (x : F)) := by
  obtain ⟨Sf, hbad, hsix, hmod, hprincipal⟩ :=
    exists_principalizing_finite_set F S₀ 𝔪 h𝔪
  let A : SArithmeticData F :=
    { zeta12 := zeta12
      primitive_zeta12 := hzeta12
      Sf := Sf
      S₀ := S₀
      bad_subset := hbad
      modulus := 𝔪
      modulus_ne_zero := h𝔪
      above_six := hsix
      modulus_support := hmod }
  exact ⟨A, rfl, rfl, rfl, hprincipal⟩

end

end DedekindZetaZeroFree

end
