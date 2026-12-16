-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0385
public import DZ436.P0379
public import DZ436.P0405
public import DZ436.P0404

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.PrimitivePairPhaseSeparation
section








/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.PrimitivePhases
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)

structure ReferenceCharacter (u u₀ : Ideal (𝓞 F)) where
  modulus : Ideal (𝓞 F)
  modulus_ne : modulus ≠ ⊥
  modulus_dvd : modulus ∣ u * u₀
  character : DedekindZetaZeroFree.RayClassCharacter F modulus
  self_conj : ∀ z, starRingEnd ℂ (character z) = character z
  norm_le : ∀ z, ‖character z‖ ≤ 1
  comparison : Ideal (𝓞 F)
  comparison_ne : comparison ≠ ⊥
  agree : ∀ z, z ≠ ⊥ → z ⊔ comparison = ⊤ →
    character z = (Q.χ u) z * (Q.χ u₀) z

private theorem reference_character_exists (hc : c ≠ ⊥)
    {u u₀ : Ideal (𝓞 F)} (hu : Squarefree u) (hu₀ : Squarefree u₀)
    (huc : u ⊔ c = ⊤) (hu₀c : u₀ ⊔ c = ⊤)
    (hclass : Q.cls u = Q.cls u₀) : Nonempty (ReferenceCharacter Q u u₀) := by
  obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, -⟩ := SquarefreeGcd.existsUnique_strip hu hu₀
  obtain ⟨hd, hxsf, hysf, hxy, -, -⟩ :=
    SquarefreeGcd.strip_squarefree_and_coprime hu hu₀ hx hy
  obtain ⟨-, hxc, hyc⟩ := SquarefreeGcd.strip_coprime_aux hu hu₀ hx hy huc hu₀c
  have hcls : Q.cls x = Q.cls y := by
    letI := Q.instGroup
    have ha := congrArg Q.cls hx
    have hb := congrArg Q.cls hy
    have hdc : (u ⊔ u₀) ⊔ c = ⊤ :=
      (SquarefreeGcd.strip_coprime_aux hu hu₀ hx hy huc hu₀c).1
    rw [Q.cls_mul _ _ hdc hxc] at ha
    rw [Q.cls_mul _ _ hdc hyc] at hb
    exact mul_left_cancel (ha.symm.trans (hclass.trans hb))
  obtain ⟨hR, -, ⟨ψ, hψ, hψagree⟩, -, -⟩ :=
    rawGcdPairTransport hc Q hu hu₀ huc hu₀c hclass hx hy
  obtain ⟨ψ', -, hψ'⟩ := Q.product_primitive x y hxsf hxc hysf hyc hxy hcls
  have hquad := primitiveProductQuadratic Q
    (SquarefreeGcd.ne_bot_of_squarefree hxsf)
    (SquarefreeGcd.ne_bot_of_squarefree hysf)
    hxsf hysf hxc hyc hxy hcls ψ' hψ'
  have hxdiv : x ∣ u := ⟨u ⊔ u₀, hx.trans (mul_comm _ _)⟩
  have hydiv : y ∣ u₀ := ⟨u ⊔ u₀, hy.trans (mul_comm _ _)⟩
  let R := c * u * u₀ * Q.cond u * Q.cond u₀ * Q.cond x * Q.cond y
  refine ⟨{ modulus := x*y
            modulus_ne := mul_ne_zero (SquarefreeGcd.ne_bot_of_squarefree hxsf)
              (SquarefreeGcd.ne_bot_of_squarefree hysf)
            modulus_dvd := mul_dvd_mul hxdiv hydiv
            character := ψ'
            self_conj := fun z => (hquad.1 z).1
            norm_le := fun z => (hquad.1 z).2.2.2
            comparison := R
            comparison_ne := hR
            agree := ?_ }⟩
  intro z hz hzc
  have hprod := (rawGcdPairTransport hc Q hu hu₀ huc hu₀c hclass hx hy).2.1 z hz hzc
  have hcond : z ⊔ (Q.cond x * Q.cond y) = ⊤ := by
    apply top_unique
    rw [← hzc]
    apply sup_le_sup_left
    dsimp [R]
    simpa only [mul_assoc] using
      (Ideal.mul_le_right (I := c * u * u₀ * Q.cond u * Q.cond u₀)
        (J := Q.cond x * Q.cond y))
  rw [hψ' z hcond, quadraticFamily_conj Q hysf hyc]
  exact hprod.symm

theorem primitive_pair_phase_separation
    (hc : c ≠ ⊥) (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ u ∈ S, Squarefree u ∧ u ⊔ c = ⊤)
    (hclass : ∀ u ∈ S, ∀ v ∈ S, Q.cls u = Q.cls v) :
    ∃ phase : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ,
      (∀ u ∈ S, ∀ z, ‖phase u z‖ ≤ 1) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ⊔ v = ⊤ →
      ∀ ψ : DedekindZetaZeroFree.RayClassCharacter F (u * v),
        (∀ I, I ⊔ (Q.cond u * Q.cond v) = ⊤ →
          ψ I = (Q.χ u) I * starRingEnd ℂ ((Q.χ v) I)) →
      ∀ z, z ≠ ⊥ → (∀ b ∈ S, z ⊔ b = ⊤) →
        ψ z = phase u z * star (phase v z) := by
  by_cases hS0 : S.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hS0
    have href : ∀ u ∈ S, Nonempty (ReferenceCharacter Q u u₀) := by
      intro u hu
      exact reference_character_exists Q hc (hS u hu).1 (hS u₀ hu₀).1
        (hS u hu).2 (hS u₀ hu₀).2 (hclass u hu u₀ hu₀)
    let Γ (u : {u : Ideal (𝓞 F) // u ∈ S}) : ReferenceCharacter Q u.val u₀ :=
      Classical.choice (href u.val u.property)
    refine ⟨fun u z => if hu : u ∈ S then (Γ ⟨u, hu⟩).character z else 0, ?_, ?_⟩
    · intro u hu z
      simp only [dif_pos hu]
      exact (Γ ⟨u, hu⟩).norm_le z
    intro u hu v hv huv ψ hψ z hz hzS
    simp only [dif_pos hu, dif_pos hv]
    let m := (u * v) * ((Γ ⟨u, hu⟩).modulus * (Γ ⟨v, hv⟩).modulus)
    have huv0 : u * v ≠ ⊥ := mul_ne_zero
      (SquarefreeGcd.ne_bot_of_squarefree (hS u hu).1)
      (SquarefreeGcd.ne_bot_of_squarefree (hS v hv).1)
    have hmΓ : (Γ ⟨u, hu⟩).modulus * (Γ ⟨v, hv⟩).modulus ≠ ⊥ :=
      mul_ne_zero (Γ ⟨u, hu⟩).modulus_ne (Γ ⟨v, hv⟩).modulus_ne
    have hm : m ≠ ⊥ := mul_ne_zero huv0 hmΓ
    have hdivψ : u * v ∣ m := dvd_mul_right _ _
    have hdivΓ : (Γ ⟨u, hu⟩).modulus * (Γ ⟨v, hv⟩).modulus ∣ m := dvd_mul_left _ _
    let θ := RayOperations.mul (Γ ⟨u, hu⟩).character (Γ ⟨v, hv⟩).character
    let R := (Γ ⟨u, hu⟩).comparison * (Γ ⟨v, hv⟩).comparison *
      (Q.cond u * Q.cond v) * Q.cond u₀
    have hR : R ≠ ⊥ := by
      exact mul_ne_zero (mul_ne_zero
        (mul_ne_zero (Γ ⟨u, hu⟩).comparison_ne (Γ ⟨v, hv⟩).comparison_ne)
        (mul_ne_zero (Q.primitive u (hS u hu).1 (hS u hu).2).1
          (Q.primitive v (hS v hv).1 (hS v hv).2).1))
        (Q.primitive u₀ (hS u₀ hu₀).1 (hS u₀ hu₀).2).1
    have heq := RayComparison.away_uniqueness hm hR
      (Sieve.Initial.liftCharacter hdivψ ψ)
      (Sieve.Initial.liftCharacter hdivΓ θ) (by
        intro I hI hImR
        have hsplit : I ⊔ m = ⊤ ∧ I ⊔ (Γ ⟨u, hu⟩).comparison = ⊤ ∧
            I ⊔ (Γ ⟨v, hv⟩).comparison = ⊤ ∧ I ⊔ Q.cond u = ⊤ ∧
            I ⊔ Q.cond v = ⊤ ∧ I ⊔ Q.cond u₀ = ⊤ := by
          simpa only [m, R, ← Ideal.isCoprime_iff_sup_eq,
            IsCoprime.mul_right_iff, and_assoc] using hImR
        rw [Sieve.Initial.liftCharacter_apply_of_coprime hdivψ ψ I hsplit.1,
          Sieve.Initial.liftCharacter_apply_of_coprime hdivΓ θ I hsplit.1,
          RayOperations.mul_apply,
          (Γ ⟨u, hu⟩).agree I hI hsplit.2.1, (Γ ⟨v, hv⟩).agree I hI hsplit.2.2.1,
          hψ I (by
            simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]
            exact ⟨Ideal.isCoprime_iff_sup_eq.mpr hsplit.2.2.2.1,
              Ideal.isCoprime_iff_sup_eq.mpr hsplit.2.2.2.2.1⟩),
          quadraticFamily_conj Q (hS v hv).1 (hS v hv).2]
        have hsq := quadraticFamily_value_sq_eq_one Q (hS u₀ hu₀).1
          (hS u₀ hu₀).2 I hI hsplit.2.2.2.2.2
        calc
          _ = ((Q.χ u) I * (Q.χ v) I) * 1 := by ring
          _ = ((Q.χ u) I * (Q.χ v) I) * ((Q.χ u₀) I)^2 := by rw [hsq]
          _ = _ := by ring)
    have hzmod : z ⊔ m = ⊤ := by
      have hzu := hzS u hu
      have hzv := hzS v hv
      have hz₀ := hzS u₀ hu₀
      have hzΓ : ∀ b, ∀ hb : b ∈ S, z ⊔ (Γ ⟨b, hb⟩).modulus = ⊤ := by
        intro b hb
        apply top_unique
        have hzprod : z ⊔ b * u₀ = ⊤ := by
          simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]
          exact ⟨Ideal.isCoprime_iff_sup_eq.mpr (hzS b hb),
            Ideal.isCoprime_iff_sup_eq.mpr hz₀⟩
        rw [← hzprod]
        exact sup_le_sup_left (Ideal.dvd_iff_le.mp (Γ ⟨b, hb⟩).modulus_dvd) z
      dsimp [m]
      simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]
      exact ⟨⟨Ideal.isCoprime_iff_sup_eq.mpr hzu,
        Ideal.isCoprime_iff_sup_eq.mpr hzv⟩,
        ⟨Ideal.isCoprime_iff_sup_eq.mpr (hzΓ u hu),
          Ideal.isCoprime_iff_sup_eq.mpr (hzΓ v hv)⟩⟩
    have hzEq := heq z
    rw [Sieve.Initial.liftCharacter_apply_of_coprime hdivψ ψ z hzmod,
      Sieve.Initial.liftCharacter_apply_of_coprime hdivΓ θ z hzmod,
      RayOperations.mul_apply] at hzEq
    simpa only [← starRingEnd_apply, (Γ ⟨v, hv⟩).self_conj z] using hzEq
  · refine ⟨fun _ _ => 0, ?_, ?_⟩ <;>
      intro u hu <;> exact False.elim (hS0 ⟨u, hu⟩)
end DedekindZetaZeroFree.LargeSieve.Bilinear.PrimitivePhases

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Coefficients.PrimitiveProductsAndSupportedPrimeProfiles
section







noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def SupportedTransport (C : Context Q) (B : ℝ) (unit : Bool) (J : ℕ) : Prop :=
  ∀ e ∈ C.mobiusDivisors, ∀ t ∈ squarefreeBadPool c,
    ∃ x y : Fin J → Ideal (𝓞 F) → ℂ,
      (∀ i u, ‖x i u‖ ≤ 1) ∧ (∀ i v, ‖y i v‖ ≤ 1) ∧
      ∀ p ∈ C.pairs, ∀ hp : Context.ValidPair C p,
      ∀ r ∈ C.reflectedCoreRows B unit,
        C.primitive p hp e * C.primitive p hp (t * r) =
          ∑ i : Fin J, x i p.1 * star (y i p.2) *
            (Q.χ p.1) r * star ((Q.χ p.2) r)

private lemma sup_mul {a b d : Ideal (𝓞 F)} (hab : a ⊔ b = ⊤)
    (had : a ⊔ d = ⊤) : a ⊔ b * d = ⊤ :=
  ((Ideal.isCoprime_iff_sup_eq.mpr hab).mul_right
    (Ideal.isCoprime_iff_sup_eq.mpr had)).sup_eq

private lemma rel_of_sup {a b : Ideal (𝓞 F)} (h : a ⊔ b = ⊤) : IsRelPrime a b := by
  intro z hz hz'
  apply Ideal.isUnit_iff.mpr
  apply top_unique
  rw [← h]
  exact sup_le (Ideal.dvd_iff_le.mp hz) (Ideal.dvd_iff_le.mp hz')

private lemma sup_of_rel {a b : Ideal (𝓞 F)} (h : IsRelPrime a b) : a ⊔ b = ⊤ :=
  Ideal.isUnit_iff.mp (h (Ideal.dvd_iff_le.mpr le_sup_left)
    (Ideal.dvd_iff_le.mpr le_sup_right))

private lemma column_spec (C : Context Q) {u : Ideal (𝓞 F)} (hu : u ∈ C.columns) :
    Squarefree u ∧ u ⊔ c = ⊤ ∧ u ⊔ C.d = ⊤ ∧ Q.cls (C.d * u) = C.g := by
  obtain ⟨hu, hdu, hcl⟩ := Finset.mem_filter.mp hu
  have hus := (Sieve.mem_idealAdmissibleFinset F c _ u).mp hu
  have hdus := (Sieve.mem_paperShell F c C.N (C.d * u)).mp hdu
  exact ⟨hus.1, hus.2.1, by simpa only [sup_comm] using
    (sup_of_rel (squarefree_mul_iff.mp hdus.1).1), hcl⟩

private lemma core_spec (C : Context Q) {B : ℝ} {unit : Bool} {r : Ideal (𝓞 F)}
    (hr : r ∈ C.reflectedCoreRows B unit) : r ⊔ c = ⊤ := by
  cases unit with
  | false => exact ((Sieve.mem_paperShell F c B r).mp (Finset.mem_filter.mp hr).1).2.1
  | true => exact (Finset.mem_filter.mp hr).2.2.1

private lemma primitive_core (C : Context Q)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (a : Ideal (𝓞 F)) (hac : a ⊔ c = ⊤) :
    C.primitive p hp a = (Q.χ p.1) a * star ((Q.χ p.2) a) := by
  by_cases ha0 : a = ⊥
  · subst a
    simp [RayOperations.map_bot]
  have hupper : ∀ u, Squarefree u → u ⊔ c = ⊤ → a ⊔ u = ⊤ →
      a ⊔ Q.cond u = ⊤ := by
    intro u hu huc hau
    have h : Q.cond u ∣ u * c := by
      simpa only [C.core] using C.D.all_conductor_dvd u hu huc
    exact top_unique ((sup_mul hau hac).symm.trans_le
      (sup_le_sup_left (Ideal.dvd_iff_le.mp h) a))
  have hlower : ∀ u, Squarefree u → u ⊔ c = ⊤ → a ⊔ u ≠ ⊤ →
      a ⊔ Q.cond u ≠ ⊤ := by
    intro u hu huc hau hcond
    have h : u ∣ Q.cond u := C.D.index_dvd_conductor u hu (by simpa [C.core] using huc)
    exact hau (top_unique (hcond.symm.trans_le
      (sup_le_sup_left (Ideal.dvd_iff_le.mp h) a)))
  by_cases hauv : a ⊔ (p.1 * p.2) = ⊤
  · have hau : a ⊔ p.1 = ⊤ := top_unique (hauv.symm.trans_le
        (sup_le_sup_left Ideal.mul_le_left a))
    have hav : a ⊔ p.2 = ⊤ := top_unique (hauv.symm.trans_le
        (sup_le_sup_left Ideal.mul_le_right a))
    exact (C.primitive_spec p hp).2.1 a
      (sup_mul (hupper _ hp.hu hp.huc hau) (hupper _ hp.hv hp.hvc hav))
  · have hzero : C.primitive p hp a = 0 :=
      ((C.primitive p hp).eq_zero_iff' a).mpr (Or.inr hauv)
    have hor : a ⊔ p.1 ≠ ⊤ ∨ a ⊔ p.2 ≠ ⊤ := by
      by_contra h
      push Not at h
      exact hauv (sup_mul h.1 h.2)
    rcases hor with hu | hv
    · have hz := ((Q.χ p.1).eq_zero_iff' a).mpr (Or.inr (hlower _ hp.hu hp.huc hu))
      simp [hzero, hz]
    · have hz := ((Q.χ p.2).eq_zero_iff' a).mpr (Or.inr (hlower _ hp.hv hp.hvc hv))
      simp [hzero, hz]

set_option maxHeartbeats 1000000 in

theorem primitive_supported_transport (D : Sieve.AllIndexNormalizedFamilyData Q) :
    ∃ J : ℕ, 0 < J ∧
      ∀ C : Context Q, C.D = D →
      ∀ B : ℝ, ∀ unit : Bool, (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        SupportedTransport C B unit J := by
  refine ⟨1, by decide, ?_⟩
  intro C hD B unit hunit hM hN hB hBK hKM
  have hc : c ≠ ⊥ := C.D.original_ne_bot
  have hS : ∀ u ∈ C.columns, Squarefree u ∧ u ⊔ c = ⊤ := by
    intro u hu
    exact ⟨(column_spec C hu).1, (column_spec C hu).2.1⟩
  have hclass : ∀ u ∈ C.columns, ∀ v ∈ C.columns, Q.cls u = Q.cls v := by
    intro u hu v hv
    have hh := (column_spec C hu).2.2.2.trans (column_spec C hv).2.2.2.symm
    rw [Q.cls_mul C.d u C.hdc (hS u hu).2, Q.cls_mul C.d v C.hdc (hS v hv).2] at hh
    exact mul_left_cancel hh
  obtain ⟨phase, hn, hphase⟩ :=
    PrimitivePhases.primitive_pair_phase_separation Q hc C.columns hS hclass
  intro e he t ht
  let z := e * t
  have he0 : e ≠ ⊥ := ne_bot_of_mem_idealDivisors he
  have htS := (mem_squarefreeBadPool hc).mp ht
  have hz0 : z ≠ ⊥ := mul_ne_zero he0 htS.1
  have hzcols : ∀ u ∈ C.columns, z ⊔ u = ⊤ := by
    intro u hu
    have hs := column_spec C hu
    have hr0 : (c * C.d).radical ≠ ⊥ := by
      intro h
      exact (mul_ne_zero hc C.hd0) (bot_unique (h ▸ Ideal.le_radical))
    have hediv : e ∣ c * C.d :=
      ((mem_idealDivisors hr0).mp he).trans (Ideal.dvd_iff_le.mpr Ideal.le_radical)
    have hue : u ⊔ e = ⊤ := top_unique ((sup_mul hs.2.1 hs.2.2.1).symm.trans_le
      (sup_le_sup_left (Ideal.dvd_iff_le.mp hediv) u))
    have hut : u ⊔ t = ⊤ := by
      apply sup_of_rel
      apply IsRelPrime.symm
      apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors htS.1).mpr
      intro p hpt hpu hp
      exact hp.not_isUnit ((rel_of_sup hs.2.1) hpu (htS.2.2 p hp hpt))
    exact (by simpa only [sup_comm] using sup_mul hue hut)
  let f : Ideal (𝓞 F) → ℂ := fun u => if u ∈ C.columns then phase u z else 0
  refine ⟨fun _ => f, fun _ => f, ?_, ?_, ?_⟩
  · intro i u
    dsimp [f]
    split_ifs with hu
    · exact hn u hu z
    · simp
  · intro i u
    dsimp [f]
    split_ifs with hu
    · exact hn u hu z
    · simp
  intro p hp hpv r hr
  have hpc := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
  have hz := hphase p.1 hpc.1 p.2 hpc.2 hpv.huv (C.primitive p hpv)
    (C.primitive_spec p hpv).2.1 z hz0 hzcols
  have hcore := primitive_core C p hpv r (core_spec C hr)
  have hmul : C.primitive p hpv e * C.primitive p hpv (t * r) =
      C.primitive p hpv z * C.primitive p hpv r := by
    rw [(C.primitive p hpv).map_mul', (C.primitive p hpv).map_mul']
    exact (mul_assoc _ _ _).symm
  rw [hmul, hz, hcore]
  simp only [Fin.sum_univ_one, f, if_pos hpc.1, if_pos hpc.2]
  ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.LargeDivisors.SupportedRowsAndReflectedProductBounds
section









section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedRows

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

theorem reflected_weighted_sum_le (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hB : 1 ≤ B)
    (g : Ideal (𝓞 F) → ℝ) (hg : ∀ a, 0 ≤ g a) :
    (∑ a ∈ C.reflectedRows B unit, Real.sqrt (B / norm a) * g a) ≤
      ∑ t ∈ squarefreeBadPool c, ∑ r ∈ C.reflectedCoreRows B unit, g (t * r) := by
  have hweight : ∀ a ∈ C.reflectedRows B unit, Real.sqrt (B / norm a) ≤ 1 := by
    intro a ha
    obtain ⟨⟨t, r⟩, htr, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, hmask⟩ := Finset.mem_filter.mp htr
    have hr := (Finset.mem_product.mp hprod).2
    have ht0 : t ≠ ⊥ := by
      intro ht0
      exact hmask.2.2 (by simp [ht0])
    have htn : 1 ≤ norm t := by
      dsimp [norm]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr ht0)
    have hrn : B ≤ norm r := by
      cases unit with
      | false =>
        exact ((Sieve.mem_paperShell F c B r).mp (Finset.mem_filter.mp hr).1).2.2.1.le
      | true =>
        have heq : r = ⊤ := Finset.mem_singleton.mp (Finset.mem_filter.mp hr).1
        rw [heq, hunit rfl]
        simp [norm]
    have han : B ≤ norm (t * r) := by
      have hnorm : norm (t * r) = norm t * norm r := by simp [norm, map_mul]
      rw [hnorm]
      exact hrn.trans (le_mul_of_one_le_left (by dsimp [norm]; positivity) htn)
    apply Real.sqrt_le_one.mpr
    exact (div_le_one (lt_of_lt_of_le zero_lt_one (hB.trans han))).mpr han
  calc
    _ ≤ ∑ a ∈ C.reflectedRows B unit, g a := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_of_le_one_left (hg a) (hweight a ha)
    _ ≤ ∑ tr ∈ C.reflectedRowIndices B unit, g (tr.1 * tr.2) :=
      Finset.sum_image_le_of_nonneg (fun a _ => hg a)
    _ ≤ ∑ tr ∈ (squarefreeBadPool c) ×ˢ C.reflectedCoreRows B unit,
        g (tr.1 * tr.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun tr _ _ => hg _)
    _ = _ := Finset.sum_product _ _ _

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedRows

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorEnergy (C : Context Q) (f : Ideal (𝓞 F)) : ℝ :=
  ∑ u ∈ C.columns,
    if f ∣ u then
      (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
        ‖C.lam (C.d * u)‖ ^ 2
    else 0

def rowDivisorBlock (C : Context Q) (e f₁ f₂ a : Ideal (𝓞 F)) : ℂ :=
  C.pairSum fun p hp =>
    if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
      C.coefficient p * C.primitive p hp e * C.primitive p hp a
    else 0

theorem chosen_primitive_on_core (C : Context Q)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : Context.ValidPair C p)
    (r : Ideal (𝓞 F)) (hrc : r ⊔ c = ⊤) :
    C.primitive p hp r = (Q.χ p.1) r * star ((Q.χ p.2) r) := by
  have hnorm := DedekindZetaZeroFree.LargeSieve.algebra_normalized_reciprocity F c Q C.D.bad
    C.D.bad_ne_bot C.D.original_dvd_bad
    (fun a ha hac => ⟨C.D.index_dvd_conductor a ha hac,
      C.D.conductor_dvd_index_bad a ha hac⟩)
  have huc : p.1 ⊔ C.D.bad = ⊤ := by simpa only [C.core] using hp.huc
  have hvc : p.2 ⊔ C.D.bad = ⊤ := by simpa only [C.core] using hp.hvc
  obtain ⟨φ, -, hφ⟩ := hnorm.2.2 p.1 p.2 hp.hu huc hp.hv hvc hp.huv
    hp.hquotientClass
  have hmod : p.1 * p.2 ≠ ⊥ := mul_ne_zero hp.hu0 hp.hv0
  have hq : c * (Q.cond p.1 * Q.cond p.2) ≠ ⊥ := by
    exact mul_ne_zero C.D.original_ne_bot
      (mul_ne_zero (Q.primitive p.1 hp.hu hp.huc).1
        (Q.primitive p.2 hp.hv hp.hvc).1)
  have heq : ∀ I, C.primitive p hp I = φ I := by
    apply DedekindZetaZeroFree.LargeSieve.RayComparison.away_uniqueness hmod hq
    intro I _ hI
    have hcop : I ⊔ p.1 * p.2 = ⊤ ∧ I ⊔ c = ⊤ ∧
        I ⊔ (Q.cond p.1 * Q.cond p.2) = ⊤ := by
      simpa only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff,
        and_assoc] using hI
    rw [(C.primitive_spec p hp).2.1 I hcop.2.2,
      hφ I (by simpa only [C.core] using hcop.2.1),
      DedekindZetaZeroFree.LargeSieve.quadraticFamily_conj Q hp.hv hp.hvc I]
  rw [heq r, hφ r (by simpa only [C.core] using hrc)]
  change _ = (Q.χ p.1) r * starRingEnd ℂ ((Q.χ p.2) r)
  rw [DedekindZetaZeroFree.LargeSieve.quadraticFamily_conj Q hp.hv hp.hvc r]

theorem chosen_primitive_phase_core (C : Context Q) :
    ∃ phase : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ,
      (∀ u ∈ C.columns, ∀ z, ‖phase u z‖ ≤ 1) ∧
      ∀ p ∈ C.pairs, ∀ hp : Context.ValidPair C p,
      ∀ z, z ≠ ⊥ → (∀ u ∈ C.columns, z ⊔ u = ⊤) →
      ∀ r, r ⊔ c = ⊤ →
        C.primitive p hp z * C.primitive p hp r =
          (phase p.1 z * (Q.χ p.1) r) *
            star (phase p.2 z * (Q.χ p.2) r) := by
  have hcols : ∀ u ∈ C.columns, Squarefree u ∧ u ⊔ c = ⊤ := by
    intro u hu
    have h := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (Finset.mem_filter.mp hu).1
    exact ⟨h.1, h.2.1⟩
  have hclass : ∀ u ∈ C.columns, ∀ v ∈ C.columns, Q.cls u = Q.cls v := by
    intro u hu v hv
    letI := Q.instGroup
    have hum := (Finset.mem_filter.mp hu).2.2
    have hvm := (Finset.mem_filter.mp hv).2.2
    have hh : Q.cls (C.d * u) = Q.cls (C.d * v) := hum.trans hvm.symm
    rw [Q.cls_mul C.d u C.hdc (hcols u hu).2,
      Q.cls_mul C.d v C.hdc (hcols v hv).2] at hh
    exact mul_left_cancel hh
  obtain ⟨phase, hphase, hsplit⟩ := PrimitivePhases.primitive_pair_phase_separation Q
    C.D.original_ne_bot C.columns hcols hclass
  refine ⟨phase, hphase, ?_⟩
  intro p hpairs hp z hz hzc r hrc
  have hpcols := Finset.mem_product.mp (Finset.mem_filter.mp hpairs).1
  rw [hsplit p.1 hpcols.1 p.2 hpcols.2 hp.huv (C.primitive p hp)
    (C.primitive_spec p hp).2.1 z hz hzc, chosen_primitive_on_core C p hp r hrc,
    star_mul]
  ring

theorem mobius_divisor_coprime_columns (C : Context Q)
    (e : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors) :
    e ≠ ⊥ ∧ ∀ u ∈ C.columns, e ⊔ u = ⊤ := by
  have hcd : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have hrad : (c * C.d).radical ≠ ⊥ := by
    intro hh
    exact hcd (bot_unique (hh ▸ Ideal.le_radical))
  have hediv : e ∣ c * C.d := by
    exact Ideal.dvd_iff_le.mpr (le_trans Ideal.le_radical
      (Ideal.dvd_iff_le.mp ((mem_idealDivisors hrad).mp he)))
  refine ⟨ne_bot_of_mem_idealDivisors he, ?_⟩
  intro u hu
  have h := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (Finset.mem_filter.mp hu).1
  have hdu : Squarefree (C.d * u) :=
    ((Sieve.mem_paperShell _ _ _ _).mp (Finset.mem_filter.mp hu).2.1).1
  have hrel : IsRelPrime C.d u := (squarefree_mul_iff.mp hdu).1
  have hdcoprime : C.d ⊔ u = ⊤ := by
    rw [← Ideal.gcd_eq_sup]
    exact Ideal.isUnit_iff.mp (gcd_isUnit_iff_isRelPrime.mpr hrel)
  have hcu : c ⊔ u = ⊤ := by simpa only [sup_comm] using h.2.1
  have hmult : c * C.d ⊔ u = ⊤ :=
    ((Ideal.isCoprime_iff_sup_eq.mpr hcu).mul_left
      (Ideal.isCoprime_iff_sup_eq.mpr hdcoprime)).sup_eq
  apply top_unique
  rw [← hmult]
  exact sup_le_sup_right (Ideal.dvd_iff_le.mp hediv) u

theorem finite_coprime_sum_bound
    (R U V : Finset (Ideal (𝓞 F)))
    (hU : ∀ u ∈ U, u ≠ ⊥) (hV : ∀ v ∈ V, v ≠ ⊥)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hUA : ∀ z : Ideal (𝓞 F) → ℂ, (∑ r ∈ R, ‖∑ u ∈ U, z u * (Q.χ u) r‖^2) ≤ A * ∑ u ∈ U, ‖z u‖^2)
    (hVB : ∀ z : Ideal (𝓞 F) → ℂ, (∑ r ∈ R, ‖∑ v ∈ V, z v * (Q.χ v) r‖^2) ≤ B * ∑ v ∈ V, ‖z v‖^2)
    (x y : Ideal (𝓞 F) → ℂ) :
    (∑ r ∈ R, ‖∑ u ∈ U, ∑ v ∈ V, if u ⊔ v = ⊤ then
      x u * star (y v) * (Q.χ u) r * star ((Q.χ v) r) else 0‖) ≤
      Real.sqrt (A*B) * Real.sqrt
        ((∑ u ∈ U, (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors u).toFinset.card * ‖x u‖^2) *
         (∑ v ∈ V, (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors v).toFinset.card * ‖y v‖^2)) := by
  have h := Sieve.DivisorSeparation.rectangle_operator_bound Q
    {⊤} {⊤} R U V hU hV A B hA hB
    (by intro d hd z; have hd' : d = ⊤ := Finset.mem_singleton.mp hd; subst d; simpa using hUA z)
    (by intro d hd z; have hd' : d = ⊤ := Finset.mem_singleton.mp hd; subst d; simpa using hVB z) x y
  simp only [Sieve.DivisorSeparation.idealDivisorRectangle, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, one_mul] at h
  have htop : ∀ u : Ideal (𝓞 F), (⊤ : Ideal (𝓞 F)) ∣ u := fun u =>
    by simpa only [← Ideal.one_eq_top] using one_dvd u
  have hfilter : ∀ u : Ideal (𝓞 F), ({⊤} : Finset (Ideal (𝓞 F))).filter (fun d => d ∣ u) = {⊤} := by
    intro u; apply Finset.filter_eq_self.mpr
    intro d hd; rw [Finset.mem_singleton.mp hd]; exact htop u
  simp only [htop, and_true, hfilter, Finset.card_singleton,
    Nat.cast_one, mul_one, starRingEnd_apply] at h
  rw [mul_assoc (A*B)] at h
  have hs := Real.le_sqrt_of_sq_le h
  simpa only [Real.sqrt_mul (mul_nonneg hA hB)] using hs

theorem supported_factor_coprime_columns (C : Context Q)
    (t : Ideal (𝓞 F)) (ht : t ∈ squarefreeBadPool c) :
    t ≠ ⊥ ∧ ∀ u ∈ C.columns, t ⊔ u = ⊤ := by
  obtain ⟨ht0, -, hsupp⟩ := (mem_squarefreeBadPool C.D.original_ne_bot).mp ht
  refine ⟨ht0, ?_⟩
  intro u hu
  have huc := ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
    (Finset.mem_filter.mp hu).1).2.1
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (t ⊔ u) hne
  have hpt : p ∣ t := Ideal.dvd_iff_le.mpr (le_trans le_sup_left hle)
  have hp0 : p ≠ ⊥ := by
    intro heq
    exact ht0 (eq_bot_iff.mpr (heq ▸ Ideal.dvd_iff_le.mp hpt))
  have hpc : p ∣ c := hsupp p (Ideal.prime_of_isPrime hp0 hp.isPrime) hpt
  exact hp.ne_top (top_unique (huc ▸ sup_le
    (le_trans le_sup_right hle) (Ideal.dvd_iff_le.mp hpc)))

theorem supported_primitive_phase_core (C : Context Q) :
    ∃ phase : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ,
      (∀ u ∈ C.columns, ∀ z, ‖phase u z‖ ≤ 1) ∧
      ∀ e ∈ C.mobiusDivisors, ∀ t ∈ squarefreeBadPool c,
      ∀ p ∈ C.pairs, ∀ hp : Context.ValidPair C p,
      ∀ r, r ⊔ c = ⊤ →
        C.primitive p hp e * C.primitive p hp (t * r) =
          (phase p.1 (e * t) * (Q.χ p.1) r) *
            star (phase p.2 (e * t) * (Q.χ p.2) r) := by
  obtain ⟨phase, hphase, hsplit⟩ := chosen_primitive_phase_core C
  refine ⟨phase, hphase, ?_⟩
  intro e he t ht p hpairs hp r hrc
  obtain ⟨he0, hecols⟩ := mobius_divisor_coprime_columns C e he
  obtain ⟨ht0, htcols⟩ := supported_factor_coprime_columns C t ht
  have hetcols : ∀ u ∈ C.columns, e * t ⊔ u = ⊤ := by
    intro u hu
    exact ((Ideal.isCoprime_iff_sup_eq.mpr (hecols u hu)).mul_left
      (Ideal.isCoprime_iff_sup_eq.mpr (htcols u hu))).sup_eq
  have hh := hsplit p hpairs hp (e * t) (mul_ne_zero he0 ht0) hetcols r hrc
  rw [(C.primitive p hp).map_mul' e t] at hh
  rw [(C.primitive p hp).map_mul' t r]
  simpa only [mul_assoc] using hh

theorem rowDivisorBlock_eq_phase_sum (C : Context Q)
    (phase : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ)
    (hphase : ∀ e ∈ C.mobiusDivisors, ∀ t ∈ squarefreeBadPool c,
      ∀ p ∈ C.pairs, ∀ hp : Context.ValidPair C p,
      ∀ r, r ⊔ c = ⊤ → C.primitive p hp e * C.primitive p hp (t*r) =
        (phase p.1 (e*t) * (Q.χ p.1) r) * star (phase p.2 (e*t) * (Q.χ p.2) r))
    (e : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors)
    (t : Ideal (𝓞 F)) (ht : t ∈ squarefreeBadPool c)
    (f₁ f₂ r : Ideal (𝓞 F)) (hrc : r ⊔ c = ⊤) :
    rowDivisorBlock C e f₁ f₂ (t*r) =
      ∑ p ∈ C.pairs, if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
        (C.lam (C.d*p.1) * phase p.1 (e*t)) *
          star (C.lam (C.d*p.2) * phase p.2 (e*t)) *
          (Q.χ p.1) r * star ((Q.χ p.2) r)
      else 0 := by
  unfold rowDivisorBlock Context.pairSum
  apply Finset.sum_congr rfl
  intro p hp
  have hpvalid : Context.ValidPair C p := (Finset.mem_filter.mp hp).2
  rw [dif_pos hpvalid]
  dsimp only
  split_ifs with h
  · rw [mul_assoc, hphase e he t ht p hp hpvalid r hrc]
    simp only [Context.coefficient, star_mul]
    ring
  · rfl

theorem supported_divisible_pair_bound
    (D : Sieve.AllIndexNormalizedFamilyData Q) :
    ∃ H : ℝ, 0 < H ∧
      ∀ (C : Context Q), C.D = D →
      ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
      ∀ e ∈ C.mobiusDivisors,
      ∀ (P : ℝ × ℝ), P ∈ admissibleRectangles C B →
      ∀ f₁ f₂ : Ideal (𝓞 F),
        ErrorRectangles.InBin P.1 f₁ → ErrorRectangles.InBin P.2 f₂ →
        (∑ a ∈ C.reflectedRows B unit,
            Real.sqrt (B / norm a) * ‖rowDivisorBlock C e f₁ f₂ a‖) ≤
          H * Real.sqrt
            (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
             ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
            Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂) := by
  obtain ⟨A, hA, hcore⟩ := SupportedRows.core_divisible_pair_bound D
  let n : ℝ := (squarefreeBadPool c).card
  refine ⟨(n + 1) * A, mul_pos (by dsimp [n]; positivity) hA, ?_⟩
  intro C hCD B unit hunit hM hN hB hBK hKM hn hnN e he P hP f₁ f₂ hf₁ hf₂
  obtain ⟨phase, hphase, hsplit⟩ := supported_primitive_phase_core C
  have hends := ErrorRectangles.rectangle_endpoints C P (Finset.mem_filter.mp hP).1
  have hPf₁ : P.1 ≤ norm f₁ := by
    have hh := hf₁.2.1
    split_ifs at hh with hp
    · simpa only [hp] using hh
    · exact hh.le
  have hPf₂ : P.2 ≤ norm f₂ := by
    have hh := hf₂.2.1
    split_ifs at hh with hp
    · simpa only [hp] using hh
    · exact hh.le
  have hrows := SupportedRows.reflected_core_rows_subset C B unit hunit hB
  have hlocal : ∀ t ∈ squarefreeBadPool c,
      (∑ r ∈ C.reflectedCoreRows B unit, ‖rowDivisorBlock C e f₁ f₂ (t * r)‖) ≤
        A * Real.sqrt
          (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
           ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
          Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂) := by
    intro t ht
    let x : Ideal (𝓞 F) → ℂ := fun u => C.lam (C.d * u) * phase u (e * t)
    have hx : ∀ u ∈ C.columns, ‖x u‖ ≤ ‖C.lam (C.d * u)‖ := by
      intro u hu
      dsimp [x]
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hphase u hu (e * t))
    have hh := hcore C hCD hN B P.1 P.2 hB hends.1 hends.2.1 f₁ f₂
      hf₁.1 hf₂.1 hPf₁ hPf₂ (C.reflectedCoreRows B unit) hrows x x hx hx
    have heq : ∀ r ∈ C.reflectedCoreRows B unit,
        rowDivisorBlock C e f₁ f₂ (t * r) =
          SupportedRows.coreBlock C f₁ f₂ x x r := by
      intro r hr
      have hrc := ((Sieve.mem_idealAdmissibleFinset F c (2 * B) r).mp (hrows hr)).2.1
      simpa only [SupportedRows.coreBlock, x] using
        rowDivisorBlock_eq_phase_sum C phase hsplit e he t ht f₁ f₂ r hrc
    calc
      _ = ∑ r ∈ C.reflectedCoreRows B unit,
          ‖SupportedRows.coreBlock C f₁ f₂ x x r‖ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [heq r hr]
      _ ≤ _ := by simpa only [SupportedRows.energy, divisorEnergy] using hh
  calc
    _ ≤ ∑ t ∈ squarefreeBadPool c, ∑ r ∈ C.reflectedCoreRows B unit,
        ‖rowDivisorBlock C e f₁ f₂ (t * r)‖ :=
      SupportedRows.reflected_weighted_sum_le C B unit hunit hB
        (fun a => ‖rowDivisorBlock C e f₁ f₂ a‖) (fun a => norm_nonneg _)
    _ ≤ ∑ t ∈ squarefreeBadPool c,
        A * Real.sqrt
          (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
           ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
          Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂) :=
      Finset.sum_le_sum hlocal
    _ = n * A * Real.sqrt
          (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
           ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
          Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp [n]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith : n ≤ n + 1) hA.le

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Errors.LargeDualRectangles
section






section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorBin (P : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F (2 * P)).filter (ErrorRectangles.InBin P)

def binEnergy (C : Context Q) (P : ℝ) : ℝ :=
  ∑ f ∈ divisorBin (F := F) P, divisorEnergy C f

private lemma scalar_identity (M B E J A : ℝ) (hM : 0 < M) (hB : 0 < B)
    (hE : 0 < E) (hJ : 0 < J) (hA : 0 < A) :
    M / (E * Real.sqrt J) * Real.sqrt (E * J / M / A) =
      (1 / Real.sqrt E) * Real.sqrt (M / B) * Real.sqrt (B / A) := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_mul hE.le, Real.sqrt_div hM.le, Real.sqrt_div hB.le]
  have se := Real.sq_sqrt hE.le
  have sm := Real.sq_sqrt hM.le
  have sb := Real.sq_sqrt hB.le
  have hse := (Real.sqrt_pos.mpr hE).ne'
  have hsm := (Real.sqrt_pos.mpr hM).ne'
  have hsb := (Real.sqrt_pos.mpr hB).ne'
  have hsj := (Real.sqrt_pos.mpr hJ).ne'
  have hsa := (Real.sqrt_pos.mpr hA).ne'
  field_simp
  nlinarith
private lemma energy_nonneg (C : Context Q) (f : Ideal (𝓞 F)) : 0 ≤ divisorEnergy C f := by
  unfold divisorEnergy
  apply Finset.sum_nonneg
  intro u hu
  split <;> positivity
private lemma bin_cauchy (C : Context Q) (P : ℝ) :
    (∑ f ∈ divisorBin (F := F) P, Real.sqrt (divisorEnergy C f)) ≤
      Real.sqrt ((divisorBin (F := F) P).card : ℝ) * Real.sqrt (binEnergy C P) := by
  simpa [binEnergy] using Real.sum_sqrt_mul_sqrt_le (divisorBin (F := F) P)
    (f := fun _ => 1) (g := divisorEnergy C) (fun _ => by norm_num) (energy_nonneg C)
private lemma bin_count (A : ℝ) (hcount : ∀ X : ℝ, 1 ≤ X →
    ((boundedNormIdeals F X).card : ℝ) ≤ A * X) (P : ℝ) (hP : 1 ≤ P) :
    ((divisorBin (F := F) P).card : ℝ) ≤ 2 * A * P := by
  calc
    _ ≤ ((boundedNormIdeals F (2 * P)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ A * (2 * P) := hcount _ (by linarith)
    _ = _ := by ring
private lemma bin_double_cauchy (C : Context Q) (A : ℝ) (hA : 1 ≤ A)
    (hcount : ∀ X : ℝ, 1 ≤ X → ((boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (P : ℝ × ℝ) (hP1 : 1 ≤ P.1) (hP2 : 1 ≤ P.2) :
    (∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
      Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂)) ≤
      (2 * A) * Real.sqrt (P.1 * P.2) *
        Real.sqrt (binEnergy C P.1 * binEnergy C P.2) := by
  have hn (P : ℝ) : 0 ≤ binEnergy C P := Finset.sum_nonneg (fun _ _ => energy_nonneg C _)
  have hc (P : ℝ) (hP : 1 ≤ P) :
      (∑ f ∈ divisorBin (F := F) P, Real.sqrt (divisorEnergy C f)) ≤
        Real.sqrt (2 * A * P) * Real.sqrt (binEnergy C P) :=
    (bin_cauchy C P).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (bin_count A hcount P hP)) (Real.sqrt_nonneg _))
  calc
    _ = (∑ f ∈ divisorBin (F := F) P.1, Real.sqrt (divisorEnergy C f)) *
        (∑ f ∈ divisorBin (F := F) P.2, Real.sqrt (divisorEnergy C f)) := by
      simp_rw [Real.sqrt_mul (energy_nonneg C _), Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ (Real.sqrt (2 * A * P.1) * Real.sqrt (binEnergy C P.1)) *
        (Real.sqrt (2 * A * P.2) * Real.sqrt (binEnergy C P.2)) :=
      mul_le_mul (hc _ hP1) (hc _ hP2) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
        (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * A),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * A),
        Real.sqrt_mul (by linarith : 0 ≤ P.1), Real.sqrt_mul (hn P.1)]
      have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * A)
      calc
        _ = (Real.sqrt (2 * A)) ^ 2 * (Real.sqrt P.1 * Real.sqrt P.2) *
          (Real.sqrt (binEnergy C P.1) * Real.sqrt (binEnergy C P.2)) := by ring
        _ = _ := by rw [hs]

private lemma bin_divisors_eq (P : ℝ) (u : Ideal (𝓞 F)) (hu : u ≠ ⊥) :
    binDivisors P u = (divisorBin (F := F) P).filter (fun f => f ∣ u) := by
  ext f
  simp only [binDivisors, divisorBin, Finset.mem_filter, mem_idealDivisors hu,
    mem_boundedNormIdeals]
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨⟨hb.2.2, hb⟩, hd⟩
  · rintro ⟨⟨_, hb⟩, hd⟩
    exact ⟨hd, hb⟩
private lemma row_nonzero (C : Context Q) (B : ℝ) (unit : Bool)
    (a : Ideal (𝓞 F)) (ha : a ∈ C.reflectedRows B unit) : a ≠ ⊥ := by
  obtain ⟨tr, ht, rfl⟩ := Finset.mem_image.mp ha
  exact (Finset.mem_filter.mp ht).2.2.2
private lemma norm_pos (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) : 0 < norm a := by
  unfold norm
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha)
private lemma scalar_complex (C : Context Q) (M B E J A : ℝ) (hM : 0 < M) (hB : 0 < B)
    (hE : 0 < E) (hJ : 0 < J) (hA : 0 < A) :
    (M : ℂ) / ((E : ℂ) * (Real.sqrt J : ℂ)) * (Real.sqrt (E * J / M / A) : ℂ) =
      (1 / Real.sqrt E : ℝ) * (Real.sqrt (M / B) : ℂ) * (Real.sqrt (B / A) : ℂ) := by
  exact_mod_cast scalar_identity M B E J A hM hB hE hJ hA
private lemma prefactor_row (C : Context Q) (B : ℝ) (e a : Ideal (𝓞 F))
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (hM : 0 < C.M) (hB : 0 < B) (he : e ≠ ⊥) (ha : a ≠ ⊥) :
    C.prefactor e p hp * (Real.sqrt (C.dualScale e p / norm a) : ℂ) =
      (UniqueFactorizationMonoid.moebius e : ℂ) *
      (1 / Real.sqrt (norm e) : ℝ) * (Real.sqrt (C.M / B) : ℂ) *
      (Real.sqrt (B / norm a) : ℂ) * C.primitive p hp e := by
  have hj : p.1 * p.2 ≠ ⊥ := by
    simpa only [← Ideal.zero_eq_bot] using mul_ne_zero (by simpa using hp.hu0) (by simpa using hp.hv0)
  unfold Context.prefactor Context.dualScale
  have hs := scalar_complex C C.M B (norm e) (norm (p.1*p.2)) (norm a)
    hM hB (norm_pos e he) (norm_pos _ hj) (norm_pos a ha)
  calc
    _ = (UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e *
      ((C.M : ℂ) / ((norm e : ℂ) * (Real.sqrt (norm (p.1*p.2)) : ℂ)) *
      (Real.sqrt (norm e * norm (p.1*p.2) / C.M / norm a) : ℂ)) := by ring
    _ = _ := by rw [hs]; ring
 def weight (C : Context Q) (B : ℝ) (e f₁ f₂ : Ideal (𝓞 F)) : ℂ :=
  if C.Z1 B e < norm (f₁ * f₂) then
    (UniqueFactorizationMonoid.moebius (f₁ * f₂) : ℂ) / (norm (f₁ * f₂) : ℂ)
  else 0
private lemma bucket_eq (C : Context Q) (B : ℝ) (unit : Bool) (e : Ideal (𝓞 F))
    (P : ℝ × ℝ) (hM : 0 < C.M) (hB : 0 < B) (he : e ≠ ⊥) :
    bucket C B unit e P =
    ((UniqueFactorizationMonoid.moebius e : ℂ) *
      (1 / Real.sqrt (norm e) : ℝ) * (Real.sqrt (C.M / B) : ℂ) * (C.kappa * C.mass)) *
      ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
        weight C B e f₁ f₂ * ∑ a ∈ C.reflectedRows B unit,
          (Real.sqrt (B / norm a) : ℂ) * rowDivisorBlock C e f₁ f₂ a := by
  unfold bucket Context.pairSum
  simp_rw [Finset.mul_sum]
  simp_rw [rowDivisorBlock, Context.pairSum, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := C.reflectedRows B unit) (t := C.pairs),
    Finset.sum_comm (s := divisorBin (F := F) P.2) (t := C.pairs),
    Finset.sum_comm (s := divisorBin (F := F) P.1) (t := C.pairs)]
  apply Finset.sum_congr rfl
  intro p hp
  simp_rw [Finset.sum_comm (s := divisorBin (F := F) P.2) (t := C.reflectedRows B unit),
    Finset.sum_comm (s := divisorBin (F := F) P.1) (t := C.reflectedRows B unit)]
  by_cases hpv : C.ValidPair p
  · simp only [dif_pos hpv]
    unfold bucketDensity
    rw [bin_divisors_eq _ _ hpv.hu0, bin_divisors_eq _ _ hpv.hv0]
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro f₁ hf₁
    by_cases hd₁ : f₁ ∣ p.1
    · simp only [if_pos hd₁, Finset.mul_sum, true_and]
      apply Finset.sum_congr rfl
      intro f₂ hf₂
      by_cases hd₂ : f₂ ∣ p.2
      · simp only [if_pos hd₂, if_pos (And.intro hd₁ hd₂)]
        have hs := prefactor_row C B e a p hpv hM hB he (row_nonzero C B unit a ha)
        unfold weight
        calc
          _ = C.coefficient p * (C.prefactor e p hpv *
            (Real.sqrt (C.dualScale e p / norm a) : ℂ)) * C.primitive p hpv a *
            (C.kappa * C.mass) *
              (if C.Z1 B e < norm (f₁ * f₂) then
                (UniqueFactorizationMonoid.moebius (f₁ * f₂) : ℂ) / (norm (f₁ * f₂) : ℂ)
               else 0) := by ring
          _ = _ := by rw [hs]; ring
      · simp [hd₂]
    · simp [hd₁]
  · simp [hpv]

private lemma weight_bound (C : Context Q) (B : ℝ) (e f₁ f₂ : Ideal (𝓞 F))
    (P : ℝ × ℝ) (hP1 : 1 ≤ P.1) (hP2 : 1 ≤ P.2)
    (hf₁ : ErrorRectangles.InBin P.1 f₁) (hf₂ : ErrorRectangles.InBin P.2 f₂) :
    ‖weight C B e f₁ f₂‖ ≤ 1 / (P.1 * P.2) := by
  have low (P : ℝ) (f : Ideal (𝓞 F)) (hf : ErrorRectangles.InBin P f) : P ≤ norm f := by
    by_cases h : P = 1
    · simpa [h] using hf.2.1
    · exact le_of_lt (by simpa [h] using hf.2.1)
  have hn : 0 < norm (f₁*f₂) := norm_pos _ (by
    simpa only [← Ideal.zero_eq_bot] using mul_ne_zero (by simpa using hf₁.1) (by simpa using hf₂.1))
  have hl : P.1 * P.2 ≤ norm (f₁ * f₂) := by
    have hh := mul_le_mul (low _ _ hf₁) (low _ _ hf₂) (by linarith : 0 ≤ P.2)
      (norm_pos _ hf₁.1).le
    simpa [norm, map_mul] using hh
  have hm : ‖(UniqueFactorizationMonoid.moebius (f₁*f₂) : ℂ)‖ ≤ 1 := by
    rw [UniqueFactorizationMonoid.moebius]; split <;> simp
  unfold weight
  split
  · rw [norm_div]
    have hn' : ‖(norm (f₁*f₂) : ℂ)‖ = norm (f₁*f₂) := by simp [Complex.norm_real, abs_of_pos hn]
    rw [hn']
    exact (div_le_div_of_nonneg_right hm hn.le).trans (one_div_le_one_div_of_le (by positivity) hl)
  · simp only [norm_zero]
    positivity
private lemma norm_row_sum (C : Context Q) (B : ℝ) (unit : Bool) (e f₁ f₂ : Ideal (𝓞 F)) :
    ‖∑ a ∈ C.reflectedRows B unit, (Real.sqrt (B / norm a) : ℂ) *
      rowDivisorBlock C e f₁ f₂ a‖ ≤
      ∑ a ∈ C.reflectedRows B unit, Real.sqrt (B / norm a) * ‖rowDivisorBlock C e f₁ f₂ a‖ := by
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro a ha
  simp [norm_mul, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem rectangle_bucket_bound :
    ∃ J : ℝ, 0 < J ∧
      ∀ H : ℝ, 0 < H →
      ∀ (C : Context Q),
      ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
      ∀ e ∈ C.mobiusDivisors,
      ∀ P ∈ admissibleRectangles C B,
        (∀ f₁ f₂ : Ideal (𝓞 F),
          ErrorRectangles.InBin P.1 f₁ → ErrorRectangles.InBin P.2 f₂ →
          (∑ a ∈ C.reflectedRows B unit,
              Real.sqrt (B / norm a) * ‖rowDivisorBlock C e f₁ f₂ a‖) ≤
            H * Real.sqrt
              (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
               ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
              Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂)) →
        ‖bucket C B unit e P‖ ≤
          J * H * ‖C.kappa * C.mass‖ * Real.sqrt (C.M / B) *
            ErrorRectangles.largeScore C B P *
              Real.sqrt (binEnergy C P.1 * binEnergy C P.2) := by
  obtain ⟨A, hA, hcount⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound F
  refine ⟨2 * A, by linarith, ?_⟩
  intro H hH C B unit hunit hM hN hB hBK hKM hn hnN e he P hP hbound
  have hp := ErrorRectangles.rectangle_endpoints C P (Finset.mem_filter.mp hP).1
  have hp1 : 0 < P.1 := by linarith [hp.1]
  have hp2 : 0 < P.2 := by linarith [hp.2.1]
  have he0 : e ≠ ⊥ := ne_bot_of_mem_idealDivisors he
  have he1 : 1 ≤ norm e := by
    unfold norm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr he0)
  have hcoef : ‖(UniqueFactorizationMonoid.moebius e : ℂ) *
    (1 / Real.sqrt (norm e) : ℝ) * (Real.sqrt (C.M / B) : ℂ) * (C.kappa * C.mass)‖ ≤
    Real.sqrt (C.M / B) * ‖C.kappa * C.mass‖ := by
    have hm : ‖(UniqueFactorizationMonoid.moebius e : ℂ)‖ ≤ 1 := by
      rw [UniqueFactorizationMonoid.moebius]; split <;> simp
    have hs : 1 ≤ Real.sqrt (norm e) := by
      simpa using Real.sqrt_le_sqrt he1
    have hh : ‖(UniqueFactorizationMonoid.moebius e : ℂ)‖ * (1 / Real.sqrt (norm e)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hm (by positivity)).trans (by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hs)
    rw [norm_mul, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (norm e)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ 1 * Real.sqrt (C.M / B) * ‖C.kappa * C.mass‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  let U := Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
               ErrorRectangles.U Q B (C.N / (norm C.d * P.2)))
  have hterm (f₁) (hf₁ : f₁ ∈ divisorBin (F := F) P.1)
      (f₂) (hf₂ : f₂ ∈ divisorBin (F := F) P.2) :
      ‖weight C B e f₁ f₂ * ∑ a ∈ C.reflectedRows B unit,
        (Real.sqrt (B / norm a) : ℂ) * rowDivisorBlock C e f₁ f₂ a‖ ≤
        (1 / (P.1 * P.2)) * (H * U) * Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂) := by
    rw [norm_mul]
    have hw := weight_bound C B e f₁ f₂ P hp.1 hp.2.1 (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2
    have hr := (norm_row_sum C B unit e f₁ f₂).trans (hbound f₁ f₂
      (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2)
    exact (mul_le_mul hw hr (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum : ‖∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
      weight C B e f₁ f₂ * ∑ a ∈ C.reflectedRows B unit,
        (Real.sqrt (B / norm a) : ℂ) * rowDivisorBlock C e f₁ f₂ a‖ ≤
      (1 / (P.1 * P.2)) * (H * U) *
        ((2 * A) * Real.sqrt (P.1 * P.2) * Real.sqrt (binEnergy C P.1 * binEnergy C P.2)) := by
    calc
      _ ≤ ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
        ‖weight C B e f₁ f₂ * ∑ a ∈ C.reflectedRows B unit,
          (Real.sqrt (B / norm a) : ℂ) * rowDivisorBlock C e f₁ f₂ a‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ _ := by
        calc
          _ ≤ ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
              (1 / (P.1 * P.2)) * (H * U) * Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂) :=
            Finset.sum_le_sum (fun f₁ hf₁ => Finset.sum_le_sum (hterm f₁ hf₁))
          _ = (1 / (P.1 * P.2)) * (H * U) *
              (∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
                Real.sqrt (divisorEnergy C f₁ * divisorEnergy C f₂)) := by simp_rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (bin_double_cauchy C A hA hcount P hp.1 hp.2.1) (by positivity)
  rw [bucket_eq C B unit e P (by linarith) (by linarith) he0, norm_mul]
  apply (mul_le_mul hcoef hsum (norm_nonneg _) (by positivity)).trans_eq
  unfold ErrorRectangles.largeScore
  change _ = 2 * A * H * ‖C.kappa * C.mass‖ * Real.sqrt (C.M / B) *
    (U / Real.sqrt (P.1 * P.2)) * Real.sqrt (binEnergy C P.1 * binEnergy C P.2)
  have hs := Real.sq_sqrt (mul_pos hp1 hp2).le
  have hs0 := (Real.sqrt_pos.mpr (mul_pos hp1 hp2)).ne'
  field_simp
  rw [hs]
  ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def envelope (C : Context Q) (B : ℝ) : ℝ :=
  ErrorRectangles.finiteSup (admissibleRectangles C B) (ErrorRectangles.largeScore C B)

private lemma primeSupportCost_le_divisorCount {F : Type} [Field F] [NumberField F]
    (u : Ideal (𝓞 F)) (hu : u ≠ ⊥) :
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisorCount u : ℝ) := by
  classical
  set m := UniqueFactorizationMonoid.normalizedFactors u with hm
  set S := m.toFinset with hS
  have hmem : ∀ p : Ideal (𝓞 F), p ∈ S ↔ p ∈ m := fun p => Multiset.mem_toFinset
  have hprime : ∀ p ∈ S, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p ((hmem p).mp hp)
  have hnorm : ∀ p ∈ S, normalize p = p := fun p hp =>
    UniqueFactorizationMonoid.normalize_normalized_factor p ((hmem p).mp hp)
  have key : ∀ s : Finset (Ideal (𝓞 F)), s ⊆ S →
      UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p) = s.val := by
    intro s hs
    have hirr : ∀ p ∈ s.val, Irreducible p := by
      intro p hp
      exact hprime p (hs (by simpa using hp))
    have h1 := UniqueFactorizationMonoid.normalizedFactors_prod_eq s.val hirr
    have hprod : (∏ p ∈ s, p) = s.val.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [hprod, h1]
    rw [Multiset.map_congr rfl (fun p hp => hnorm p (hs (by simpa using hp))),
      Multiset.map_id']
  have hinj : Set.InjOn (fun s : Finset (Ideal (𝓞 F)) => ∏ p ∈ s, p)
      (↑S.powerset : Set (Finset (Ideal (𝓞 F)))) := by
    intro s hs t ht hst
    have hssub : s ⊆ S := Finset.mem_powerset.mp hs
    have htsub : t ⊆ S := Finset.mem_powerset.mp ht
    have hsval : UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p) = s.val :=
      key s hssub
    have htval : UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ t, p) = t.val :=
      key t htsub
    have hst' : (∏ p ∈ s, p) = (∏ p ∈ t, p) := hst
    rw [hst'] at hsval
    exact Finset.val_inj.mp (hsval.symm.trans htval)
  have hmaps : Set.MapsTo (fun s : Finset (Ideal (𝓞 F)) => ∏ p ∈ s, p)
      (↑S.powerset : Set (Finset (Ideal (𝓞 F))))
      (↑(DedekindZetaZeroFree.LargeSieve.idealDivisors u) : Set (Ideal (𝓞 F))) := by
    intro s hs
    change (∏ p ∈ s, p) ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors u
    rw [DedekindZetaZeroFree.LargeSieve.mem_idealDivisors hu]
    have hssub : s ⊆ S := Finset.mem_powerset.mp hs
    have hle : s.val ≤ m := by
      rw [Multiset.le_iff_subset s.nodup]
      intro p hp
      exact (hmem p).mp (hssub (by simpa using hp))
    have hprod : (∏ p ∈ s, p) = s.val.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [hprod, ← Ideal.prod_normalizedFactors_eq_self hu]
    exact Multiset.prod_dvd_prod_of_le hle
  have hcard : S.powerset.card ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisors u).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hcost : (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card = (2 : ℝ) ^ S.card := by
    rw [hS, ← hm]
  rw [hcost]
  have hpc : ((S.powerset.card : ℕ) : ℝ) = (2 : ℝ) ^ S.card := by
    rw [Finset.card_powerset]
    push_cast
    ring
  rw [← hpc]
  exact_mod_cast hcard

private theorem finiteSup_nonneg (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    0 ≤ ErrorRectangles.finiteSup S f :=
  Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩

private theorem finite_values_bddAbove (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    BddAbove ({0} ∪ {x : ℝ | ∃ P ∈ S, x = f P}) := by
  have hh : {x : ℝ | ∃ P ∈ S, x = f P} = f '' (↑S : Set (ℝ × ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P, hP, rfl⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P, hP, rfl⟩
  rw [hh]
  exact (Set.finite_singleton 0 |>.union (S.finite_toSet.image f)).bddAbove

private theorem scales_card_le (X : ℝ) :
    ((ErrorRectangles.scales X).card : ℝ) ≤ (Vendor.dyadicLength (2 * max 1 X) : ℝ) + 1 := by
  have h := (Finset.card_insert_le (1 : ℝ)
    ((Finset.range (Vendor.dyadicLength (2 * max 1 X))).image
      (fun i : ℕ => (2 : ℝ) ^ i))).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_range _)) 1)
  have h' : (ErrorRectangles.scales X).card ≤ Vendor.dyadicLength (2 * max 1 X) + 1 := h
  exact_mod_cast h'

private theorem scales_card_small_power (η : ℝ) (hη : 0 < η) (X : ℝ) :
    ((ErrorRectangles.scales X).card : ℝ) ≤
      (2 + 1 / (η * Real.log 2)) * Real.rpow (2 * max 1 X) η := by
  exact (scales_card_le X).trans
    (Vendor.dyadicLength_small_power hη (by have := le_max_left (1 : ℝ) X; linarith))

private lemma column_energy_le (C : Context Q) :
    (∑ u ∈ C.columns, ‖C.lam (C.d * u)‖ ^ 2) ≤ Sieve.energy F c C.N C.lam := by
  apply Finset.sum_le_sum_of_injOn (fun u => C.d * u)
  · intro u _ v _ huv
    exact mul_left_cancel₀ C.hd0 huv
  · intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hu).2.1
  · intro u hu
    exact le_rfl
  · intro b _ _
    exact sq_nonneg _

private lemma bin_energy_le (η A : ℝ) (hη : 0 < η) (hA : 1 ≤ A)
    (hcount : ∀ u : Ideal (𝓞 F), (idealDivisorCount u : ℝ) ≤ A * norm u ^ η)
    (C : Context Q) (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d) (P : ℝ) :
    binEnergy C P ≤ (A * (2 * C.N) ^ η) ^ 2 * Sieve.energy F c C.N C.lam := by
  let L := A * (2 * C.N) ^ η
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hu0 : ∀ u ∈ C.columns, u ≠ ⊥ := by
    intro u hu
    exact ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (Finset.mem_filter.mp hu).1).1.ne_zero
  have hcnt : ∀ u ∈ C.columns, (idealDivisorCount u : ℝ) ≤ L := by
    intro u hu
    have huN := ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (Finset.mem_filter.mp hu).1).2.2
    have hn0 : 0 < norm C.d := by linarith
    have hnorm : norm u ≤ 2 * C.N := by
      have hh := (le_div_iff₀ hn0).mp huN
      change norm u * norm C.d ≤ 2 * C.N at hh
      have hu_non : 0 ≤ norm u := Nat.cast_nonneg _
      nlinarith
    exact (hcount u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm hη.le) (by linarith))
  have hcard : ∀ u ∈ C.columns,
      (((divisorBin (F := F) P).filter (fun f => f ∣ u)).card : ℝ) ≤ L := by
    intro u hu
    have hc : ((divisorBin (F := F) P).filter (fun f => f ∣ u)).card ≤ (idealDivisors u).card := by
      apply Finset.card_le_card
      intro f hf
      exact (mem_idealDivisors (hu0 u hu)).mpr (Finset.mem_filter.mp hf).2
    exact (by exact_mod_cast hc : _ ≤ (idealDivisorCount u : ℝ)).trans (hcnt u hu)
  unfold binEnergy divisorEnergy
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ u ∈ C.columns, L ^ 2 * ‖C.lam (C.d * u)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro u hu
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hs := (primeSupportCost_le_divisorCount u (hu0 u hu)).trans (hcnt u hu)
      have hc := hcard u hu
      nlinarith [mul_le_mul hc hs (by positivity : 0 ≤ (2 : ℝ) ^
        (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card) hL,
        sq_nonneg ‖C.lam (C.d * u)‖]
    _ = L ^ 2 * ∑ u ∈ C.columns, ‖C.lam (C.d * u)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (column_energy_le C) (sq_nonneg _)

private lemma mobius_card_le (η A : ℝ) (hη : 0 < η)
    (hcount : ∀ u : Ideal (𝓞 F), (idealDivisorCount u : ℝ) ≤ A * norm u ^ η)
    (C : Context Q) :
    (C.mobiusDivisors.card : ℝ) ≤ A * (norm c * norm C.d) ^ η := by
  have hc0 : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have hr0 : (c * C.d).radical ≠ ⊥ := by
    intro h
    apply hc0
    exact bot_unique (by simpa [h] using (Ideal.le_radical : c * C.d ≤ (c * C.d).radical))
  have hc : C.mobiusDivisors.card ≤ (idealDivisors (c * C.d)).card := by
    apply Finset.card_le_card
    intro e he
    apply (mem_idealDivisors hc0).mpr
    exact dvd_trans ((mem_idealDivisors hr0).mp he) (Ideal.dvd_iff_le.mpr Ideal.le_radical)
  have h := (show (C.mobiusDivisors.card : ℝ) ≤ (idealDivisorCount (c * C.d) : ℝ) by exact_mod_cast hc).trans (hcount _)
  simpa [norm, map_mul] using h

private lemma score_le_envelope (C : Context Q) (B : ℝ) (P : ℝ × ℝ)
    (hP : P ∈ admissibleRectangles C B) :
    ErrorRectangles.largeScore C B P ≤ envelope C B := by
  exact le_csSup (finite_values_bddAbove _ _) (Or.inr ⟨P, hP, rfl⟩)

private lemma rectangle_card_le (C : Context Q) (B : ℝ) :
    ((admissibleRectangles C B).card : ℝ) ≤
      ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) ^ 2 := by
  have hh : (admissibleRectangles C B).card ≤
      ((ErrorRectangles.scales (C.N / norm C.d)) ×ˢ
        (ErrorRectangles.scales (C.N / norm C.d))).card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_le_card (Finset.filter_subset _ _))
  rw [Finset.card_product] at hh
  have h : (admissibleRectangles C B).card ≤
      (ErrorRectangles.scales (C.N / norm C.d)).card *
        (ErrorRectangles.scales (C.N / norm C.d)).card := hh
  simpa [pow_two] using (Nat.cast_le.mpr h : (_ : ℝ) ≤ _)

private lemma scale_card_bound (η : ℝ) (hη : 0 < η) (C : Context Q)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d) :
    ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) ≤
      ((2 + 1 / (η * Real.log 2)) * (2 : ℝ) ^ η) *
        (C.M * C.N * norm C.d) ^ η := by
  have hn0 : 0 < norm C.d := by linarith
  have hT : C.N ≤ C.M * C.N * norm C.d := by
    have hh : C.N ≤ C.M * C.N := le_mul_of_one_le_left (by linarith) hM
    exact hh.trans (le_mul_of_one_le_right (by positivity) hn)
  have hX : max 1 (C.N / norm C.d) ≤ C.M * C.N * norm C.d := by
    apply max_le
    · exact hN.trans hT
    · exact (div_le_self (by linarith) hn).trans hT
  have hh := scales_card_small_power η hη (C.N / norm C.d)
  have hL : 0 ≤ 2 + 1 / (η * Real.log 2) := by
    exact (Vendor.dyadicLength_small_power_constant_pos hη).le
  calc
    _ ≤ _ := hh
    _ ≤ (2 + 1 / (η * Real.log 2)) * (2 * (C.M * C.N * norm C.d)) ^ η := by
      apply mul_le_mul_of_nonneg_left _ hL
      exact Real.rpow_le_rpow (by positivity) (by linarith) hη.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

theorem incidence_envelope_bound
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (C : Context Q), C.D = D → C.W = W →
      ∀ B : ℝ,
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        (∑ e ∈ C.mobiusDivisors,
          ∑ P ∈ admissibleRectangles C B,
            ‖C.kappa * C.mass‖ * ErrorRectangles.largeScore C B P *
              Real.sqrt (binEnergy C P.1 * binEnergy C P.2)) ≤
          A * Real.rpow (C.M * C.N * norm C.d) ε * envelope C B *
            Sieve.energy F c C.N C.lam := by
  intro ε hε
  by_cases hex : ∃ C : Context Q, C.D = D ∧ C.W = W
  · obtain ⟨C₀, hD₀, hW₀⟩ := hex
    let η := ε / 8
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨A₀, hA₀, hcount₀⟩ := ideal_divisor_count_le_rpow F η hη
    have hcount : ∀ u : Ideal (𝓞 F), (idealDivisorCount u : ℝ) ≤ A₀ * norm u ^ η := hcount₀
    let I := (A₀ * (2 : ℝ) ^ η) ^ 2
    let H := (2 + 1 / (η * Real.log 2)) * (2 : ℝ) ^ η
    let J := A₀ * norm c ^ η
    let R := ‖C₀.kappa * C₀.mass‖
    let A := J * H ^ 2 * R * I + 1
    have hI : 0 ≤ I := sq_nonneg _
    have hH : 0 ≤ H := mul_nonneg
      (Vendor.dyadicLength_small_power_constant_pos hη).le (by positivity)
    have hJ : 0 ≤ J := mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hR : 0 ≤ R := norm_nonneg _
    refine ⟨A, by dsimp [A]; positivity, ?_⟩
    intro C hCD hCW B hM hN hB hBK hKM hn hnN
    let T := C.M * C.N * norm C.d
    let t := T ^ η
    let E := Sieve.energy F c C.N C.lam
    let V := envelope C B
    have hT : 1 ≤ T := by
      dsimp [T]
      have hh : 1 ≤ C.M * C.N := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ norm C.d)]
    have hT0 : 0 < T := by linarith
    have ht : 1 ≤ t := Real.one_le_rpow hT hη.le
    have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hV : 0 ≤ V := finiteSup_nonneg _ _
    have hNle : C.N ≤ T := by
      dsimp [T]
      exact (le_mul_of_one_le_left (by linarith) hM).trans
        (le_mul_of_one_le_right (by positivity) hn)
    have hnle : norm C.d ≤ T := by
      dsimp [T]
      exact le_mul_of_one_le_left (by linarith) (by nlinarith : 1 ≤ C.M * C.N)
    have hres : ‖C.kappa * C.mass‖ = R := by
      have hk : C.kappa = C₀.kappa := rfl
      have hm : C.mass = C₀.mass := by
        unfold Context.mass Context.source
        rw [hCW, hW₀]
      rw [hk, hm]
    have hbin : ∀ P : ℝ, binEnergy C P ≤ I * t ^ 2 * E := by
      intro P
      have hh := bin_energy_le η A₀ hη hA₀ hcount C hN hn P
      have hp : (2 * C.N) ^ η ≤ (2 : ℝ) ^ η * t := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) hNle hη.le) (by positivity)
      calc
        _ ≤ _ := hh
        _ ≤ (A₀ * ((2 : ℝ) ^ η * t)) ^ 2 * E := by
          apply mul_le_mul_of_nonneg_right _ hE
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by linarith)) 2
        _ = _ := by dsimp [I, E]; ring
    have hbin0 : ∀ P : ℝ, 0 ≤ binEnergy C P := by
      intro P
      unfold binEnergy divisorEnergy
      apply Finset.sum_nonneg
      intro f hf
      apply Finset.sum_nonneg
      intro u hu
      split_ifs <;> positivity
    have hsqrt : ∀ P : ℝ × ℝ,
        Real.sqrt (binEnergy C P.1 * binEnergy C P.2) ≤ I * t ^ 2 * E := by
      intro P
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [pow_two]
      exact mul_le_mul (hbin P.1) (hbin P.2) (hbin0 _)
        (mul_nonneg (mul_nonneg hI (sq_nonneg _)) hE)
    have hcardP : ((admissibleRectangles C B).card : ℝ) ≤ H ^ 2 * t ^ 2 := by
      have hh := scale_card_bound η hη C hM hN hn
      exact (rectangle_card_le C B).trans (by
        calc
          _ ≤ (H * t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
          _ = _ := by ring)
    have hcarde : (C.mobiusDivisors.card : ℝ) ≤ J * t := by
      calc
        _ ≤ _ := mobius_card_le η A₀ hη hcount C
        _ = J * (norm C.d) ^ η := by
          rw [Real.mul_rpow (show 0 ≤ norm c by exact Nat.cast_nonneg _)
            (show 0 ≤ norm C.d by linarith)]
          dsimp [J]; ring
        _ ≤ J * t := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) hnle hη.le) hJ
    have ht5 : t ^ 5 ≤ T ^ ε := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      apply Real.rpow_le_rpow_of_exponent_le hT
      dsimp [η]
      norm_num
      linarith
    calc
      _ ≤ ∑ e ∈ C.mobiusDivisors, ∑ P ∈ admissibleRectangles C B,
          R * V * (I * t ^ 2 * E) := by
        apply Finset.sum_le_sum
        intro e he
        apply Finset.sum_le_sum
        intro P hP
        rw [hres]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (score_le_envelope C B P hP) hR)
          (hsqrt P) (Real.sqrt_nonneg _) (mul_nonneg hR hV)
      _ = (C.mobiusDivisors.card : ℝ) * ((admissibleRectangles C B).card : ℝ) *
          (R * V * (I * t ^ 2 * E)) := by simp; ring
      _ ≤ (J * t) * (H ^ 2 * t ^ 2) * (R * V * (I * t ^ 2 * E)) := by
        gcongr
      _ = (J * H ^ 2 * R * I) * t ^ 5 * V * E := by ring
      _ ≤ A * T ^ ε * V * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_right _ hV
        exact mul_le_mul (by dsimp [A]; linarith) ht5 (by positivity) (by dsimp [A]; positivity)
      _ = _ := rfl
  · refine ⟨1, by norm_num, ?_⟩
    intro C hCD hCW
    exact False.elim (hex ⟨C, hCD, hCW⟩)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

namespace ErrorRectangles

def dualRectangles (C : Context Q) (B : ℝ) : Finset (ℝ × ℝ) :=
  (rectangles C).filter (fun P =>
    lowerConstant c * C.N / (norm C.d * Real.sqrt (B * C.M)) *
      Real.rpow (C.M * C.N) C.δ ≤ P.1 * P.2)

def dualEnvelope (C : Context Q) (B : ℝ) : ℝ :=
  finiteSup (dualRectangles C B) (largeScore C B)

end ErrorRectangles

theorem bilinear_error_large_dual
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D → C.W = W → C.δ = δ →
      ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ‖E1 C B unit‖ ≤ A * Real.rpow (C.M * C.N * norm C.d) ε *
          Real.sqrt (C.M / B) * ErrorRectangles.dualEnvelope C B *
          Sieve.energy F c C.N C.lam := by
  obtain ⟨H, hH, hrow⟩ := LargeDual.supported_divisible_pair_bound D
  obtain ⟨J, hJ, hrect⟩ := LargeDual.rectangle_bucket_bound (F := F) (c := c) (Q := Q)
  intro ε hε
  obtain ⟨A, hA, hagg⟩ := LargeDual.incidence_envelope_bound D W ε hε
  refine ⟨J * H * A, by positivity, ?_⟩
  intro C hD hW hδC B unit hunit hM hN hB hBK hKM hn hnN
  have hδ' : 0 < C.δ := by rw [hδC]; exact hδ
  have hrow' := hrow C hD B unit hunit hM hN hB hBK hKM hn hnN
  have hrect' := hrect H hH C B unit hunit hM hN hB hBK hKM hn hnN
  have hagg' := hagg C hD hW B hM hN hB hBK hKM hn hnN
  have hpoint : ∀ e ∈ C.mobiusDivisors,
      ∀ P ∈ LargeDual.admissibleRectangles C B,
        ‖LargeDual.bucket C B unit e P‖ ≤
          (J * H * Real.sqrt (C.M / B)) *
            (‖C.kappa * C.mass‖ * ErrorRectangles.largeScore C B P *
              Real.sqrt (LargeDual.binEnergy C P.1 * LargeDual.binEnergy C P.2)) := by
    intro e he P hP
    convert hrect' e he P hP (hrow' e he P hP) using 1 <;> ring
  have hsum : ‖E1 C B unit‖ ≤
      (J * H * Real.sqrt (C.M / B)) *
        (∑ e ∈ C.mobiusDivisors,
          ∑ P ∈ LargeDual.admissibleRectangles C B,
            ‖C.kappa * C.mass‖ * ErrorRectangles.largeScore C B P *
              Real.sqrt (LargeDual.binEnergy C P.1 * LargeDual.binEnergy C P.2)) := by
    rw [LargeDual.finite_rectangle_expansion C B unit hM hN hδ' hB hBK hKM hn hnN]
    calc
      ‖∑ e ∈ C.mobiusDivisors,
          ∑ P ∈ LargeDual.admissibleRectangles C B,
            LargeDual.bucket C B unit e P‖
        ≤ ∑ e ∈ C.mobiusDivisors,
            ∑ P ∈ LargeDual.admissibleRectangles C B,
              ‖LargeDual.bucket C B unit e P‖ := by
          calc
            _ ≤ ∑ e ∈ C.mobiusDivisors,
                ‖∑ P ∈ LargeDual.admissibleRectangles C B,
                  LargeDual.bucket C B unit e P‖ := norm_sum_le _ _
            _ ≤ _ := Finset.sum_le_sum (fun e _ => norm_sum_le _ _)
      _ ≤ _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_le_sum (fun e he =>
            Finset.sum_le_sum (fun P hP => hpoint e he P hP))
  have hnonneg : 0 ≤ J * H * Real.sqrt (C.M / B) := by positivity
  have h := le_trans hsum (mul_le_mul_of_nonneg_left hagg' hnonneg)
  change ‖E1 C B unit‖ ≤
    J * H * A * Real.rpow (C.M * C.N * norm C.d) ε *
      Real.sqrt (C.M / B) * LargeDual.envelope C B *
        Sieve.energy F c C.N C.lam
  convert h using 1 <;> ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Divisors.ShortDivisorDyadicGeometry
section






noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma norm_one_le {a : Ideal (𝓞 F)} (ha : a ≠ ⊥) : 1 ≤ norm a := by
  unfold norm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr ha)

private lemma divisor_bin (X : ℝ) (hX : 1 ≤ 2 * X)
    {f : Ideal (𝓞 F)} (hf : f ≠ ⊥) (hfn : norm f ≤ 2 * X) :
    ∃ P ∈ ErrorRectangles.scales X,
      1 ≤ P ∧ P ≤ norm f ∧ ErrorRectangles.InBin P f := by
  have hf1 := norm_one_le hf
  have hex : ∃ j : ℕ, norm f ≤ (2 : ℝ) ^ j :=
    ⟨Vendor.dyadicLength (2 * max 1 X),
      hfn.trans ((mul_le_mul_of_nonneg_left (le_max_right 1 X) (by norm_num)).trans
        (Vendor.dyadicLength_cover _))⟩
  let j := Nat.find hex
  have hj : norm f ≤ (2 : ℝ) ^ j := Nat.find_spec hex
  have hjL : j ≤ Vendor.dyadicLength (2 * max 1 X) := by
    apply Nat.find_min' hex
    exact hfn.trans ((mul_le_mul_of_nonneg_left (le_max_right 1 X) (by norm_num)).trans
      (Vendor.dyadicLength_cover _))
  cases hj0 : j with
  | zero =>
    refine ⟨1, Finset.mem_insert_self _ _, le_refl _, hf1, hf, ?_, ?_⟩
    · simp only [if_pos rfl]; exact hf1
    · have hle : norm f ≤ 1 := by simpa only [hj0, pow_zero] using hj
      linarith
  | succ k =>
    have hlow : (2 : ℝ) ^ k < norm f := by
      apply lt_of_not_ge
      exact Nat.find_min hex (by change k < j; omega)
    have hup : norm f ≤ 2 * (2 : ℝ) ^ k := by
      simpa only [hj0, pow_succ, mul_comm] using hj
    refine ⟨(2 : ℝ) ^ k, Finset.mem_insert_of_mem ?_,
      one_le_pow₀ (by norm_num), hlow.le, hf, ?_, hup⟩
    · apply Finset.mem_image.mpr
      exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · split_ifs <;> assumption

private lemma mobius_norm_bound (C : Context Q) (hn : 1 ≤ norm C.d)
    (e : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors) :
    Real.sqrt (norm e) / norm C.d ≤ max 1 (norm c) := by
  have hc : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
  have hcd : c * C.d ≠ ⊥ := mul_ne_zero hc C.hd0
  have hediv : e ∣ c * C.d := by
    have hrad0 : (c * C.d).radical ≠ ⊥ := by
      intro hh
      exact hcd (bot_unique (hh ▸ Ideal.le_radical))
    exact Ideal.dvd_iff_le.mpr (le_trans Ideal.le_radical
      (Ideal.dvd_iff_le.mp ((DedekindZetaZeroFree.LargeSieve.mem_idealDivisors hrad0).mp he)))
  have hen : norm e ≤ norm c * norm C.d := by
    unfold norm
    rw [← Nat.cast_mul, ← map_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr hcd)) (map_dvd Ideal.absNorm hediv)
  have hnpos : 0 < norm C.d := by linarith
  have hq : 1 ≤ max 1 (norm c) := le_max_left _ _
  have hqn : 1 ≤ max 1 (norm c) * norm C.d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hn)]
  have hle : norm e ≤ (max 1 (norm c) * norm C.d) ^ 2 := by
    have hle1 : norm c * norm C.d ≤ max 1 (norm c) * norm C.d :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnpos.le
    nlinarith
  rw [div_le_iff₀ hnpos, Real.sqrt_le_left (by positivity)]
  exact hle

def ShortGeometry (C : Context Q) (B : ℝ) : Prop :=
  ∀ e ∈ C.mobiusDivisors, ∀ p ∈ C.pairs,
    ∀ f ∈ idealDivisors (p.1 * p.2), norm f ≤ C.Z1 B e →
      ∃ f₁ f₂ : Ideal (𝓞 F), f = f₁ * f₂ ∧ f₁ ∣ p.1 ∧ f₂ ∣ p.2 ∧
        ∃ P ∈ rectangles C B,
          ErrorRectangles.InBin P.1 f₁ ∧ ErrorRectangles.InBin P.2 f₂

theorem short_divisor_geometry (C : Context Q) (B : ℝ)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hδ : 0 < C.δ)
    (hB : 1 ≤ B) (hBK : B ≤ C.K) (hKM : C.K ≤ C.M)
    (hn : 1 ≤ norm C.d) (hnN : norm C.d ≤ 2 * C.N) :
    ShortGeometry C B := by
  intro e he p hp f hf hfZ
  obtain ⟨hcols, hpvalid⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hcols
  have hp0 : p.1 * p.2 ≠ ⊥ := mul_ne_zero hpvalid.hu0 hpvalid.hv0
  have hfdiv := (mem_idealDivisors hp0).mp hf
  obtain ⟨f₁, f₂, hf₁, hf₂, hff⟩ := exists_dvd_and_dvd_of_dvd_mul hfdiv
  have hf0 := ne_bot_of_mem_idealDivisors hf
  have hf₁0 : f₁ ≠ ⊥ := by intro hh; simp [hh] at hff; exact hf0 hff
  have hf₂0 : f₂ ≠ ⊥ := by intro hh; simp [hh] at hff; exact hf0 hff
  have hpn (u : Ideal (𝓞 F)) (hu : u ∈ C.columns) :
      norm u ≤ 2 * C.N / norm C.d := by
    exact ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
      (Finset.mem_filter.mp hu).1).2.2
  have hfn₁ : norm f₁ ≤ norm p.1 := by
    unfold norm
    exact_mod_cast absNorm_le_of_mem_idealDivisors ((mem_idealDivisors hpvalid.hu0).mpr hf₁)
  have hfn₂ : norm f₂ ≤ norm p.2 := by
    unfold norm
    exact_mod_cast absNorm_le_of_mem_idealDivisors ((mem_idealDivisors hpvalid.hv0).mpr hf₂)
  have hnpos : 0 < norm C.d := by linarith
  have hX : 1 ≤ 2 * (C.N / norm C.d) := by
    rw [← mul_div_assoc, le_div_iff₀ hnpos]
    simpa only [one_mul] using hnN
  obtain ⟨P₁, hP₁, hP₁1, hP₁f, hbin₁⟩ := divisor_bin (C.N / norm C.d) hX hf₁0
    (by simpa only [mul_div_assoc] using hfn₁.trans (hpn p.1 hu))
  obtain ⟨P₂, hP₂, hP₂1, hP₂f, hbin₂⟩ := divisor_bin (C.N / norm C.d) hX hf₂0
    (by simpa only [mul_div_assoc] using hfn₂.trans (hpn p.2 hv))
  refine ⟨f₁, f₂, hff, hf₁, hf₂, (P₁, P₂), ?_, hbin₁, hbin₂⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP₁, hP₂⟩,
    hP₁1, hP₂1, hP₁f.trans (hfn₁.trans (hpn p.1 hu)),
    hP₂f.trans (hfn₂.trans (hpn p.2 hv)), p, hp, f₁, f₂, hf₁, hf₂, hbin₁, hbin₂⟩, ?_⟩
  have hprod : P₁ * P₂ ≤ norm f := by
    have hnorm : norm f = norm f₁ * norm f₂ := by
      rw [hff]; simp only [norm, map_mul, Nat.cast_mul]
    rw [hnorm]
    exact mul_le_mul hP₁f hP₂f (by linarith) (by linarith [norm_one_le hf₁0])
  have hMpos : 0 < C.M := by linarith
  have hNpos : 0 < C.N := by linarith
  have hspos : 0 < Real.sqrt (B * C.M) := Real.sqrt_pos.mpr (mul_pos (by linarith) hMpos)
  let x := C.N / Real.sqrt (B * C.M) * Real.rpow (C.M * C.N) C.δ
  let q := max 1 (norm c)
  have hx : 0 ≤ x := mul_nonneg (div_nonneg hNpos.le hspos.le)
    (Real.rpow_nonneg (mul_nonneg hMpos.le hNpos.le) _)
  have hq : 0 ≤ q := le_trans zero_le_one (le_max_left _ _)
  have heq : C.Z1 B e = x * (Real.sqrt (norm e) / norm C.d) := by
    dsimp [Context.Z1, x]; ring
  have hZ : C.Z1 B e ≤ x * q := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left (mobius_norm_bound C hn e he) hx
  have hslack : x * q ≤ (8 * max 1 (norm c)) *
      (C.N / Real.sqrt (B * C.M)) * Real.rpow (C.M * C.N) C.δ := by
    change x * q ≤ 8 * q * (C.N / Real.sqrt (B * C.M)) * Real.rpow (C.M * C.N) C.δ
    calc x * q ≤ 8 * (x * q) := by nlinarith [mul_nonneg hx hq]
         _ = _ := by dsimp [x]; ring
  exact (hprod.trans hfZ).trans (hZ.trans hslack)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.FourierRectangles.InclusiveDivisorBucketEnergy
section






noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma weighted_energy_bound (C : Context Q) (hN : 1 ≤ C.N) :
    weightedEnergy C ≤ (norm C.d / C.N) * Sieve.energy F c C.N C.lam := by
  unfold weightedEnergy weightedColumn
  classical
  have hNpos : 0 < C.N := lt_of_lt_of_le zero_lt_one hN
  have hdpos : 0 < norm C.d := by
    have hd : Ideal.absNorm C.d ≠ 0 := fun h => C.hd0 (Ideal.absNorm_eq_zero_iff.mp h)
    unfold ExplicitTerms.norm
    exact_mod_cast Nat.pos_of_ne_zero hd
  rw [Sieve.energy, Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn (fun u => C.d * u)
  · intro u hu v hv h
    exact mul_left_cancel₀ C.hd0 h
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp hu).2.1
  · intro u hu
    have hmem := (Finset.mem_filter.mp hu).2.1
    have hlow := ((Sieve.mem_paperShell F c C.N (C.d * u)).mp hmem).2.2.1
    have hmul : norm (C.d * u) = norm C.d * norm u := by
      simp only [ExplicitTerms.norm, map_mul, Nat.cast_mul]
    change C.N < norm (C.d * u) at hlow
    rw [hmul] at hlow
    have hup : 0 < norm u := by
      have hnonneg : 0 ≤ norm u := by unfold ExplicitTerms.norm; positivity
      nlinarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hup.le]
    have hinv : 1 / norm u ≤ norm C.d / C.N := by
      rw [div_le_div_iff₀ hup hNpos]
      simpa only [one_mul] using hlow.le
    calc
      ‖C.lam (C.d * u)‖ ^ 2 / norm u =
          (1 / norm u) * ‖C.lam (C.d * u)‖ ^ 2 := by ring
      _ ≤ (norm C.d / C.N) * ‖C.lam (C.d * u)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  · intro b hb hbnot
    exact mul_nonneg (div_nonneg hdpos.le hNpos.le) (sq_nonneg _)

private lemma bucket_exists (T : ℝ) (f : Ideal (𝓞 F))
    (hf0 : f ≠ ⊥) (hf : norm f ≤ T) :
    ∃ j ∈ Finset.range (Vendor.dyadicLength T + 1),
      f ∈ divisorBucket F T j := by
  have hfn : 1 ≤ norm f := by
    unfold ExplicitTerms.norm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hf0)
  have hcover : ∃ j : ℕ, norm f < (2 : ℝ) ^ (j + 1) := by
    refine ⟨Vendor.dyadicLength T, ?_⟩
    have hx := Vendor.dyadicLength_cover T
    rw [pow_succ]
    nlinarith
  let j := Nat.find hcover
  have hj : norm f < (2 : ℝ) ^ (j + 1) := Nat.find_spec hcover
  have hjle : j ≤ Vendor.dyadicLength T := Nat.find_min' hcover (by
    have hx := Vendor.dyadicLength_cover T
    rw [pow_succ]
    nlinarith)
  have hl : (2 : ℝ) ^ j ≤ norm f := by
    rcases hj0 : j with _ | k
    · simpa using hfn
    · have hh := Nat.find_min hcover (show k < j from by omega)
      change ¬ norm f < (2 : ℝ) ^ (k + 1) at hh
      exact le_of_not_gt hh
  refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨mem_boundedNormIdeals.mpr hf, hf0, hl, ?_⟩
  simpa [divisorScale, pow_succ, mul_comm] using hj

private lemma bucket_unique (T : ℝ) (f : Ideal (𝓞 F)) (i j : ℕ)
    (hi : f ∈ divisorBucket F T i) (hj : f ∈ divisorBucket F T j) : i = j := by
  have hi := (Finset.mem_filter.mp hi).2
  have hj := (Finset.mem_filter.mp hj).2
  have step {a b : ℕ} (hab : a < b) : 2 * divisorScale a ≤ divisorScale b := by
    dsimp [divisorScale]
    calc
      _ = (2 : ℝ) ^ (a + 1) := by rw [pow_succ'];
      _ ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
  rcases lt_trichotomy i j with h | h | h
  · have hs := step h
    linarith [hi.2.2, hj.2.1]
  · exact h
  · have hs := step h
    linarith [hj.2.2, hi.2.1]

private lemma quotient_prefix (C : Context Q) (u : Ideal (𝓞 F)) (hu : u ∈ C.columns)
    (j : ℕ) (f : Ideal (𝓞 F)) (hf : f ∈ idealDivisors u)
    (hb : f ∈ divisorBucket F (2 * C.N / norm C.d) j) :
    ∃ v : Ideal (𝓞 F), v ≠ ⊥ ∧ u = f * v ∧
      v ∈ Sieve.idealAdmissibleFinset F c
        (2 * (C.N / (norm C.d * divisorScale j))) := by
  obtain ⟨hsf, hcop, hunorm⟩ := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
    (Finset.mem_filter.mp hu).1
  obtain ⟨v, hv⟩ := (mem_idealDivisors hsf.ne_zero).mp hf
  have hvdiv : v ∣ u := by rw [hv]; exact dvd_mul_left _ _
  have hv0 : v ≠ ⊥ := (hsf.squarefree_of_dvd hvdiv).ne_zero
  have hdpos : 0 < norm C.d := by
    dsimp [ExplicitTerms.norm]
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr C.hd0)
  have hscale : 0 < divisorScale j := by dsimp [divisorScale]; positivity
  have hfnorm : divisorScale j ≤ norm f := (Finset.mem_filter.mp hb).2.2.1
  have hvpos : 0 ≤ norm v := Nat.cast_nonneg _
  have hprod : norm u = norm f * norm v := by simp [hv, ExplicitTerms.norm, map_mul]
  have hvnorm : norm v ≤ 2 * C.N / (norm C.d * divisorScale j) := by
    apply (le_div_iff₀ (mul_pos hdpos hscale)).mpr
    have hu' := (le_div_iff₀ hdpos).mp hunorm
    change norm u * norm C.d ≤ 2 * C.N at hu'
    calc
      norm v * (norm C.d * divisorScale j) =
          (divisorScale j * norm v) * norm C.d := by ring
      _ ≤ (norm f * norm v) * norm C.d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfnorm hvpos) hdpos.le
      _ ≤ 2 * C.N := by rwa [← hprod]
  refine ⟨v, hv0, hv, ?_⟩
  apply (Sieve.mem_idealAdmissibleFinset _ _ _ _).mpr
  refine ⟨hsf.squarefree_of_dvd hvdiv, ?_, ?_⟩
  · exact eq_top_iff.mpr (hcop ▸ sup_le_sup_right (Ideal.dvd_iff_le.mp hvdiv) c)
  · change norm v ≤ _
    convert hvnorm using 1 <;> ring

private lemma reflected_unit (C : Context Q) (hK : 1 ≤ C.K) :
    C.reflectedRows 1 true = squarefreeBadPool c := by
  have hunit : ReflectedSigma4.unitRows c c C.K = {⊤} := by
    have hk : Sieve.squarefreeKernel (⊤ : Ideal (𝓞 F)) = ⊤ :=
      Sieve.squarefreeKernel_eq_self (by simpa only [← Ideal.one_eq_top] using squarefree_one)
    have hsc : sc c (⊤ : Ideal (𝓞 F)) = 1 := by
      unfold sc primeToSquarefreeKernel
      rw [hk, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
      simp
    simp [ReflectedSigma4.unitRows, hsc, hK,
      show Squarefree (⊤ : Ideal (𝓞 F)) from by simpa only [← Ideal.one_eq_top] using squarefree_one]
  have hsf : ∀ a ∈ squarefreeBadPool c, a ≠ ⊥ ∧ Squarefree a := by
    intro a ha
    exact ((mem_squarefreeBadPool C.D.original_ne_bot).mp ha).imp_right (fun h => h.1)
  ext a
  simp only [Context.reflectedRows, Context.reflectedRowIndices, Context.reflectedCoreRows,
    Bool.true_eq, ↓reduceIte, hunit, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨t,r⟩, ⟨⟨ht, hr⟩, hrest⟩, he⟩
    dsimp at hr he
    subst r
    simpa only [Ideal.mul_top] using he ▸ (show t * ⊤ ∈ squarefreeBadPool c by simpa using ht)
  · intro ha
    obtain ⟨ha0, hasf⟩ := hsf a ha
    refine ⟨(a, ⊤), ⟨⟨ha, rfl⟩, ?_⟩, ?_⟩ <;> simp [hasf, ha0]

theorem inclusive_divisor_endpoint_energy (C : Context Q)
    (hN : 1 ≤ C.N) (hK : 1 ≤ C.K) (hnN : norm C.d ≤ 2 * C.N) :
    weightedEnergy C ≤ (norm C.d / C.N) * Sieve.energy F c C.N C.lam ∧
    (∀ u ∈ C.columns, ∀ f ∈ idealDivisors u,
      ∃! j : ℕ, j ∈ Finset.range (Vendor.dyadicLength (2 * C.N / norm C.d) + 1) ∧
        f ∈ divisorBucket F (2 * C.N / norm C.d) j) ∧
    (∀ u ∈ C.columns, ∀ j : ℕ, ∀ f ∈ idealDivisors u,
      f ∈ divisorBucket F (2 * C.N / norm C.d) j →
      ∃ v : Ideal (𝓞 F), v ≠ ⊥ ∧ u = f * v ∧
        v ∈ Sieve.idealAdmissibleFinset F c
          (2 * (C.N / (norm C.d * divisorScale j)))) ∧
    (⊤ ∈ divisorBucket F (2 * C.N / norm C.d) 0) ∧
    C.reflectedRows 1 true = squarefreeBadPool c ∧
    (∀ B : ℝ, C.reflectedCoreRows B false =
      (Sieve.paperShell F c B).filter (fun a => ExplicitTerms.norm a ≤ C.K)) := by
  refine ⟨weighted_energy_bound C hN, ?_, quotient_prefix C, ?_, reflected_unit C hK,
    fun B => rfl⟩
  · intro u hu f hf
    have hunorm := ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
      (Finset.mem_filter.mp hu).1).2.2
    have hfu : norm f ≤ norm u := by
      unfold ExplicitTerms.norm
      exact_mod_cast absNorm_le_of_mem_idealDivisors hf
    have hfnorm : norm f ≤ 2 * C.N / norm C.d := hfu.trans hunorm
    obtain ⟨j, hj, hfj⟩ := bucket_exists _ f (ne_bot_of_mem_idealDivisors hf) hfnorm
    refine ⟨j, ⟨hj, hfj⟩, ?_⟩
    intro i hi
    exact bucket_unique _ f i j hi.2 hfj
  · have hdpos : 0 < norm C.d := by
      dsimp [ExplicitTerms.norm]
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr C.hd0)
    have hcut : 1 ≤ 2 * C.N / norm C.d :=
      (le_div_iff₀ hdpos).mpr (by simpa using hnN)
    have hcut' : 1 ≤ 2 * C.N / (Ideal.absNorm C.d : ℝ) := hcut
    simp [divisorBucket, divisorScale, mem_boundedNormIdeals, ExplicitTerms.norm, hcut']

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.LargeDivisors.DirectExpansionAndRectangleBounds
section







section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirectAssembly
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorBin (P : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F (2 * P)).filter (ErrorRectangles.InBin P)

def rectangleMass (C : Context Q) (B : ℝ) (unit : Bool) (P : ℝ × ℝ) : ℝ :=
  ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
    ∑ a ∈ C.originalRows B unit,
      ‖C.pairSum (fun p hp => if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
        C.coefficient p * C.primitive p hp a else 0)‖

lemma row_sqrt_le (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hM : 1 ≤ C.M) (hB : 1 ≤ B)
    {a : Ideal (𝓞 F)} (ha : a ∈ C.originalRows B unit) :
    Real.sqrt (C.M / norm a) ≤ Real.sqrt (C.M / B) := by
  apply Real.sqrt_le_sqrt
  have hBa : B ≤ norm a := by
    cases unit
    · obtain ⟨ha, -⟩ := Finset.mem_filter.mp ha
      exact ((Sieve.mem_paperShell F (c * C.d) B a).mp ha).2.2.1.le
    · have hat : a = ⊤ := Finset.mem_singleton.mp (Finset.mem_filter.mp ha).1
      simp [hat, hunit rfl, norm]
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) hBa

private lemma pairSum_mul (C : Context Q) (z : ℂ)
    (f : (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ) :
    C.pairSum (fun p hp => z * f p hp) = z * C.pairSum f := by
  unfold Context.pairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp

private lemma pairSum_sum {α : Type*} (C : Context Q) (s : Finset α)
    (f : α → (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ) :
    C.pairSum (fun p hp => ∑ i ∈ s, f i p hp) =
      ∑ i ∈ s, C.pairSum (f i) := by
  unfold Context.pairSum
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp

theorem assembly (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hM : 1 ≤ C.M) (hB : 1 ≤ B)
    (w : Ideal (𝓞 F) → Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ)
    (hdensity : ∀ p ∈ C.pairs,
      Context.largeDensity ((c * C.d) * (p.1 * p.2)) (C.Z2 B) =
        ∑ e ∈ C.mobiusDivisors, ∑ P ∈ ErrorRectangles.directRectangles C B,
          ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
            w e f₁ f₂ * (if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then 1 else 0))
    (hw : ∀ e ∈ C.mobiusDivisors, ∀ P ∈ ErrorRectangles.directRectangles C B,
      ∀ f₁ ∈ divisorBin (F := F) P.1, ∀ f₂ ∈ divisorBin (F := F) P.2,
        ‖w e f₁ f₂‖ ≤ (1 / norm e) / (P.1 * P.2)) :
    ‖E4 C B unit‖ ≤ Real.sqrt (C.M / B) *
      (‖C.kappa * C.mass‖ * (∑ e ∈ C.mobiusDivisors, 1 / norm e) *
        ∑ P ∈ ErrorRectangles.directRectangles C B,
          rectangleMass C B unit P / (P.1 * P.2)) := by
  let S := ErrorRectangles.directRectangles C B
  let R := C.originalRows B unit
  let v := fun f₁ f₂ a => C.pairSum (fun p hp =>
    if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then C.coefficient p * C.primitive p hp a else 0)
  have heq : E4 C B unit =
      ∑ e ∈ C.mobiusDivisors, ∑ P ∈ S,
        ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
          ∑ a ∈ R, (C.kappa * C.mass) * (Real.sqrt (C.M / norm a) : ℂ) *
            w e f₁ f₂ * v f₁ f₂ a := by
    unfold E4
    have hrewrite : C.pairSum (fun p hp => C.coefficient p *
        ∑ a ∈ R, C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) *
          C.mass * Context.largeDensity ((c * C.d) * (p.1 * p.2)) (C.Z2 B)) =
        C.pairSum (fun p hp => C.coefficient p *
        ∑ a ∈ R, C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) *
          C.mass * (∑ e ∈ C.mobiusDivisors, ∑ P ∈ S,
            ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
              w e f₁ f₂ * (if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then 1 else 0))) := by
      unfold Context.pairSum
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp only
      rw [hdensity p hp]
    rw [hrewrite]
    simp only [Finset.mul_sum, pairSum_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P hP
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f₁ hf₁
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f₂ hf₂
    apply Finset.sum_congr rfl
    intro a ha
    rw [← pairSum_mul]
    unfold Context.pairSum
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs <;> simp [v, mul_assoc] <;> ring
  rw [heq]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ e ∈ C.mobiusDivisors, ∑ P ∈ S,
        ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
          ∑ a ∈ R, Real.sqrt (C.M / B) * ‖C.kappa * C.mass‖ *
            ((1 / norm e) / (P.1 * P.2)) * ‖v f₁ f₂ a‖ := by
      apply Finset.sum_le_sum
      intro e he
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro P hP
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro f₁ hf₁
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro f₂ hf₂
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a ha
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h := hw e he P hP f₁ hf₁ f₂ hf₂
      have hr := row_sqrt_le C B unit hunit hM hB ha
      calc
        _ ≤ ‖C.kappa * C.mass‖ * Real.sqrt (C.M / B) *
            ((1 / norm e) / (P.1 * P.2)) * ‖v f₁ f₂ a‖ := by
          gcongr
          simp only [norm_mul]; exact le_rfl
        _ = _ := by simp only [norm_mul]; ring
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
        rectangleMass, S, R, v]
      simp_rw [← Finset.sum_comm (s := C.mobiusDivisors)]
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro P hP
      apply Finset.sum_congr rfl
      intro f₁ hf₁
      apply Finset.sum_congr rfl
      intro f₂ hf₂
      apply Finset.sum_congr rfl
      intro a ha
      ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirectAssembly

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirectGeometry
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma norm_le_of_dvd {a b : Ideal (𝓞 F)} (hb : b ≠ ⊥) (h : a ∣ b) :
    norm a ≤ norm b := by
  unfold norm
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h))

private lemma norm_mul (a b : Ideal (𝓞 F)) : norm (a * b) = norm a * norm b := by
  simp [norm, map_mul]

private lemma bin_exists (X : ℝ) (hX : 1 ≤ 2 * X) (f : Ideal (𝓞 F))
    (hf0 : f ≠ ⊥) (hf : norm f ≤ 2 * X) :
    ∃ P ∈ ErrorRectangles.scales X, 1 ≤ P ∧ P ≤ 2 * X ∧ ErrorRectangles.InBin P f := by
  have hfn : 1 ≤ norm f := by
    unfold norm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hf0)
  have hXX : 2 * X ≤ 2 * max 1 X := by gcongr; exact le_max_right _ _
  have hcover : ∃ j : ℕ, norm f ≤ (2 : ℝ) ^ j :=
    ⟨Vendor.dyadicLength (2 * max 1 X), hf.trans (hXX.trans (Vendor.dyadicLength_cover _))⟩
  let j := Nat.find hcover
  have hj : norm f ≤ (2 : ℝ) ^ j := Nat.find_spec hcover
  have hjle : j ≤ Vendor.dyadicLength (2 * max 1 X) :=
    Nat.find_min' hcover (hf.trans (hXX.trans (Vendor.dyadicLength_cover _)))
  rcases hj0 : j with _ | k
  · refine ⟨1, by simp [ErrorRectangles.scales], le_rfl, hX, hf0, ?_, ?_⟩
    · simpa using hfn
    · have hh : norm f ≤ 1 := by simpa [hj0] using hj
      linarith
  · have hk : k < Vendor.dyadicLength (2 * max 1 X) := by omega
    have hlow : (2 : ℝ) ^ k < norm f := by
      exact lt_of_not_ge (Nat.find_min hcover (by omega))
    refine ⟨(2 : ℝ) ^ k, ?_, one_le_pow₀ (by norm_num), hlow.le.trans hf, hf0, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · split_ifs <;> linarith
    · simpa [hj0, pow_succ'] using hj

private lemma bin_unique {X P R : ℝ} {f : Ideal (𝓞 F)}
    (hP : P ∈ ErrorRectangles.scales X) (hR : R ∈ ErrorRectangles.scales X)
    (hp : ErrorRectangles.InBin P f) (hr : ErrorRectangles.InBin R f) : P = R := by
  have power {S : ℝ} (hS : S ∈ ErrorRectangles.scales X) : ∃ i : ℕ, S = 2 ^ i := by
    rcases Finset.mem_insert.mp hS with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, hi.symm⟩
  obtain ⟨i, rfl⟩ := power hP
  obtain ⟨j, rfl⟩ := power hR
  have step {i j : ℕ} (hij : i < j) : 2 * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
    calc
      _ = (2 : ℝ) ^ (i+1) := by rw [pow_succ'];
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hij
  have nonone {j : ℕ} (hj : 0 < j) : (2 : ℝ) ^ j ≠ 1 := by
    have hh : (2 : ℝ) ≤ 2 ^ j := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    linarith
  rcases lt_trichotomy i j with hij | hij | hij
  · have hj := nonone (by omega : 0 < j)
    have hl : (2 : ℝ) ^ j < norm f := by simpa [hj] using hr.2.1
    have hh := step hij
    linarith [hp.2.2]
  · rw [hij]
  · have hi := nonone (by omega : 0 < i)
    have hl : (2 : ℝ) ^ i < norm f := by simpa [hi] using hp.2.1
    have hh := step hij
    linarith [hr.2.2]

private lemma norm_nonneg (a : Ideal (𝓞 F)) : 0 ≤ norm a := by
  unfold norm; positivity

private lemma bin_admissible (C : Context Q) (B : ℝ)
    (hn : 1 ≤ norm C.d) {e : Ideal (𝓞 F)} (he : e ∈ C.mobiusDivisors)
    {P : ℝ × ℝ} (hrect : P ∈ ErrorRectangles.rectangles C)
    {a b : Ideal (𝓞 F)} (ha : ErrorRectangles.InBin P.1 a)
    (hb : ErrorRectangles.InBin P.2 b) (hl : C.Z2 B < norm (e * (a*b))) :
    P ∈ ErrorRectangles.directRectangles C B := by
  have hcd0 : c * C.d ≠ ⊥ := mul_ne_zero C.D.original_ne_bot C.hd0
  have hed : e ∣ c * C.d := by
    have hr0 : (c * C.d).radical ≠ ⊥ := by
      intro h
      apply hcd0
      apply bot_unique
      simpa [h] using (Ideal.le_radical : c * C.d ≤ (c * C.d).radical)
    have hd := (mem_idealDivisors hr0).mp he
    exact hd.trans (Ideal.dvd_iff_le.mpr Ideal.le_radical)
  have hen : norm e ≤ norm c * norm C.d := by
    simpa [norm_mul] using norm_le_of_dvd hcd0 hed
  have hP := ErrorRectangles.rectangle_endpoints C P hrect
  have hh : norm (e * (a*b)) ≤ (max 1 (norm c) * norm C.d) * (4 * (P.1*P.2)) := by
    rw [norm_mul, norm_mul]
    have hab : norm a * norm b ≤ (2*P.1)*(2*P.2) :=
      mul_le_mul ha.2.2 hb.2.2 (norm_nonneg b) (by linarith [hP.1])
    calc
      _ ≤ (norm c * norm C.d) * ((2*P.1)*(2*P.2)) :=
        mul_le_mul hen hab (mul_nonneg (norm_nonneg a) (norm_nonneg b))
          (mul_nonneg (norm_nonneg c) (norm_nonneg C.d))
      _ ≤ (max 1 (norm c) * norm C.d) * ((2*P.1)*(2*P.2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 (norm c)) (norm_nonneg C.d))
          (by nlinarith [hP.1, hP.2.1])
      _ = _ := by ring
  apply Finset.mem_filter.mpr
  refine ⟨hrect, ?_⟩
  change ErrorRectangles.lowerConstant c * Real.sqrt (C.M / B) *
    Real.rpow (C.M*C.N) C.δ / norm C.d ≤ P.1*P.2
  rw [mul_assoc]
  change ErrorRectangles.lowerConstant c * C.Z2 B / norm C.d ≤ P.1*P.2
  rw [ErrorRectangles.lowerConstant, div_le_iff₀ (by linarith : 0 < norm C.d)]
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < 4 * max 1 (norm c))).mpr
  nlinarith

private lemma sum_if_out {α : Type*} (s : Finset α) (P : Prop) [Decidable P]
    (f : α → ℂ) : (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if P then f i else 0 := by
  split_ifs <;> simp [*]

def weight (Z : ℝ) (e a b : Ideal (𝓞 F)) : ℂ :=
  if Z < norm (e * (a*b)) then
    (UniqueFactorizationMonoid.moebius e : ℂ) * (UniqueFactorizationMonoid.moebius a : ℂ) *
      (UniqueFactorizationMonoid.moebius b : ℂ) /
        ((norm e : ℂ) * (norm a : ℂ) * (norm b : ℂ)) else 0

private lemma density_bins (C : Context Q) (B : ℝ)
    (hn : 1 ≤ norm C.d) (hnN : norm C.d ≤ 2*C.N)
    {p : Ideal (𝓞 F) × Ideal (𝓞 F)} (hp : p ∈ C.pairs)
    {e : Ideal (𝓞 F)} (he : e ∈ C.mobiusDivisors) :
    (∑ a ∈ idealDivisors p.1, ∑ b ∈ idealDivisors p.2, weight (C.Z2 B) e a b) =
      ∑ P ∈ ErrorRectangles.directRectangles C B,
        ∑ a ∈ idealDivisors p.1, ∑ b ∈ idealDivisors p.2,
          if ErrorRectangles.InBin P.1 a ∧ ErrorRectangles.InBin P.2 b then
            weight (C.Z2 B) e a b else 0 := by
  have hpv := (Finset.mem_filter.mp hp).2
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have had := (mem_idealDivisors hpv.hu0).mp ha
  have hbd := (mem_idealDivisors hpv.hv0).mp hb
  by_cases hl : C.Z2 B < norm (e*(a*b))
  · have hpp := (Finset.mem_filter.mp hp).1
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hpp
    have huN : norm p.1 ≤ 2*C.N / norm C.d :=
      ((Sieve.mem_idealAdmissibleFinset F c _ _).mp (Finset.mem_filter.mp hu).1).2.2
    have hvN : norm p.2 ≤ 2*C.N / norm C.d :=
      ((Sieve.mem_idealAdmissibleFinset F c _ _).mp (Finset.mem_filter.mp hv).1).2.2
    have hX : 1 ≤ 2*(C.N / norm C.d) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < norm C.d)]
      simpa using hnN
    obtain ⟨P₁,hP₁s,hP₁,hP₁N,hP₁a⟩ := bin_exists _ hX a (ne_bot_of_mem_idealDivisors ha)
      ((norm_le_of_dvd hpv.hu0 had).trans (by simpa [mul_div_assoc] using huN))
    obtain ⟨P₂,hP₂s,hP₂,hP₂N,hP₂b⟩ := bin_exists _ hX b (ne_bot_of_mem_idealDivisors hb)
      ((norm_le_of_dvd hpv.hv0 hbd).trans (by simpa [mul_div_assoc] using hvN))
    have hrect : (P₁,P₂) ∈ ErrorRectangles.rectangles C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨hP₁s,hP₂s⟩,hP₁,hP₂,?_,?_,p,hp,a,b,had,hbd,hP₁a,hP₂b⟩ <;>
        simpa [mul_div_assoc] using (by assumption : _)
    have hAdm := bin_admissible C B hn he hrect hP₁a hP₂b hl
    symm
    rw [Finset.sum_eq_single (P₁,P₂)]
    · simp [hP₁a, hP₂b]
    · intro R hR hne
      have hRs := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
      by_cases hRa : ErrorRectangles.InBin R.1 a
      · by_cases hRb : ErrorRectangles.InBin R.2 b
        · have h1 := bin_unique hRs.1 hP₁s hRa hP₁a
          have h2 := bin_unique hRs.2 hP₂s hRb hP₂b
          exact (hne (Prod.ext h1 h2)).elim
        · simp [hRb]
      · simp [hRa]
    · intro hnmem
      exact (hnmem hAdm).elim
  · simp [weight, hl]

private lemma sum_bin (u : Ideal (𝓞 F)) (hu : u ≠ ⊥) (P : ℝ) (H : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ idealDivisors u, if ErrorRectangles.InBin P a then H a else 0) =
      ∑ a ∈ LargeDirectAssembly.divisorBin (F := F) P, if a ∣ u then H a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (by intros; rfl)
  ext a
  simp only [Finset.mem_filter, mem_idealDivisors hu, LargeDirectAssembly.divisorBin,
    mem_boundedNormIdeals]
  constructor
  · rintro ⟨had, hbin⟩
    exact ⟨⟨hbin.2.2, hbin⟩, had⟩
  · rintro ⟨⟨_, hbin⟩, had⟩
    exact ⟨had, hbin⟩

theorem density_expansion (C : Context Q) (B : ℝ)
    (hn : 1 ≤ norm C.d) (hnN : norm C.d ≤ 2*C.N)
    {p : Ideal (𝓞 F) × Ideal (𝓞 F)} (hp : p ∈ C.pairs) :
    Context.largeDensity ((c*C.d)*(p.1*p.2)) (C.Z2 B) =
      ∑ e ∈ C.mobiusDivisors, ∑ P ∈ ErrorRectangles.directRectangles C B,
        ∑ a ∈ LargeDirectAssembly.divisorBin (F := F) P.1,
          ∑ b ∈ LargeDirectAssembly.divisorBin (F := F) P.2,
            weight (C.Z2 B) e a b * (if a ∣ p.1 ∧ b ∣ p.2 then 1 else 0) := by
  have hpv := (Finset.mem_filter.mp hp).2
  rw [LargeDirectDictionary.largeDensity_triple C p hpv]
  apply Finset.sum_congr rfl
  intro e he
  change (∑ a ∈ idealDivisors p.1, ∑ b ∈ idealDivisors p.2, weight (C.Z2 B) e a b) = _
  rw [density_bins C B hn hnN hp he]
  apply Finset.sum_congr rfl
  intro P hP
  have heq : (∑ a ∈ idealDivisors p.1, ∑ b ∈ idealDivisors p.2,
      if ErrorRectangles.InBin P.1 a ∧ ErrorRectangles.InBin P.2 b then weight (C.Z2 B) e a b else 0) =
      ∑ a ∈ idealDivisors p.1, if ErrorRectangles.InBin P.1 a then
        ∑ b ∈ idealDivisors p.2, if ErrorRectangles.InBin P.2 b then weight (C.Z2 B) e a b else 0
        else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> simp [*]
  rw [heq, sum_bin p.1 hpv.hu0]
  apply Finset.sum_congr rfl
  intro a ha
  rw [sum_bin p.2 hpv.hv0, sum_if_out]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h1 : a ∣ p.1 <;> by_cases h2 : b ∣ p.2 <;> simp [h1, h2]

private lemma moebius_norm_le (a : Ideal (𝓞 F)) :
    ‖(UniqueFactorizationMonoid.moebius a : ℂ)‖ ≤ 1 := by
  by_cases ha : Squarefree a
  · rw [ha.moebius_eq]
    simp
  · simp [UniqueFactorizationMonoid.moebius_of_not_squarefree ha]

theorem weight_bound (C : Context Q) (B : ℝ)
    {e : Ideal (𝓞 F)} (he : e ∈ C.mobiusDivisors)
    {P : ℝ × ℝ} (hP : P ∈ ErrorRectangles.directRectangles C B)
    {a b : Ideal (𝓞 F)} (ha : a ∈ LargeDirectAssembly.divisorBin (F := F) P.1)
    (hb : b ∈ LargeDirectAssembly.divisorBin (F := F) P.2) :
    ‖weight (C.Z2 B) e a b‖ ≤ (1 / norm e) / (P.1*P.2) := by
  have hrect := (Finset.mem_filter.mp hP).1
  have hPend := ErrorRectangles.rectangle_endpoints C P hrect
  have habin := (Finset.mem_filter.mp ha).2
  have hbbin := (Finset.mem_filter.mp hb).2
  have hPa : P.1 ≤ norm a := by
    by_cases h : P.1 = 1
    · simpa [h] using habin.2.1
    · exact (by simpa [h] using habin.2.1 : P.1 < norm a).le
  have hPb : P.2 ≤ norm b := by
    by_cases h : P.2 = 1
    · simpa [h] using hbbin.2.1
    · exact (by simpa [h] using hbbin.2.1 : P.2 < norm b).le
  have hepos : 0 < norm e := by
    unfold norm
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (ne_bot_of_mem_idealDivisors he))
  have hapos : 0 < norm a := by linarith [hPend.1]
  have hbpos : 0 < norm b := by linarith [hPend.2.1]
  have hPpos : 0 < P.1*P.2 := by nlinarith [hPend.1, hPend.2.1]
  unfold weight
  split_ifs
  · simp only [norm_div, _root_.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hepos, abs_of_pos hapos, abs_of_pos hbpos]
    calc
      _ ≤ 1 / (norm e * norm a * norm b) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          _ ≤ 1*1*1 := mul_le_mul (mul_le_mul (moebius_norm_le e) (moebius_norm_le a)
            (by positivity) (by norm_num)) (moebius_norm_le b) (by positivity) (by norm_num)
          _ = 1 := by ring
      _ ≤ (1 / norm e) / (P.1*P.2) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (by positivity)
        have hh := mul_le_mul hPa hPb (by linarith [hPend.2.1]) (by linarith [hPend.1])
        nlinarith
  · simp only [norm_zero]
    positivity

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirectGeometry

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorBin (P : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F (2 * P)).filter (ErrorRectangles.InBin P)

def rectangleMass (C : Context Q) (B : ℝ) (unit : Bool) (P : ℝ × ℝ) : ℝ :=
  ∑ f₁ ∈ divisorBin (F := F) P.1, ∑ f₂ ∈ divisorBin (F := F) P.2,
    ∑ a ∈ C.originalRows B unit,
      ‖C.pairSum (fun p hp =>
        if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
          C.coefficient p * C.primitive p hp a
        else 0)‖

def residueMagnitude (C : Context Q) : ℝ := ‖C.kappa * C.mass‖

def fixedDivisorMass (C : Context Q) : ℝ :=
  ∑ f₀ ∈ C.mobiusDivisors, 1 / norm f₀

theorem large_divisor_expansion (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hδ : 0 < C.δ)
    (hB : 1 ≤ B) (hBK : B ≤ C.K) (hKM : C.K ≤ C.M)
    (hn : 1 ≤ norm C.d) (hnN : norm C.d ≤ 2 * C.N) :
    ‖E4 C B unit‖ ≤ Real.sqrt (C.M / B) *
      (residueMagnitude C * fixedDivisorMass C *
        ∑ P ∈ ErrorRectangles.directRectangles C B,
          rectangleMass C B unit P / (P.1 * P.2)) := by
  simpa only [residueMagnitude, fixedDivisorMass, rectangleMass,
    divisorBin, LargeDirectAssembly.rectangleMass, LargeDirectAssembly.divisorBin] using
    LargeDirectAssembly.assembly C B unit hunit hM hB
      (LargeDirectGeometry.weight (C.Z2 B))
      (fun p hp => LargeDirectGeometry.density_expansion C B hn hnN hp)
      (fun e he P hP a ha b hb => LargeDirectGeometry.weight_bound C B he hP ha hb)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDirect

end

end

end
