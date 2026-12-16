module

public import SmoothEulerSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

/-! Astra 6.2. The missing Euler factors for an actual induced
character, including a uniform modulus bound on their combined cost. -/
noncomputable section
namespace ImprimitiveEuler
open Finset Complex CharacterPhases SmoothEulerSeries DirichletCharacter
open scoped BigOperators Classical

theorem primeNorm {m : ℕ} (χ : Character m) {s : ℂ} (sp : 0<s.re) {p : ℕ} (pp : p.Prime) :
    ‖coefficient χ s p‖<1 := by
  rw [normCoefficient χ s pp.pos]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _)).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast pp.one_lt) (neg_lt_zero.mpr sp))

theorem induced {d m : ℕ} (hm : d∣m) (ψ : Character d) (y : ℕ) {s : ℂ} (sp : 0<s.re) :
    product (changeLevel hm ψ) y s=product ψ y s*
      ∏ p ∈ (y+1).primesBelow.filter (·∣m),(1-coefficient ψ s p) := by
  unfold product
  rw [prod_filter,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primesBelow hp
  by_cases bad : p∣m
  · have nu : ¬IsUnit (p:ZMod m) := fun u => (pp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime _ _).mp u)) bad
    have ne : 1-coefficient ψ s p≠0 := by
      intro e
      have v := primeNorm ψ sp pp
      rw [←sub_eq_zero.mp e,norm_one] at v
      exact (lt_irrefl _ v)
    simp [coefficient,(changeLevel hm ψ).map_nonunit nu,bad]
    exact (inv_mul_cancel₀ ne).symm
  · let u : (ZMod m)ˣ := ((ZMod.isUnit_iff_coprime _ _).mpr (pp.coprime_iff_not_dvd.mpr bad)).unit
    have h : (u:ZMod m)=(p:ZMod m) := IsUnit.unit_spec ((ZMod.isUnit_iff_coprime _ _).mpr (pp.coprime_iff_not_dvd.mpr bad))
    have eq := changeLevel_eq_cast_of_dvd ψ hm u
    rw [h,ZMod.cast_natCast hm] at eq
    simp [coefficient,bad,eq]

theorem divisorCost {m T : ℕ} (mp : 0<m) {η : ℝ} (ep : 0<η) (big : (2:ℝ)^(1/η)≤(T:ℝ))
    (S : Finset ℕ) (sub : S⊆m.primeFactors) : (2:ℝ)^S.card≤2^T*(m:ℝ)^η := by
  let cut := fun p : ℕ => p<T
  have card : (S.filter cut).card≤T := by
    apply (card_le_card (t := range T) (fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans
    simp
  have dvd := (prod_dvd_prod_of_subset S m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
  have high (p : ℕ) (hp : T≤p) : (2:ℝ)≤(p:ℝ)^η := by
    have z := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) (big.trans (Nat.cast_le.mpr hp)) ep.le
    simpa only [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),one_div_mul_cancel ep.ne',Real.rpow_one] using z
  have each (p : ℕ) (hp : p∈S) : (2:ℝ)≤(if cut p then (2:ℝ) else 1)*(p:ℝ)^η := by
    by_cases e : cut p
    · rw [if_pos e]
      have one : (1:ℝ)≤p := by exact_mod_cast (Nat.mem_primeFactors.mp (sub hp)).1.one_lt.le
      exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow one ep.le)
    · rw [if_neg e,one_mul];exact high p (le_of_not_gt e)
  have z := prod_le_prod₀ (fun p (_ : p∈S) => (by norm_num : (0:ℝ)≤2)) each
  rw [prod_const,prod_mul_distrib,←prod_filter cut (fun _ => (2:ℝ)),
    prod_const,Real.finsetProd_rpow S (fun p => (p:ℝ)) (fun p _ => Nat.cast_nonneg p) η] at z
  apply z.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) card) _ (Real.rpow_nonneg (by positivity) _) (by positivity))
  rw [←Nat.cast_prod]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_of_dvd mp dvd)) ep.le

theorem cost {d m T : ℕ} (mp : 0<m) (hm : d∣m) (ψ : Character d) (y : ℕ) {s : ℂ} (sp : 0<s.re)
    {η : ℝ} (ep : 0<η) (big : (2:ℝ)^(1/η)≤(T:ℝ)) :
    ‖product (changeLevel hm ψ) y s‖≤‖product ψ y s‖*(2^T*(m:ℝ)^η) := by
  rw [induced hm ψ y sp,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let S := (y+1).primesBelow.filter (·∣m)
  have sub : S⊆m.primeFactors := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow a,b,mp.ne'⟩
  have each (p : ℕ) (hp : p∈S) : ‖1-coefficient ψ s p‖≤2 := by
    have z := (primeNorm ψ sp (Nat.mem_primeFactors.mp (sub hp)).1).le
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith only [z])
  have z := prod_le_prod₀ (fun p (_ : p∈S) => norm_nonneg (1-coefficient ψ s p)) each
  rw [prod_const] at z
  exact z.trans (divisorCost mp ep big S sub)

theorem primitiveLift {m : ℕ} (χ : Character m) (mp : 0<m) (non : χ≠1) :
    0<χ.conductor ∧ χ.conductor≤m ∧ χ.primitiveCharacter≠1 ∧ IsPrimitive χ.primitiveCharacter ∧
    χ=changeLevel (conductor_dvd_level χ) χ.primitiveCharacter := by
  have d := conductor_dvd_level χ
  have eq : χ=changeLevel d χ.primitiveCharacter := (factorsThrough_conductor χ).choose_spec.choose_spec
  refine ⟨Nat.pos_of_dvd_of_pos d mp,Nat.le_of_dvd mp d,?_,primitiveCharacter_isPrimitive χ,eq⟩
  intro e
  apply non
  rw [eq,e,map_one]

end ImprimitiveEuler
#print axioms ImprimitiveEuler.cost
#print axioms ImprimitiveEuler.primitiveLift
