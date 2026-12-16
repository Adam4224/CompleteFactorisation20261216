module

public import LPPFiniteRingRank
public import LPPIntegralTrace
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-! Astra 6.2. The elementary conductor comparison on the actual
maximal-order quotient and the actual image of the rank-two real
order. This proves the weaker finite-ring estimate in LPP II Remark
6.5 with a direct elementary prime product. -/
noncomputable section
namespace LPPConductorActual
open LPPFiniteRingRank LPPIntegralTrace
open NumberField Module
open scoped BigOperators
set_option maxHeartbeats 4500000

theorem generated_of_basis {A : Type*} [CommRing A] {d : ℕ} (B : Basis (Fin d) ℤ A) :
    Generated A d :=
  ⟨B,fun x=>⟨fun i=>B.repr x i,B.sum_repr x⟩⟩

theorem generated_image {A C : Type*} [CommRing A] [CommRing C] {d : ℕ}
    (f : A→+*C) (onto : Function.Surjective f) (rank : Generated A d) : Generated C d := by
  obtain ⟨v,hv⟩ := rank
  refine ⟨fun i=>f (v i),?_⟩
  intro c
  obtain ⟨x,rfl⟩ := onto c
  obtain ⟨coeff,eq⟩ := hv x
  refine ⟨coeff,?_⟩
  rw [←eq,map_sum]
  simp only [map_zsmul]

theorem generated_ringOfIntegers (K : Type*) [Field K] [NumberField K] {d : ℕ}
    (rank : Module.finrank ℚ K=d) : Generated (𝓞 K) d := by
  let B := NumberField.RingOfIntegers.basis K
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin d := Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis B).symm.trans ((NumberField.RingOfIntegers.rank K).trans rank))
  exact generated_of_basis (B.reindex e)

theorem finite_of_annihilated {C : Type*} [CommRing C] {n d : ℕ}
    (hn : 0<n) (ann : (n:C)=0) (rank : Generated C d) : Finite C := by
  classical
  obtain ⟨v,hv⟩ := rank
  letI : NeZero n := ⟨hn.ne'⟩
  let f := ZMod.castHom (ringChar.dvd ann) C
  let cover : (Fin d → ZMod n) → C := fun coeff=>∑ i,f (coeff i)*v i
  apply Finite.of_surjective cover
  intro c
  obtain ⟨coeff,eq⟩ := hv c
  refine ⟨fun i=>(coeff i:ZMod n),?_⟩
  change (∑ i,f (coeff i:ZMod n)*v i)=c
  simpa only [map_intCast,zsmul_eq_mul] using eq

def quotient (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  𝓞 K ⧸ Ideal.span {(n:𝓞 K)}

instance (K : Type*) [Field K] [NumberField K] (n : ℕ) : CommRing (quotient K n) :=
  inferInstanceAs (CommRing (𝓞 K ⧸ Ideal.span {(n:𝓞 K)}))

def projection (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    𝓞 K→+*quotient K n := Ideal.Quotient.mk _

theorem projection_surj (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Function.Surjective (projection K n) := Ideal.Quotient.mk_surjective

theorem annihilate (K : Type*) [Field K] [NumberField K] (n : ℕ) : (n:quotient K n)=0 := by
  rw [←map_natCast (projection K n)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem quotient_rank (K : Type*) [Field K] [NumberField K] (n : ℕ) {d : ℕ}
    (rank : Module.finrank ℚ K=d) : Generated (quotient K n) d :=
  generated_image (projection K n) (projection_surj K n) (generated_ringOfIntegers K rank)

theorem quotient_finite (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 0<n) :
    Finite (quotient K n) :=
  finite_of_annihilated hn (annihilate K n) (quotient_rank K n rfl)

theorem subring_ann {A : Type*} [CommRing A] {n : ℕ} (S : Subring A)
    (ann : (n:A)=0) : (n:S)=0 := by
  apply Subtype.ext
  simpa only [Subring.coe_natCast,Subring.coe_zero] using ann

theorem real_order_image {A : Type*} [CommRing A] {a b : ℤ} (f : RealOrder a b→+*A)
    : Generated f.range 2 :=
  generated_image f.rangeRestrict f.rangeRestrict_surjective
    (generated_of_basis (LPPQuadraticOrder.basis a b))

def price (n : ℕ) : ℝ := 1/(1+2*Real.log n)

theorem price_nonneg {n : ℕ} (hn : 0<n) : 0≤price n := by
  have h := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  exact one_div_nonneg.mpr (show (0:ℝ)≤1+2*Real.log n by linarith only [h])

theorem relativeCorrection {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Finite A] [Finite B] [Finite C] [Finite D] {n : ℕ} (hn : 0<n)
    (annA : (n:A)=0) (annD : (n:D)=0)
    (rankA : Generated A 4) (rankD : Generated D 2) :
    (price n)^6 ≤ (fraction A*fraction D)/(fraction B*fraction C) := by
  have pA := frac_conductor A hn annA rankA
  have pD := frac_conductor D hn annD rankD
  have lower : (price n)^6≤fraction A*fraction D := by
    rw [show (6:ℕ)=4+2 by decide,pow_add]
    exact mul_le_mul pA pD (pow_nonneg (price_nonneg hn) _) (frac_nonneg A)
  have den : 0<fraction B*fraction C := mul_pos (frac_pos _) (frac_pos _)
  have upper : fraction B*fraction C≤1 := by
    simpa only [mul_one] using mul_le_mul (frac_le_one B) (frac_le_one C) (frac_nonneg C) zero_le_one
  have fee := mul_le_mul_of_nonneg_left upper (mul_nonneg (frac_nonneg A) (frac_nonneg D))
  rw [mul_one] at fee
  exact lower.trans ((le_div_iff₀ den).mpr fee)

theorem actualRelativeCorrection (K : Type*) [Field K] [NumberField K]
    (degree : Module.finrank ℚ K=4) {n : ℕ} (hn : 0<n)
    (B C : Subring (quotient K n)) {a b : ℤ} (f : RealOrder a b→+*quotient K n) :
    (price n)^6≤(fraction (quotient K n)*fraction f.range)/(fraction B*fraction C) := by
  haveI : Finite (quotient K n) := quotient_finite K hn
  exact relativeCorrection hn (annihilate K n) (subring_ann f.range (annihilate K n))
    (quotient_rank K n degree) (real_order_image f)

end LPPConductorActual

set_option linter.hashCommand false in
#print axioms LPPConductorActual.actualRelativeCorrection
