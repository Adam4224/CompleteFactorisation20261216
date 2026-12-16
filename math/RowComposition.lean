module

public import SignedCertificates
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Composition of signed occurrences, rational factors and fields. -/
open Polynomial
open scoped Classical
namespace RowComposition
variable {G : Type*} [CommGroup G] {ι : Type*}

def sideUnit (s : Finset ι) (A : G) (x : ι → G) (pos : ι → Bool) (m : ι → ℕ) : G :=
  ∏ i ∈ s, (A*(if pos i then x i else 1))^(m i)

theorem sideRatio (s : Finset ι) (A : G) (x : ι → G) (pos : ι → Bool) (m : ι → ℕ) :
    sideUnit s A x pos m / sideUnit s A x (fun i => !pos i) m =
      ∏ i ∈ s,x i ^ (if pos i then (m i:ℤ) else -(m i:ℤ)) := by
  rw [sideUnit,sideUnit,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : pos i <;> simp [h,mul_pow,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

theorem sideAtInput {N : ℕ} (s : Finset ι) (A : ℤ) (a b : ι → ℤ) (pos : ι → Bool)
    (m : ι → ℕ) (r : ZMod N) (Au : (ZMod N)ˣ) (x : ι → (ZMod N)ˣ)
    (hA : (Au:ZMod N)=A) (hx : ∀ i ∈ s,(x i:ZMod N)=(a i:ZMod N)-(b i:ZMod N)*r) :
    aeval ((A:ZMod N)*r) (SignedCertificates.side s A a b pos m) =
      ((sideUnit s Au x pos m : (ZMod N)ˣ):ZMod N) := by
  rw [SignedCertificates.side,sideUnit,map_prod]
  simp only [Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i hi
  cases h : pos i <;> simp [h,SignedCertificates.atom,hA,hx i hi]
  ring

theorem evaluatedRatio {N : ℕ} (s : Finset ι) (A : ℤ) (a b : ι → ℤ) (pos : ι → Bool)
    (m : ι → ℕ) (r : ZMod N) (Au : (ZMod N)ˣ) (x : ι → (ZMod N)ˣ)
    (hA : (Au:ZMod N)=A) (hx : ∀ i ∈ s,(x i:ZMod N)=(a i:ZMod N)-(b i:ZMod N)*r) :
    (aeval ((A:ZMod N)*r) (SignedCertificates.side s A a b pos m)) *
      (aeval ((A:ZMod N)*r) (SignedCertificates.side s A a b (fun i=> !pos i) m))⁻¹ =
      ((∏ i ∈ s,x i ^ (if pos i then (m i:ℤ) else -(m i:ℤ)) : (ZMod N)ˣ) : ZMod N) := by
  rw [sideAtInput _ _ _ _ _ _ _ Au x hA hx,sideAtInput _ _ _ _ _ _ _ Au x hA hx,
    ZMod.inv_coe_unit,← Units.val_mul,← div_eq_mul_inv,sideRatio]

theorem signedPowers (s : Finset ι) (x : G) (e : ι → ℤ) :
    ∏ i ∈ s,x^(e i) = x^(∑ i ∈ s,e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]

theorem rationalRoot (s : Finset ι) (x : ι → G) (e : ι → ℤ) (even : ∀ i ∈ s, Even (e i)) :
    (∏ i ∈ s,x i^(e i/2))^2 = ∏ i ∈ s,x i^(e i) := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨k,hk⟩ := even i hi
  have e2 : e i/2=k := by omega
  rw [e2,hk,pow_two,zpow_add]

/-- Multiply checked public rows with every signed occurrence retained.
Fields may have different atom sets; rows with target one include all public
pivots and intermediate descent identities. -/
theorem rowProduct {Row Rat Fld : Type*} {Atom : Fld → Type*} (s : Finset Row)
    (B : Finset Rat) (J : Finset Fld) (A : (j : Fld) → Finset (Atom j))
    (value : Row → G) (rat : Rat → G) (x : (j : Fld) → Atom j → G)
    (er : Row → Rat → ℤ) (ea : Row → (j : Fld) → Atom j → ℤ)
    (rows : ∀ k ∈ s,value k = (∏ v ∈ B,rat v ^ er k v) *
      ∏ j ∈ J, ∏ i ∈ A j,x j i ^ ea k j i) :
    (∏ k ∈ s,value k) = (∏ v ∈ B,rat v^(∑ k ∈ s,er k v)) *
      ∏ j ∈ J, ∏ i ∈ A j,x j i^(∑ k ∈ s,ea k j i) := by
  rw [Finset.prod_congr rfl rows,Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl (fun v _ => signedPowers s _ _)
  · rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl (fun i _ => signedPowers s _ _)

#print axioms rowProduct
#print axioms rationalRoot
#print axioms evaluatedRatio
end RowComposition
