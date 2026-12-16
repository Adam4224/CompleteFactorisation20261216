module

public import BitYCarriedVolume

@[expose] public section

/-! Polynomial bounds on the exact local envelope, the product of
root counts and the binary list used for a power of two. -/
noncomputable section
namespace BitYCarried
open KalaiLocalRootCRT (PrimePower moduli modulus_positive carriedWeight)
open KalaiCarriedFactors (addPrime merge merged_product coefficientFactors coefficient_product)
open KalaiPhysicalFilter (modulus)
open KalaiPrimePowerRoots (weight)
open KalaiDyadicProposal (bandUpper)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {n m k q p W : ℕ} {xs d u v : List ℕ} {f : PrimePower} {fs : List PrimePower}

open KalaiLocalRootCRT (Tables sizeProduct)
open KalaiRootCRT (count ModularRoot)

theorem weight_bound (hp : p.Prime) (e : ℕ) : weight p e ≤ p^e * p^e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    have h := hp.two_le
    match e with
    | 0 => exact le_rfl
    | 1 =>
      rw [weight,pow_one]
      exact h.trans (Nat.le_mul_of_pos_right _ hp.pos)
    | e+2 =>
      rw [weight]
      have small : e+3 ≤ p^(e+2) :=
        (Nat.lt_two_pow_self (n:=e+2)).trans_le (Nat.pow_le_pow_left h _)
      have sq : 4 ≤ p^2 := Nat.pow_le_pow_left h 2
      have pos : 1 ≤ p^e := Nat.one_le_pow _ _ hp.pos
      have step : 1+p^e ≤ p^(e+2) := by
        rw [pow_add]
        exact le_trans (by omega : 1+p^e ≤ p^e*4) (Nat.mul_le_mul_left _ sq)
      have first : p*p^e ≤ p^(e+2) := by
        rw [←pow_succ',pow_succ p (e+1)]
        exact Nat.le_mul_of_pos_right _ hp.pos
      calc
        _ ≤ p^(e+2)+p*(p^e*p^e) :=
          Nat.add_le_add small (Nat.mul_le_mul_left _ (ih e (by omega)))
        _ ≤ p^(e+2)*(1+p^e) := by
          rw [←mul_assoc,mul_add,mul_one]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ first) _
        _ ≤ _ := Nat.mul_le_mul_left _ step

theorem total_bound (fs : List PrimePower) :
    carriedWeight fs ≤ modulus (moduli fs)*modulus (moduli fs) := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    change weight f.p f.e * carriedWeight fs ≤
      (f.p^f.e*modulus (moduli fs))*(f.p^f.e*modulus (moduli fs))
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (weight_bound f.prime f.e) ih

theorem weight_size (hp : p.Prime) {e : ℕ} (h : (p^e).size ≤ W) : (weight p e).size ≤ 2*W :=
  (Nat.size_le_size (weight_bound hp e)).trans
    ((BitYArithmetic.size_mul _ _).trans (by omega))

theorem Fits.total (h : Fits W fs) : (carriedWeight fs).size ≤ 2*W :=
  (Nat.size_le_size (total_bound fs)).trans
    ((BitYArithmetic.size_mul _ _).trans (by have := h.width; omega))

theorem root_count (D : ℤ) (hp : 0<p) : count D p ≤ p := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have h := Nat.card_le_card_of_injective (Subtype.val : ModularRoot D p → ZMod p)
    Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α:=ZMod p),ZMod.card] at h
  exact h

theorem table_bound {D : ℤ} (fs : List PrimePower)
    (t : Tables D (moduli fs)) : sizeProduct D (moduli fs) t ≤ modulus (moduli fs) := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    change Tables D (f.p^f.e::moduli fs) at t
    change t.1.size * sizeProduct D (moduli fs) t.2 ≤ f.p^f.e * modulus (moduli fs)
    refine Nat.mul_le_mul ?_ (ih t.2)
    rw [KalaiLocalRootProgram.Code.size_eq_count]
    exact root_count _ (pow_pos f.prime.pos _)

theorem binary_bound {N : ℕ} (h : Odd N) (e : ℕ) :
    (KalaiBinaryRoots.roots (KalaiClassLaw.disc N) e).length ≤ 4 := by
  apply KalaiBinaryRoots.odd_rhs_at_most_four
  obtain ⟨n,hn⟩ := h
  unfold KalaiClassLaw.disc
  omega

end BitYCarried
#print axioms BitYCarried.binary_bound
#print axioms BitYCarried.table_bound
#print axioms BitYCarried.total_bound
