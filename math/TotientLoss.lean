module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. An elementary reciprocal totient bound uniform in every
determinant content, including a fibre with very few residue classes. -/
namespace TotientLoss
open Finset
open scoped BigOperators

theorem distinctProduct (s : Finset ℕ) (hs : ∀ p ∈ s, 2≤p) :
    (∏ p ∈ s, (p:ℝ)/((p:ℝ)-1)) ≤ (s.card:ℝ)+1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s top ih =>
    have pn : p∉s := fun h => (Nat.lt_irrefl p) (top p h)
    have hp := hs p (mem_insert_self p s)
    have small (q) (hq : q∈s) := hs q (mem_insert_of_mem hq)
    have bound := ih small
    have sub : s ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨small q hq,top q hq⟩
    have card := card_le_card sub
    rw [Nat.card_Ico] at card
    have nat : s.card+2≤p := by omega
    have re : (s.card:ℝ)+2≤p := by exact_mod_cast nat
    have pos : 0<(p:ℝ)-1 := by linarith [(Nat.cast_nonneg s.card : (0:ℝ)≤s.card)]
    rw [prod_insert pn,card_insert_of_notMem pn,Nat.cast_add_one]
    apply (mul_le_mul_of_nonneg_left bound (div_nonneg (Nat.cast_nonneg _) pos.le)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    linarith only [re]

theorem primeCount (n : ℕ) (hn : 0<n) : n.primeFactors.card < n.size := by
  apply Nat.lt_size.mpr
  apply le_trans _ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)

theorem ratio (n : ℕ) (hn : 0<n) :
    (n:ℝ)/(n.totient:ℝ) ≤ (n.size:ℝ) := by
  let s := n.primeFactors
  have prime (p) (hp : p∈s) : 2≤p := (Nat.prime_of_mem_primeFactors hp).two_le
  have φ : 0<(n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have prodp : 0 < ∏ p∈s, ((p:ℝ)-1) := by
    apply prod_pos
    intro p hp
    have e : (2:ℝ)≤p := by exact_mod_cast prime p hp
    linarith
  have eq := Nat.totient_mul_prod_primeFactors n
  have id : (n.totient:ℝ)*(∏ p∈s, (p:ℝ)) = (n:ℝ)*(∏ p∈s, ((p-1:ℕ):ℝ)) := by
    have cast := congrArg (fun a : ℕ => (a:ℝ)) eq
    push_cast at cast
    simpa only [s] using cast
  have minus : (∏ p∈s, ((p-1:ℕ):ℝ)) = ∏ p∈s, ((p:ℝ)-1) := by
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (show 1≤p by have := prime p hp; omega),Nat.cast_one]
  rw [minus] at id
  calc
    _ = ∏ p∈s, (p:ℝ)/((p:ℝ)-1) := by
      rw [prod_div_distrib, div_eq_div_iff φ.ne' prodp.ne']; linarith
    _ ≤ (s.card:ℝ)+1 := distinctProduct s prime
    _ ≤ _ := by exact_mod_cast primeCount n hn

end TotientLoss
#print axioms TotientLoss.ratio
