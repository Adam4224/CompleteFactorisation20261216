module

public import PublicComplete

@[expose] public section

/-! Astra 6.2. A binary dot product on the retained signed rows gives
the exact natural-number multiplicity parity required by reconstruction. -/
noncomputable section
namespace SelectedColumnParity
open Finset
open scoped Classical BigOperators
variable {R I : Type*}

def exponent (S : Finset R) (e : R→I→ℤ) (i : I) := ∑k∈S,e k i

def row (I₀ : Finset I) (weight : I→ℕ) (e : I→ℤ) : ZMod 2 :=
  ∑i∈I₀,(weight i:ZMod 2)*(e i:ZMod 2)

theorem absBit (h : ℤ) : (h.natAbs:ZMod 2)=(h:ZMod 2) := by
  rcases h with n|n
  · simp
  · change ((n+1:ℕ):ZMod 2)=(-((n+1:ℕ):ℤ):ZMod 2)
    rw [Int.cast_natCast]
    exact (ZMod.neg_eq_self_mod_two _).symm

theorem dot (S : Finset R) (I₀ : Finset I) (weight : I→ℕ) (e : R→I→ℤ) :
    (∑k∈S,row I₀ weight (e k))=
       ((∑i∈I₀,weight i*(exponent S e i).natAbs:ℕ):ZMod 2) := by
  unfold row
  rw [sum_comm]
  simp only [←mul_sum,Nat.cast_sum,Nat.cast_mul,absBit,exponent,Int.cast_sum]

theorem even (S : Finset R) (I₀ : Finset I) (weight : I→ℕ) (e : R→I→ℤ)
    (zero : (∑k∈S,row I₀ weight (e k))=0) :
    Even (∑i∈I₀,weight i*(exponent S e i).natAbs) := by
  rw [dot] at zero
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp zero)

theorem rational (S : Finset R) (e : R→ℤ) (zero : (∑k∈S,(e k:ZMod 2))=0) :
    Even (∑k∈S,e k) := by
  rw [←Int.cast_sum] at zero
  exact even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp zero)

theorem verify {C : Type*} (S : Finset R) (columns : Finset C) (value : R→C→ZMod 2)
    (zero : ∀c∈columns,∑k∈S,value k c=0)
    (outside : ∀c∉columns,∀k∈S,value k c=0) (c : C) :
    ∑k∈S,value k c=0 := by
  by_cases present : c∈columns
  · exact zero c present
  · exact sum_eq_zero (outside c present)

end SelectedColumnParity
#print axioms SelectedColumnParity.even
#print axioms SelectedColumnParity.rational
