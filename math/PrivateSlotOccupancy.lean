module

public import PrivateWindowMinimum
public import PrivateBalancedOffsets
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Astra 6.2. Counting ordered slot assignments with a given octave
occupancy, with the factorial division made explicit. -/
noncomputable section
namespace PrivateSlotOccupancy
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def occupancy {k : ℕ} (f : Fin k→ι) (i : ι) := Fintype.card {x : Fin k // f x=i}
abbrev Assign (k : ℕ) (h : ι→ℕ) := {f : Fin k→ι // occupancy f=h}
abbrev Seats (h : ι→ℕ) := Σ i, Fin (h i)
private def number {k : ℕ} {h : ι→ℕ} (f : Assign k h) : Fin k ≃ Seats h :=
  (Equiv.sigmaFiberEquiv f.val).symm.trans (Equiv.sigmaCongrRight (fun i =>
    Fintype.equivFinOfCardEq (congrFun f.property i)))
private def encode {k : ℕ} {h : ι→ℕ} (x : Assign k h × ((i : ι) → Equiv.Perm (Fin (h i)))) :
    Fin k ≃ Seats h :=
  (number x.1).trans (Equiv.sigmaCongrRight x.2)

private theorem encode_inj {k : ℕ} {h : ι→ℕ} : Function.Injective (encode (k:=k) (h:=h)) := by
  rintro ⟨f,a⟩ ⟨g,b⟩ e
  have fg : f=g := by
    apply Subtype.ext
    funext t
    exact congrArg (fun u : Fin k ≃ Seats h => (u t).1) e
  subst g
  apply congrArg (fun v => (f,v))
  funext i
  apply Equiv.ext
  intro v
  let z : Seats h := ⟨i,v⟩
  obtain ⟨t,ht⟩ := (number f).surjective z
  have atT := congrArg (fun u : Fin k ≃ Seats h => u t) e
  change (Equiv.sigmaCongrRight a) (number f t) = (Equiv.sigmaCongrRight b) (number f t) at atT
  rw [ht] at atT
  exact Sigma.mk.inj_iff.mp atT |>.2 |> eq_of_heq

theorem factorialBound (k : ℕ) (h : ι→ℕ) :
    Fintype.card (Assign k h) * (∏ i, (h i).factorial) ≤ k.factorial := by
  by_cases ne : Nonempty (Assign k h)
  · have a := Fintype.card_le_of_injective (encode (k:=k) (h:=h)) encode_inj
    simpa only [Fintype.card_prod,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin,
      Fintype.card_equiv (number ne.some)] using a
  · haveI : IsEmpty (Assign k h) := not_nonempty_iff.mp ne
    simp

theorem weighted (k : ℕ) (h b low : ι→ℕ) (available : ∀ i,low i ≤ b i+1-h i) :
    Fintype.card (Assign k h) * (∏ i, (low i)^(h i)) ≤
      k.factorial * ∏ i,(b i).choose (h i) := by
  have down (i : ι) : (low i)^(h i) ≤ (h i).factorial*(b i).choose (h i) := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (available i) (h i)).trans (Nat.pow_sub_le_descFactorial _ _)
  calc
    _ ≤ Fintype.card (Assign k h) * ∏ i,(h i).factorial*(b i).choose (h i) :=
      Nat.mul_le_mul_left _ (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => down i))
    _ = (Fintype.card (Assign k h) * ∏ i,(h i).factorial) * ∏ i,(b i).choose (h i) := by
      rw [prod_mul_distrib,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (factorialBound k h)

end PrivateSlotOccupancy
#print axioms PrivateSlotOccupancy.weighted
