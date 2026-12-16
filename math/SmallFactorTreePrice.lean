module

public import MainInternalFreshTape
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Factors
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

/-! Astra 6.2. Node accounting for a proper-divisor factor tree and
finite branch counting with a history-dependent pair of child calls. -/
noncomputable section
namespace SmallFactorTreePrice
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1900000

def charge (a : ℕ) : ℕ := 2*a.primeFactorsList.length-1

theorem lengthPositive {a : ℕ} (ha : 1<a) : 0<a.primeFactorsList.length := by
  by_contra! zero
  have eq : a.primeFactorsList=[] := List.length_eq_zero_iff.mp (by omega)
  have prod := Nat.prod_primeFactorsList (by omega : a≠0)
  rw [eq,List.prod_nil] at prod
  omega

theorem chargePositive {a : ℕ} (ha : 1<a) : 0<charge a := by
  have := lengthPositive ha
  unfold charge
  omega

theorem chargeProduct {a b : ℕ} (ha : 1<a) (hb : 1<b) :
    charge a+charge b+1=charge (a*b) := by
  have lengths := (Nat.perm_primeFactorsList_mul (by omega : a≠0) (by omega : b≠0)).length_eq
  rw [List.length_append] at lengths
  have := lengthPositive ha
  have := lengthPositive hb
  simp only [charge,lengths]
  omega

theorem chargeBits {a : ℕ} (ha : 0<a) : charge a≤2*a.size := by
  have d := List.pow_card_le_prod a.primeFactorsList 2 (fun _ h=> (Nat.prime_of_mem_primeFactorsList h).two_le)
  rw [Nat.prod_primeFactorsList ha.ne'] at d
  have t := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (d.trans_lt (Nat.lt_size_self a))
  unfold charge
  omega

def count {T : Type*} [Fintype T] (P : T→Prop) : ℕ := (univ.filter P).card

theorem prodOr {U V : Type*} [Fintype U] [Fintype V]
    (p : U→Prop) (q : V→Prop) (s a b : ℕ)
    (ha : s*count p≤a*Fintype.card U) (hb : s*count q≤b*Fintype.card V) :
    s*count (fun t : U×V => p t.1 ∨ q t.2)≤(a+b)*Fintype.card (U×V) := by
  classical
  letI : DecidablePred (fun t : U×V => p t.1 ∨ q t.2) := fun _ => Classical.propDecidable _
  let left := (univ.filter p) ×ˢ (univ : Finset V)
  let right := (univ : Finset U) ×ˢ (univ.filter q)
  calc
    _ ≤ s*(left.card+right.card) := by
      apply Nat.mul_le_mul_left
      apply le_trans (b := (left∪right).card) ?_ (card_union_le _ _)
      unfold count
      apply Finset.card_le_card
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with hl|hr
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,hl⟩,mem_univ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨mem_univ _,Finset.mem_filter.mpr ⟨mem_univ _,hr⟩⟩)
    _ = (s*count p)*Fintype.card V+(s*count q)*Fintype.card U := by
      simp only [left,right,card_product,card_univ,count]
      ring
    _ ≤ a*Fintype.card U*Fintype.card V+b*Fintype.card V*Fintype.card U :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
    _ = _ := by rw [Fintype.card_prod]; ring

theorem terminalDebit {U V : Type*} [Fintype U] [Fintype V]
    (fail : U→V→Prop) (bad : U→Prop) (s c : ℕ)
    (one : s*count bad≤Fintype.card U)
    (each : ∀u,s*count (fail u)≤(c+(if bad u then s else 0))*Fintype.card V) :
    s*count (fun t : U×V => fail t.1 t.2)≤(c+1)*Fintype.card (U×V) := by
  classical
  have price := Finset.sum_le_sum (s:=(univ : Finset U)) (fun u _ => each u)
  have sumI : (∑u : U,if bad u then s else 0)=count bad*s := by
    rw [←sum_filter]; simp [count]
  have eq : count (fun t : U×V => fail t.1 t.2)=∑u : U,count (fail u) :=
    MainInternalChildLoop.cardByFibre fail
  rw [eq,mul_sum,Fintype.card_prod]
  refine price.trans ?_
  rw [←Finset.sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sumI]
  have h := Nat.add_le_add_left (show count bad*s≤Fintype.card U by simpa only [Nat.mul_comm] using one) (Fintype.card U*c)
  calc
    _ ≤ (Fintype.card U*c+Fintype.card U)*Fintype.card V := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end SmallFactorTreePrice
#print axioms SmallFactorTreePrice.terminalDebit
