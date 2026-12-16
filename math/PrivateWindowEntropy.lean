module

public import PrivateSlotOccupancy

@[expose] public section

noncomputable section
namespace PrivateWindowEntropy
open Finset PrivateSlotOccupancy
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1600000

abbrev BalancedWords (s : ι→ℕ) (k E : ℕ) := {f : Fin k→ι // ∑ t, s (f t)=E}
abbrev Buckets (s b : ι→ℕ) (k E : ℕ) :=
  {h : (i : ι)→Fin (b i+1) // (∑ i,(h i).val)=k ∧ (∑ i,(h i).val*s i)=E}
def count (s b : ι→ℕ) (k E : ℕ) :=
  ∑ h : Buckets s b k E, ∏ i,(b i).choose (h.val i).val

theorem partition {k : ℕ} (f : Fin k→ι) (s : ι→ℕ) :
    (∑ i, occupancy f i*s i) = ∑ t, s (f t) := by
  rw [← Finset.sum_fiberwise univ f (fun t => s (f t))]
  apply sum_congr rfl
  intro i _
  calc
    occupancy f i * s i = ∑ _t ∈ univ.filter (fun t => f t=i), s i := by
      simp only [occupancy,Fintype.card_subtype,sum_const,nsmul_eq_mul,Nat.cast_id]
    _ = _ := sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2])

theorem wordBound (s b : ι→ℕ) (k E C : ℕ) (room : ∀ i,k≤b i)
    (price : ∀ i,2^(s i) ≤ C*(b i+1-k)) :
    Fintype.card (BalancedWords s k E) * 2^E ≤
      k.factorial*C^k*count s b k E := by
  have bound (f : Fin k→ι) (i : ι) : occupancy f i≤k := by
    simpa only [occupancy,Fintype.card_fin] using Fintype.card_subtype_le (fun t : Fin k => f t=i)
  let prof (x : BalancedWords s k E) : Buckets s b k E :=
    ⟨fun i => ⟨occupancy x.val i,Nat.lt_succ_of_le ((bound _ i).trans (room i))⟩,
      by simpa using partition x.val (fun _ => 1), (partition x.val s).trans x.property⟩
  let toFiber (x : BalancedWords s k E) : Σ h : Buckets s b k E, Assign k (fun i => (h.val i).val) :=
    ⟨prof x,x.val,rfl⟩
  have injective : Function.Injective toFiber := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Σ h : Buckets s b k E, Assign k (fun i => (h.val i).val) => z.2.val) h)
  have total := Fintype.card_le_of_injective toFiber injective
  rw [Fintype.card_sigma] at total
  have term (v : Buckets s b k E) :
      Fintype.card (Assign k (fun i => (v.val i).val))*2^E ≤
      (k.factorial*C^k)*(∏ i,(b i).choose (v.val i).val) := by
    let h (i : ι) := (v.val i).val
    have hs : (∑ i,h i)=k := v.property.1
    have he : (∑ i,h i*s i)=E := v.property.2
    have per (i : ι) : 2^(h i*s i) ≤ C^(h i)*(b i+1-k)^(h i) := by
      rw [Nat.mul_comm (h i),pow_mul,←mul_pow]
      exact Nat.pow_le_pow_left (price i) _
    have power := prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun i _ => per i)
    rw [prod_pow_eq_pow_sum,he,prod_mul_distrib,prod_pow_eq_pow_sum,hs] at power
    have less (i : ι) : h i≤k := by
      rw [←hs]
      exact single_le_sum (fun t _ => Nat.zero_le (h t)) (mem_univ i)
    have wt := weighted k h b (fun i => b i+1-k)
      (fun i => Nat.sub_le_sub_left (less i) _)
    calc
      _ ≤ Fintype.card (Assign k h)*(C^k*∏ i,(b i+1-k)^(h i)) := Nat.mul_le_mul_left _ power
      _ = C^k*(Fintype.card (Assign k h)*∏ i,(b i+1-k)^(h i)) := by ac_rfl
      _ ≤ C^k*(k.factorial*∏ i,(b i).choose (h i)) := Nat.mul_le_mul_left _ wt
      _ = _ := by dsimp only [h]; ac_rfl
  calc
    _ ≤ (∑ v : Buckets s b k E,Fintype.card (Assign k (fun i => (v.val i).val)))*2^E :=
      Nat.mul_le_mul_right _ total
    _ = _ := sum_mul _ _ _
    _ ≤ _ := sum_le_sum (fun v _ => term v)
    _ = _ := (mul_sum _ _ _).symm

end PrivateWindowEntropy
#print axioms PrivateWindowEntropy.wordBound
