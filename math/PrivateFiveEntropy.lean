module

public import PrivateWindowOrderedCharge

@[expose] public section

noncomputable section
namespace PrivateFiveEntropy
open Finset MainRoutedSchedule PrivateWindowPopulations
open PrivateWindowMinimum PrivateWindowEntropy PrivateWindowOrderedCharge
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
abbrev At (N : ℕ) (j : Fin 5) := Band (centre N j) (radius N j)
abbrev Row {N : ℕ} (b : Bin N→ℕ) (j : Fin 5) :=
  Buckets (fun s : At N j => s.val) (fun s => b ⟨j,s⟩)
    (MainRoutedSchedule.count N j) (MainRoutedSchedule.count N j*centre N j)
def localCount {N : ℕ} (b : Bin N→ℕ) (j : Fin 5) :=
  PrivateWindowEntropy.count (fun s : At N j => s.val) (fun s => b ⟨j,s⟩)
    (MainRoutedSchedule.count N j) (MainRoutedSchedule.count N j*centre N j)

private theorem slice {N : ℕ} (v : Bin N→ℕ) (j : Fin 5) :
    (∑ i ∈ univ.filter (fun i : Bin N => i.1=j),v i) = ∑ t : At N j,v ⟨j,t⟩ := by
  rw [sum_filter,←univ_sigma_univ,sum_sigma]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp only [if_pos rfl,ite_true]
  · intro x _ ne
    simp only [if_neg ne,sum_const_zero]

private def rowEquiv {N : ℕ} (b : Bin N→ℕ) : Profiles b ≃ ((j : Fin 5)→Row b j) where
  toFun h j := ⟨fun t => h.val ⟨j,t⟩, by
    have v := h.property j
    rwa [slice,slice] at v⟩
  invFun g := ⟨fun t => (g t.1).val t.2,by
    intro j
    rw [slice,slice]
    exact (g j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem factorize {N : ℕ} (b : Bin N→ℕ) : choices b = ∏ j,localCount b j := by
  let w (j : Fin 5) (v : Row b j) := ∏ t : At N j, (b ⟨j,t⟩).choose (v.val t).val
  have expand : (∏ j,localCount b j) = ∑ g : (j : Fin 5)→Row b j, ∏ j,w j (g j) := by
    change (∏ j,∑ v : Row b j, w j v)=_
    rw [prod_univ_sum,Fintype.piFinset_univ]
  rw [expand]
  apply sum_equiv (rowEquiv b) (fun _ => iff_of_true (mem_univ _) (mem_univ _))
  intro h _
  rw [←univ_sigma_univ,prod_sigma]
  rfl

theorem finiteCharge {N : ℕ} (b : Bin N→ℕ) (C : Fin 5→ℕ)
    (width : ∀ j,radius N j≤centre N j)
    (room : ∀ i : Bin N,MainRoutedSchedule.count N i.1≤b i)
    (price : ∀ i : Bin N,2^(expn i) ≤ C i.1*(b i+1-MainRoutedSchedule.count N i.1)) :
    (∏ j, (2*radius N j+1)^(MainRoutedSchedule.count N j)*2^(MainRoutedSchedule.count N j*centre N j)) ≤
      (∏ j,(2*MainRoutedSchedule.count N j*radius N j+1)*
        ((MainRoutedSchedule.count N j).factorial*(C j)^(MainRoutedSchedule.count N j))) * choices b := by
  have row (j : Fin 5) := originalWindow (width j) (MainRoutedSchedule.count N j) (C j)
    (fun t => b ⟨j,t⟩) (fun t => room ⟨j,t⟩) (fun t => price ⟨j,t⟩)
  have combined := prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun j _ => row j)
  rw [factorize]
  simpa only [prod_mul_distrib,localCount] using combined

end PrivateFiveEntropy
#print axioms PrivateFiveEntropy.finiteCharge
