module

public import BitYTrieGenerate

@[expose] public section

/-! A replicated array stores one shared element code at every key.
The cost accounts for every written path and every callback. -/
namespace BitYTrie
open BitXCode BitXHeap.Tree
universe u
variable {α : Type u} {R : Rel α} {n : ℕ}

def replicateBody : T := .app (.app arrayOfFnCode (index 1)) (.lam (index 1))
def replicateCode : T := .lam (.lam replicateBody)

theorem array_const (n : ℕ) (v : α) :
    Array.ofFn (fun _ : Fin n => v) = Array.replicate n v := by
  apply Array.ext
  · simp
  · intro i hi hj
    simp

theorem replicate_counted {a : α} {x : T} (hx : R a x) (n : ℕ) (b z : T) :
    ∃ y c, Counted replicateBody (.pair x (.pair b (.pair (num n) z))) y c ∧
      RA R (Array.replicate n a) y ∧ c ≤ n*(71*n.size+108)+39 := by
  let ρ := T.pair x (.pair b (.pair (num n) z))
  have hf : Tabulated R (fun _ : Fin n => a) (.pair (index 1) ρ) (fun _ => 4) :=
    fun i => ⟨x,index 1,ρ,4,rfl,frame_counted 1 x rfl,hx,le_rfl⟩
  obtain ⟨y,c,e,h,price⟩ := array_ofFn_counted hf
    (frame_counted 1 (num n) (ρ := ρ) rfl) .lam
  rw [array_const] at h
  refine ⟨y,c,e,h,?_⟩
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at price
  rw [show n*(71*n.size+108) = n*4+n*(71*n.size+104) by ring]
  omega

theorem array_replicate (R : Rel α) (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow R (fun _ => RA R)))
      (@Array.replicate α) replicateCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro a x hx
  obtain ⟨y,c,e,h,_⟩ := replicate_counted hx n _ _
  exact ⟨y,e.value,h⟩

end BitYTrie

set_option linter.hashCommand false in
#print axioms BitYTrie.array_ofFn_counted
set_option linter.hashCommand false in
#print axioms BitYTrie.replicate_counted
