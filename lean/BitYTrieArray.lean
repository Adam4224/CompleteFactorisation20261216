module

public import BitYTrie

@[expose] public section

/-!
Logical relations for optional finite maps and indexed arrays. The trie
stores an option at every key so that a present nil payload differs from
an absent key. No initialization scan is needed for an empty array.
-/
namespace BitYTrie
open BitXCode BitXHeap.Tree
universe u
variable {α : Type u} {R : Rel α}

def RMap (R : Rel α) : Rel (ℕ → Option α) :=
  fun f t => ∀ i, RO R (f i) (read t i)

theorem map_empty (R : Rel α) : RMap R (fun _ => none) .nil :=
  fun i => read_nil i

theorem map_update {f : ℕ → Option α} {t v : T} {a : Option α}
    (hf : RMap R f t) (i : ℕ) (ha : RO R a v) :
    RMap R (Function.update f i a) (write t i v) := by
  intro j
  rw [read_write]
  by_cases h : j = i
  · subst j
    rw [Function.update_self,ite_eq_left rfl]
    exact ha
  · rw [Function.update_of_ne h,ite_eq_right h]
    exact hf j

theorem map_lookup (R : Rel α) (ρ : T) :
    Realizes (Arrow (RMap R) (fun _ => Arrow RN (fun _ => RO R)))
      (fun f i => f i) (.lam (.lam (.app (.lam readBody) (.mk (index 1) .arg)))) ρ := by
  apply Realizes.lam
  intro f t hf
  apply Realizes.lam
  rintro i _ rfl
  exact ⟨_,.app .lam (.mk (lookup_frame 1 t rfl) .arg)
    (read_body t (key i) _).value,hf i⟩

theorem map_store (R : Rel α) (ρ : T) :
    Realizes (Arrow (RMap R) (fun _ => Arrow RN (fun _ => Arrow (RO R) (fun _ => RMap R))))
      (fun f i a => Function.update f i a) (.lam (.lam (.lam
        (.app (.lam writeBody) (.mk (index 2) (.mk (index 1) .arg)))))) ρ := by
  apply Realizes.lam
  intro f t hf
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro a v ha
  exact ⟨_,.app .lam (.mk (lookup_frame 2 t rfl) (.mk (lookup_frame 1 (num i) rfl) .arg))
    (write_body t (key i) v _).value,map_update hf i ha⟩

def RA (R : Rel α) : Rel (Array α) :=
  fun a x => ∃ t, x = .pair (num a.size) t ∧ RMap R (fun i => a[i]?) t

def empty : T := .pair .nil .nil
def set (x : T) (i : ℕ) (v : T) : T :=
  .pair x.left (write x.right i (.pair v .nil))
def push (x : T) (n : ℕ) (v : T) : T :=
  .pair (num (n+1)) (write x.right n (.pair v .nil))

theorem ra_empty (R : Rel α) : RA R #[] empty :=
  ⟨.nil,rfl,map_empty R⟩

variable {a : Array α} {x v : T} {i : ℕ} {b : α}

theorem RA.size (ha : RA R a x) : x.left = num a.size := by
  obtain ⟨t,rfl,_⟩ := ha
  rfl

theorem RA.get? (ha : RA R a x) (i : ℕ) : RO R a[i]? (read x.right i) := by
  obtain ⟨t,rfl,h⟩ := ha
  exact h i

theorem RA.get (ha : RA R a x) (hi : i < a.size) :
    R a[i] (read x.right i).left := by
  have h := ha.get? i
  rw [Array.getElem?_eq_getElem hi] at h
  obtain ⟨y,he,hy⟩ := h
  rw [he]
  exact hy

theorem RA.set (ha : RA R a x) (hi : i < a.size) (hb : R b v) :
    RA R (a.set i b hi) (BitYTrie.set x i v) := by
  refine ⟨_,congrArg (fun n => T.pair n (write x.right i (.pair v .nil)))
    (ha.size.trans (by rw [Array.size_set])),?_⟩
  intro j
  dsimp only
  rw [Array.getElem?_set hi,read_write]
  by_cases h : i = j
  · rw [ite_eq_left h,ite_eq_left h.symm]
    exact ⟨v,rfl,hb⟩
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    exact ha.get? j

theorem RA.push (ha : RA R a x) (hb : R b v) :
    RA R (a.push b) (BitYTrie.push x a.size v) := by
  refine ⟨write x.right a.size (.pair v .nil),?_,?_⟩
  · rw [Array.size_push]
    rfl
  · intro j
    dsimp only
    rw [Array.getElem?_push,read_write]
    split
    · exact ⟨v,rfl,hb⟩
    · exact ha.get? j

end BitYTrie
