module

public import BitYTrieRules

@[expose] public section

/-! Full application costs for the curried coding rules. Subexpressions
are each charged once. Proof arguments below are the erased constant. -/
namespace BitYTrie
open BitXCode BitXHeap.Tree

theorem frame_counted (n : ℕ) (x : T) {ρ : T}
    (h : ((fun t : T => T.right (T.right t))^[n] ρ).left = x) :
    Counted (index n) ρ x (2*n+2) := by
  have e : Counted ((fun t : T => T.snd (T.snd t))^[n] T.env) ρ
      ((fun t : T => T.right (T.right t))^[n] ρ) (2*n+1) := by
    clear h
    induction n with
    | zero => exact .env
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        show 2*(n+1)+1 = 2*n+1+1+1 by omega]
      exact .snd (.snd ih)
  subst x
  cases n <;> exact .fst e

variable {ρ a j d x v : T} {i p q r : ℕ}

theorem array_getElem?_counted (ha : Counted a ρ x p) (hi : Counted j ρ (num i) q) :
    Counted (.app (.app getCode a) j) ρ (read x.right i) (p+q+22*i.size+31) := by
  rw [show p+q+22*i.size+31 = (1+p+1+1)+q+(1+(4+2+1)+(22*i.size+18)+1)+1 by omega]
  exact .app (.app .lam ha .lam) hi
    (.app .lam (.mk (frame_counted 1 x rfl) (.fst .env)) (get_counted x i _))

theorem array_getElem_counted (ha : Counted a ρ x p) (hi : Counted j ρ (num i) q) :
    Counted (.app (.app (.app getElemCode a) j) (.literal .nil))
      ρ (read x.right i).left (p+q+22*i.size+39) := by
  rw [show p+q+22*i.size+39 =
    ((1+p+1+1)+q+1+1)+1+(1+(6+4+1)+(22*i.size+18)+1+1)+1 by omega]
  exact .app (.app (.app .lam ha .lam) hi .lam) .literal
    (.fst (.app .lam (.mk (frame_counted 2 x rfl) (frame_counted 1 (num i) rfl))
      (get_counted x i _)))

theorem array_set_counted (ha : Counted a ρ x p) (hi : Counted j ρ (num i) q)
    (hv : Counted d ρ v r) :
    Counted (.app (.app (.app (.app setCode a) j) d) (.literal .nil))
      ρ (set x i v) (p+q+r+41*i.size+68) := by
  rw [show p+q+r+41*i.size+68 =
    (((1+p+1+1)+q+1+1)+r+1+1)+1+(1+(8+(6+4+1)+1)+(41*i.size+37)+1)+1 by omega]
  exact .app (.app (.app (.app .lam ha .lam) hi .lam) hv .lam) .literal
    (.app .lam (.mk (frame_counted 3 x rfl)
      (.mk (frame_counted 2 (num i) rfl) (frame_counted 1 v rfl))) (set_counted x i v _))

theorem array_push_counted (ha : Counted a ρ x p) (hv : Counted d ρ v r)
    (len : x.left = num i) :
    ∃ c ≤ p+r+56*i.size+55,
      Counted (.app (.app pushCode a) d) ρ (push x i v) c := by
  obtain ⟨c,hc,ec⟩ := push_counted x i v _ len
  refine ⟨_,?_,.app (.app .lam ha .lam) hv
    (.app .lam (.mk (frame_counted 1 x rfl) (.fst .env)) ec)⟩
  omega

end BitYTrie

set_option linter.hashCommand false in
#print axioms BitYTrie.array_set_counted
set_option linter.hashCommand false in
#print axioms BitYTrie.array_push_counted
