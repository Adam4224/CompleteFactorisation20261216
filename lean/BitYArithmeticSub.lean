module

public import BitYArithmeticCompare
public import BitYArithmeticCarry

@[expose] public section

/-! Truncated subtraction uses the set-bit potential in the opposite
direction. A run of borrows creates set bits in its output. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

theorem sub_loop (ρ : T) (m n : ℕ) (le : n ≤ m) :
    Within subLoop (Frame subLoop ρ m n) (num (m-n))
      (15*weight (m-n) + 68*n.size + 7) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨_,by omega,.no (zero second) first⟩
    have np := Nat.pos_of_ne_zero hn
    obtain ⟨c,hc,ec⟩ := ih (n/2) (by omega) (m/2) (by omega)
    have high : Counted (.app .self (.mk (.snd (.fst .arg)) (.snd (.snd .arg))))
        (Frame subLoop ρ m n) (num (m/2-n/2)) (2+(4+4+1)+c+1) :=
      .app (.snd .env) (.mk (half first) (half second)) ec
    obtain ⟨d,hd,ed⟩ := double_counted high
    rw [half_size np]
    by_cases a : m%2 = 1
    · by_cases b : n%2 = 1
      · rw [show m-n=2*(m/2-n/2) by omega,weight_even]
        exact ⟨_,by omega,positive second np (.yes (odd first a) (.yes (odd second b) ed))⟩
      · rw [show m-n=2*(m/2-n/2)+1 by omega,num_odd,weight_odd]
        exact ⟨_,by omega,positive second np (.yes (odd first a)
          (.no (even second b) (.mk .literal high)))⟩
    · by_cases b : n%2 = 1
      · rw [show m-n=2*(m/2-n/2)-1 by omega]
        obtain ⟨e,ee,he⟩ := pred_amortized (Frame subLoop ρ m n) (2*(m/2-n/2))
        rw [weight_even] at he
        refine ⟨_,?_,positive second np (.no (even first a)
          (.yes (odd second b) (.app .lam ed ee)))⟩
        omega
      · rw [show m-n=2*(m/2-n/2) by omega,weight_even]
        exact ⟨_,by omega,positive second np (.no (even first a) (.no (even second b) ed))⟩

theorem sub_body (ρ : T) (m n : ℕ) :
    Within subBody (Frame subBody ρ m n) (num (m-n)) (15*m.size + 106*n.size + 55) := by
  obtain ⟨i,hi,lt⟩ := lt_counted (first (body:=subBody) (ρ:=ρ) (m:=m) (n:=n)) second
  by_cases h : m<n
  · rw [decide_eq_true h] at lt
    rw [Nat.sub_eq_zero_of_le h.le,num_zero]
    exact ⟨_,by omega,.yes lt .literal⟩
  · rw [decide_eq_false h] at lt
    obtain ⟨j,hj,ej⟩ := sub_loop (Frame subBody ρ m n) m n (by omega)
    have bound := (weight_le (m-n)).trans (Nat.size_le_size (Nat.sub_le _ _))
    exact ⟨_,by omega,.no lt (.app .lam (.fst .env) ej)⟩

theorem sub_counted {x y ρ : T} {m n p q : ℕ} (a : Counted x ρ (num m) p)
    (b : Counted y ρ (num n) q) :
    Within (.app (.app subCode x) y) ρ (num (m-n)) (p + q + 15*m.size + 106*n.size + 68) := by
  rw [show p + q + 15*m.size + 106*n.size + 68 = p+q+(15*m.size+106*n.size+55)+13 by omega]
  exact binary_counted (fun cap => sub_body cap m n) a b

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.sub_counted
