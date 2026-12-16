module

public import BitYArithmetic

@[expose] public section

/-!
Across many ripple carries, every continued carry clears a one, and
every continued borrow sets a one. The inequalities use natural-number
potentials on opposite sides, avoiding a cost for copying a high suffix.
-/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

theorem succ_amortized (ρ : T) (n : ℕ) :
    ∃ c, Counted succBody (.pair (num n) (.pair succBody ρ)) (num (n+1)) c ∧
      c + 15*weight (n+1) ≤ 15*weight n + 27 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases num_cases n with rfl | ⟨k,pos,rfl⟩ | ⟨k,rfl⟩
    · rw [show num (0+1)=.pair (.bit true) (num 0) from num_odd 0,num_zero]
      exact ⟨_,.no (.fst .env) .literal,by decide⟩
    · rw [num_even k pos,num_odd,weight_even,weight_odd]
      refine ⟨_,.yes (.fst .env) (.no (.fst (.fst .env)) (.mk .literal (.snd (.fst .env)))),?_⟩
      omega
    · obtain ⟨c,ec,hc⟩ := ih k (by omega)
      rw [show 2*k+1+1=2*(k+1) by omega,num_even (k+1) (by omega),num_odd k,
        weight_even,weight_odd]
      refine ⟨_,.yes (.fst .env) (.yes (.fst (.fst .env))
        (.mk .literal (.app (.snd .env) (.snd (.fst .env)) ec))),?_⟩
      omega

theorem pred_amortized (ρ : T) (n : ℕ) :
    ∃ c, Counted predBody (.pair (num n) (.pair predBody ρ)) (num (n-1)) c ∧
      c + 15*weight n ≤ 15*weight (n-1) + 31 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases num_cases n with rfl | ⟨k,pos,rfl⟩ | ⟨k,rfl⟩
    · change ∃ c, Counted predBody (.pair .nil (.pair predBody ρ)) .nil c ∧ _
      exact ⟨_,.no (.fst .env) .literal,by decide⟩
    · obtain ⟨c,ec,hc⟩ := ih k (by omega)
      rw [show 2*k-1=2*(k-1)+1 by omega,num_odd,num_even k pos,weight_odd,weight_even]
      refine ⟨_,.yes (.fst .env) (.no (.fst (.fst .env))
        (.mk .literal (.app (.snd .env) (.snd (.fst .env)) ec))),?_⟩
      omega
    · rw [Nat.add_sub_cancel,num_odd,weight_odd,weight_even]
      by_cases pos : 0 < k
      · rw [num_even k pos,num_pos pos]
        refine ⟨_,.yes (.fst .env) (.yes (.fst (.fst .env))
          (.yes (.snd (.fst .env)) (.mk .literal (.snd (.fst .env))))),?_⟩
        omega
      · have eq : k = 0 := by omega
        subst k
        rw [Nat.mul_zero,num_zero]
        exact ⟨_,.yes (.fst .env) (.yes (.fst (.fst .env))
          (.no (.snd (.fst .env)) .literal)),by decide⟩

end BitYArithmetic
