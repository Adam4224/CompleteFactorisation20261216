module

public import BitYArithmeticCarry

@[expose] public section

/-!
The second operand determines the common part scanned by addition.
Retaining the first operand's bit potential gives a rectangular bound
when the additions are composed in shift-and-add multiplication.
-/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

theorem add_body (ρ : T) (m n : ℕ) :
    ∃ c, Counted addBody (Frame addBody ρ m n) (num (m+n)) c ∧
      c + 15*weight (m+n) ≤ 15*weight m + 64*n.size + 11 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hm : m = 0
    · subst m
      rw [Nat.zero_add,weight_zero]
      refine ⟨_,.no (zero first) second,?_⟩
      have := weight_le n
      omega
    have mp : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hn : n = 0
    · subst n
      rw [Nat.add_zero]
      refine ⟨_,positive first mp (.no (zero second) first),?_⟩
      omega
    have np : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨c,ec,hc⟩ := ih (n/2) (by omega) (m/2)
    have sum : Counted (.app .self (.mk (.snd (.fst .arg)) (.snd (.snd .arg))))
        (Frame addBody ρ m n) (num (m/2+n/2)) (2+(4+4+1)+c+1) :=
      .app (.snd .env) (.mk (half first) (half second)) ec
    rw [half_size np,weight_step mp]
    by_cases a : m%2 = 1
    · by_cases b : n%2 = 1
      · rw [show m+n=2*(m/2+n/2+1) by omega,num_even _ (by omega),weight_even]
        obtain ⟨d,ed,hd⟩ := succ_amortized (Frame addBody ρ m n) (m/2+n/2)
        refine ⟨_,positive first mp (positive second np (.yes (odd first a)
          (.yes (odd second b) (.mk .literal (.app .lam sum ed))))),?_⟩
        omega
      · rw [show m+n=2*(m/2+n/2)+1 by omega,num_odd,weight_odd]
        refine ⟨_,positive first mp (positive second np (.yes (odd first a)
          (.no (even second b) (.mk .literal sum)))),?_⟩
        omega
    · rw [num_pos (by omega : 0<m+n),weight_step (by omega : 0<m+n),
        show (m+n)/2=m/2+n/2 by omega,show (m+n)%2=n%2 by omega]
      refine ⟨_,positive first mp (positive second np
        (.no (even first a) (.mk (low second) sum))),?_⟩
      omega

variable {x y ρ : T} {m n p q : ℕ}

theorem add_amortized (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    ∃ c, Counted (.app (.app addCode x) y) ρ (num (m+n)) c ∧
      c + 15*weight (m+n) ≤ p + q + 15*weight m + 64*n.size + 24 := by
  obtain ⟨c,ec,hc⟩ := add_body _ m n
  refine ⟨_,.app (.app .lam a .lam) b (.app .lam (.mk
    (.fst (.snd (.snd .env))) (.fst .env)) ec),?_⟩
  omega

theorem add_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (.app (.app addCode x) y) ρ (num (m+n)) (p + q + 15*m.size + 64*n.size + 24) := by
  obtain ⟨c,ec,hc⟩ := add_amortized a b
  have := weight_le m
  exact ⟨c,by omega,ec⟩

theorem mul_body (ρ : T) (m n : ℕ) :
    ∃ c, Counted mulBody (Frame mulBody ρ m n) (num (m*n)) c ∧
      c + 15*weight (m*n) ≤ m.size*(64*n.size+60)+9 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      rw [Nat.zero_mul,num_zero,weight_zero]
      exact ⟨_,.no (zero first) .literal,by omega⟩
    have mp : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hn : n = 0
    · subst n
      rw [Nat.mul_zero,num_zero,weight_zero]
      exact ⟨_,positive first mp (.no (zero second) .literal),by omega⟩
    have np : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨c,ec,hc⟩ := ih (m/2) (by omega)
    have h : Counted (.app .self (.mk (.snd (.fst .arg)) (.snd .arg)))
        (Frame mulBody ρ m n) (num ((m/2)*n)) (2+(4+3+1)+c+1) :=
      .app (.snd .env) (.mk (half first) second) ec
    obtain ⟨d,hd,ed⟩ := double_counted h
    rw [half_size mp,add_mul,one_mul]
    by_cases b : m%2 = 1
    · have eq : m*n=2*((m/2)*n)+n := by
        rw [←Nat.mul_assoc,←Nat.succ_mul,show (2*(m/2)).succ=m by omega]
      rw [eq]
      obtain ⟨e,ee,he⟩ := add_amortized ed second
      rw [weight_even] at he
      refine ⟨_,positive first mp (positive second np (.yes (odd first b) ee)),?_⟩
      omega
    · have eq : m*n=2*((m/2)*n) := by rw [←Nat.mul_assoc,show 2*(m/2)=m by omega]
      rw [eq,weight_even]
      refine ⟨_,positive first mp (positive second np (.no (even first b) ed)),?_⟩
      omega

theorem mul_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (.app (.app mulCode x) y) ρ (num (m*n)) (p + q + m.size*(64*n.size+60)+22) := by
  have h (cap : T) : Within mulBody (Frame mulBody cap m n) (num (m*n))
      (m.size*(64*n.size+60)+9) := by
    obtain ⟨c,e,hc⟩ := mul_body cap m n
    exact ⟨c,by omega,e⟩
  rw [show p+q+m.size*(64*n.size+60)+22 = p+q+(m.size*(64*n.size+60)+9)+13 by omega]
  exact binary_counted h a b

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.mul_counted
