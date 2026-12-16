module

public import BitYTrieScan
public import BitXCodeNatMul
public import BitXCodeNatDiv

@[expose] public section

/-! Visit counts for the actual binary routines. The number of set bits
will serve as a potential for both carry and borrow chains. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

abbrev Within (e ρ y : T) (bound : ℕ) := ∃ c ≤ bound, Counted e ρ y c

variable {x y ρ body v : T} {m n p q r : ℕ}

theorem binary_counted
    (h : ∀ cap, Within body (Frame body cap m n) v r)
    (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (.app (.app (binary body) x) y) ρ v (p+q+r+13) := by
  obtain ⟨c,hc,ec⟩ := h _
  refine ⟨_,?_,.app (.app .lam a .lam) b (.app .lam (.mk
    (.fst (.snd (.snd .env))) (.fst .env)) ec)⟩
  omega

theorem first : Counted (.fst .arg) (Frame body ρ m n) (num m) 3 := .fst (.fst .env)
theorem second : Counted (.snd .arg) (Frame body ρ m n) (num n) 3 := .snd (.fst .env)

theorem half (a : Counted x ρ (num m) p) :
    Counted (.snd x) ρ (num (m/2)) (p+1) := by
  by_cases h : m = 0
  · subst m
    rw [num_zero] at a
    exact .snd a
  rw [num_pos (by omega : 0<m)] at a
  exact .snd a

theorem low (a : Counted x ρ (num m) p) :
    Counted (.fst x) ρ (.bit (decide (m%2=1))) (p+1) := by
  by_cases h : m = 0
  · subst m
    rw [num_zero] at a
    exact .fst a
  rw [num_pos (by omega : 0<m)] at a
  exact .fst a

theorem even (a : Counted x ρ (num m) p) (h : m%2 ≠ 1) :
    Counted (.fst x) ρ .nil (p+1) := by
  have e := low a
  rw [decide_eq_false h] at e
  exact e

theorem odd (a : Counted x ρ (num m) p) (h : m%2 = 1) :
    Counted (.fst x) ρ (.pair .nil .nil) (p+1) := by
  have e := low a
  rw [decide_eq_true h] at e
  exact e

theorem zero (a : Counted x ρ (num 0) p) : Counted x ρ .nil p := by rwa [num_zero] at a

theorem positive {no yes : T} (a : Counted x ρ (num m) p) (h : 0 < m)
    (ok : Counted yes ρ v q) : Counted (.branch x no yes) ρ v (p+q+1) := by
  rw [num_pos h] at a
  exact .yes a ok

theorem half_size {n : ℕ} (h : 0 < n) : n.size = (n/2).size+1 := by
  by_cases b : n%2=1
  · have eq : Nat.bit true (n/2) = n := by rw [Nat.bit_true]; dsimp; omega
    exact (congrArg Nat.size eq).symm.trans (Nat.size_bit (b := true) (n := n/2) (by rw [eq]; omega))
  · have eq : Nat.bit false (n/2) = n := by rw [Nat.bit_false]; dsimp; omega
    exact (congrArg Nat.size eq).symm.trans (Nat.size_bit (b := false) (n := n/2) (by rw [eq]; omega))

def weight (n : ℕ) := (BitYTrie.key n).count true

theorem weight_le (n : ℕ) : weight n ≤ n.size := by
  simpa only [weight,BitYTrie.key_length] using List.count_le_length (a := true) (l := BitYTrie.key n)

@[simp] theorem weight_zero : weight 0 = 0 := rfl

theorem weight_step (h : 0<n) : weight n = weight (n/2)+n%2 := by
  unfold weight BitYTrie.key
  rw [half_size h,BitXHeap.encode]
  by_cases b : n%2=1
  · simp [b]
  · simp [show n%2=0 by omega]

@[simp] theorem weight_even (n : ℕ) : weight (2*n) = weight n := by
  by_cases h : n=0
  · simp [h]
  rw [weight_step (by omega : 0<2*n),show 2*n/2=n by omega,show 2*n%2=0 by omega,Nat.add_zero]

@[simp] theorem weight_odd (n : ℕ) : weight (2*n+1) = weight n+1 := by
  rw [weight_step (by omega : 0<2*n+1),show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]

theorem succ_counted (a : Counted x ρ (num n) p) :
    Within (.app succCode x) ρ (num (n+1)) (p + 15*n.size + 6) := by
  obtain ⟨_,h,e⟩ := BitYTrie.succ_counted ρ n
  exact ⟨_,by omega,.app .lam a e⟩

theorem pred_counted (a : Counted x ρ (num n) p) :
    Within (.app predCode x) ρ (num (n-1)) (p + 15*n.size + 6) := by
  obtain ⟨_,h,e⟩ := BitYTrie.pred_counted ρ n
  exact ⟨_,by omega,.app .lam a e⟩

theorem double_counted (a : Counted x ρ (num n) p) :
    Within (.app doubleCode x) ρ (num (2*n)) (p+9) := by
  by_cases h : n=0
  · subst n
    rw [Nat.mul_zero,num_zero] at *
    refine ⟨_,?_,.app .lam a (.no (.fst .env) .literal)⟩
    omega
  rw [num_even _ (by omega)]
  refine ⟨_,?_,.app .lam a (positive (.fst .env) (by omega) (.mk .literal (.fst .env)))⟩
  omega

end BitYArithmetic
