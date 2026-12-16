module

public import BitYArithmeticAdd
public import BitYArithmeticDiv
public import BitXCodeNatSize
public import BitXCodeNatEuclid
public import BitXCodeJacobiOdd

@[expose] public section

/-!
The size loop makes one binary increment per cell. In Euclid's algorithm
a possible initial swap is accounted for separately, after which each
nonterminal edge strictly decreases the sum of the two bit lengths.
-/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

theorem size_body (ρ : T) (n : ℕ) :
    ∃ c, Counted sizeBody (.pair (num n) (.pair sizeBody ρ)) (num n.size) c ∧
      c + 15*weight n.size ≤ 38*n.size + 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rw [Nat.size_zero,num_zero]
      exact ⟨_,.no (.fst .env) .literal,by decide⟩
    have pos := Nat.pos_of_ne_zero h
    obtain ⟨c,ec,hc⟩ := ih (n/2) (by omega)
    obtain ⟨d,ed,hd⟩ := succ_amortized (.pair (num n) (.pair sizeBody ρ)) (n/2).size
    rw [half_size pos]
    refine ⟨_,positive (.fst .env) pos (.app .lam
      (.app (.snd .env) (half (.fst .env)) ec) ed),?_⟩
    omega

theorem size_counted {x ρ : T} {n p : ℕ} (a : Counted x ρ (num n) p) :
    Within (.app sizeCode x) ρ (num n.size) (p+38*n.size+6) := by
  obtain ⟨c,ec,hc⟩ := size_body ρ n
  exact ⟨_,by omega,.app .lam a ec⟩

def depth (m n : ℕ) := m.size + n.size + if n < m then 1 else 0

theorem depth_bound (m n : ℕ) : depth m n ≤ m.size+n.size+1 := by
  unfold depth
  split <;> omega

theorem depth_drop {m : ℕ} (n : ℕ) (pos : 0 < m) : depth (n%m) m < depth m n := by
  have r := Nat.mod_lt n pos
  unfold depth
  rw [ite_eq_right (Nat.not_lt_of_ge r.le)]
  rcases lt_trichotomy n m with h | h | h
  · rw [ite_eq_left h,Nat.mod_eq_of_lt h]
    omega
  · subst n
    rw [Nat.mod_self,Nat.size_zero]
    have := Nat.size_pos.mpr pos
    omega
  · have := Jacobi.swap_width pos h
    omega

theorem divCost_le {m d w v : ℕ} (a : m.size ≤ w) (b : d.size ≤ v) :
    divCost m d ≤ w*(159*v+192) :=
  Nat.mul_le_mul a (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((min_le_right _ _).trans b)) _)

def gcdStepCost (w : ℕ) := w*(159*w+192)+48

theorem gcd_body (ρ : T) (m n w : ℕ) (a : m.size ≤ w) (b : n.size ≤ w) :
    Within gcdBody (Frame gcdBody ρ m n) (num (Nat.gcd m n)) (depth m n * gcdStepCost w + 7) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      rw [Nat.gcd_zero_left]
      exact ⟨_,by omega,.no (zero first) second⟩
    have mp := Nat.pos_of_ne_zero hm
    have r := Nat.mod_lt n mp
    obtain ⟨c,hc,ec⟩ := ih (n%m) r m ((Nat.size_le_size r.le).trans a) a
    obtain ⟨d,hd,ed⟩ := mod_counted (second (body := gcdBody) (ρ := ρ) (m := m) (n := n)) first
    rw [Nat.gcd_rec m n]
    refine ⟨_,?_,positive first mp (.app (.snd .env) (.mk ed first) ec)⟩
    have total := Nat.mul_le_mul_right (gcdStepCost w) (depth_drop n mp)
    rw [Nat.succ_mul] at total
    have step : divCost n m + 48 ≤ gcdStepCost w := Nat.add_le_add_right (divCost_le b a) _
    omega

def gcdCost (m n : ℕ) := (m.size+n.size+1) * gcdStepCost (max m.size n.size) + 20

theorem gcd_counted {x y ρ : T} {m n p q : ℕ} (a : Counted x ρ (num m) p)
    (b : Counted y ρ (num n) q) :
    Within (.app (.app gcdCode x) y) ρ (num (Nat.gcd m n)) (p+q+gcdCost m n) := by
  obtain ⟨c,hc,ec⟩ := binary_counted (fun cap => gcd_body cap m n (max m.size n.size)
    (le_max_left _ _) (le_max_right _ _)) a b
  have := Nat.mul_le_mul_right (gcdStepCost (max m.size n.size)) (depth_bound m n)
  unfold gcdCost
  exact ⟨c,by omega,ec⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.size_counted
set_option linter.hashCommand false in
#print axioms BitYArithmetic.gcd_counted
