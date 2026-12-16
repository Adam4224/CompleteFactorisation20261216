module

public import BitYArithmeticEuclid

@[expose] public section

/-!
Ordinary powering pays for the full binary output, even when the
exponent is much longer than the base. Modular powering uses only a
bounded intermediate product and charges one level per exponent bit.
-/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

theorem size_mul (m n : ℕ) : (m*n).size ≤ m.size+n.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem size_add (m n : ℕ) : (m+n).size ≤ max m.size n.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have a := Nat.size_le.mp (le_max_left m.size n.size)
  have b := Nat.size_le.mp (le_max_right m.size n.size)
  omega

theorem size_pow (m n : ℕ) : (m^n).size ≤ n*m.size+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (size_mul _ _).trans (by omega)

theorem mul_le {a b w : ℕ} (ha : a ≤ w) (hb : b ≤ w) :
    a*(64*b+60) ≤ w*(64*w+60) := by gcongr

def powStepCost (w : ℕ) := 2*(w*(64*w+60))+77

theorem pow_body (ρ : T) (m n w : ℕ) (width : ∀ i ≤ n, (m^i).size ≤ w) :
    Within powBody (Frame powBody ρ m n) (num (m^n)) (n.size * powStepCost w + 5) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [pow_zero,show num 1=.pair (.bit true) (num 0) from num_odd 0,num_zero]
      exact ⟨_,by omega,.no (zero second) .literal⟩
    have np := Nat.pos_of_ne_zero hn
    obtain ⟨c,hc,ec⟩ := ih (n/2) (by omega) (fun i hi => width i (by omega))
    let frame := T.pair (num (m^(n/2))) (.pair powerStep (Frame powBody ρ m n))
    have base : Counted (.fst (.fst .outer)) frame (num m) 5 :=
      .fst (.fst (.snd (.snd .env)))
    have expo : Counted (.snd (.fst .outer)) frame (num n) 5 :=
      .snd (.fst (.snd (.snd .env)))
    have arg : Counted .arg frame (num (m^(n/2))) 2 := .fst .env
    obtain ⟨d,hd,sq⟩ := mul_counted arg arg
    have small := width (n/2) (by omega)
    have fit := mul_le small small
    rw [half_size np,add_mul,one_mul]
    unfold powStepCost at *
    by_cases b : n%2=1
    · have eq : m^n=m^(n/2)*m^(n/2)*m := by
        rw [←pow_add,←pow_succ,show n/2+n/2+1=n by omega]
      rw [eq]
      have h1 := width 1 np
      rw [pow_one] at h1
      have h2 := width (n/2+n/2) (by omega)
      rw [pow_add] at h2
      have fit' := mul_le h2 h1
      obtain ⟨e,he,prod⟩ := mul_counted sq base
      refine ⟨_,?_,positive second np (.app .lam
        (.app (.snd .env) (.mk first (half second)) ec) (.yes (odd expo b) prod))⟩
      omega
    · have eq : m^n=m^(n/2)*m^(n/2) := by rw [←pow_add,show n/2+n/2=n by omega]
      rw [eq]
      refine ⟨_,?_,positive second np (.app .lam
        (.app (.snd .env) (.mk first (half second)) ec) (.no (even expo b) sq))⟩
      omega

def powCost (m n : ℕ) := n.size * powStepCost (max 1 (m^n).size) + 18

theorem pow_counted {x y ρ : T} {m n p q : ℕ} (a : Counted x ρ (num m) p)
    (b : Counted y ρ (num n) q) :
    Within (.app (.app powCode x) y) ρ (num (m^n)) (p+q+powCost m n) := by
  have h (i : ℕ) (hi : i ≤ n) : (m^i).size ≤ max 1 (m^n).size := by
    by_cases pos : 0 < m
    · exact (Nat.size_le_size (Nat.pow_le_pow_right pos hi)).trans (le_max_right _ _)
    · have e : m = 0 := by omega
      subst m
      cases i <;> simp
  obtain ⟨c,hc,ec⟩ := binary_counted (fun cap => pow_body cap m n _ h) a b
  unfold powCost
  exact ⟨c,by omega,ec⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.pow_counted
