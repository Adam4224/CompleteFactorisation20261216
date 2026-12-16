module

public import Mathlib.Data.Nat.Size
public import BitXRealize
public import BitXHeapWord

@[expose] public section

/-! Canonical natural numbers at the tree-code boundary. A positive
number is a pair of a low digit and its quotient by two. The empty
tree is zero, so zero testing never scans the tail. Increment and
decrement share the untouched high suffix. -/
namespace BitXCode

set_option autoImplicit false

def num (n : ℕ) : T := T.bits (BitXHeap.encode n.size n)

abbrev RN : Rel ℕ := fun n v => v = num n

theorem num_eq (n : ℕ) : num n = T.bits (BitXHeap.encode n.size n) := rfl

@[simp] theorem num_zero : num 0 = .nil := by
  rw [num,Nat.size_zero,BitXHeap.encode]
  rfl

private theorem half_size {n : ℕ} (pos : 0<n) : n.size = (n/2).size+1 := by
  have a : n.size ≤ (n/2).size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self (n/2)
    omega
  have b : (n/2).size ≤ n.size-1 := by
    apply Nat.size_le.mpr
    have enough := Nat.size_pos.mpr pos
    have eq : 2^n.size = 2^(n.size-1)*2 := by
      rw [←pow_succ,Nat.sub_add_cancel enough]
    have bound := Nat.lt_size_self n
    rw [eq] at bound
    omega
  have enough := Nat.size_pos.mpr pos
  omega

theorem num_pos {n : ℕ} (pos : 0<n) :
    num n = .pair (.bit (decide (n%2=1))) (num (n/2)) := by
  rw [num,half_size pos,BitXHeap.encode]
  rfl

theorem num_even (k : ℕ) (pos : 0<k) : num (2*k) = .pair (.bit false) (num k) := by
  rw [num_pos (by omega : 0<2*k),show 2*k/2=k by omega,show 2*k%2=0 by omega]
  rfl

theorem num_odd (k : ℕ) : num (2*k+1) = .pair (.bit true) (num k) := by
  rw [num_pos (by omega : 0<2*k+1),show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]
  rfl

theorem num_cases (n : ℕ) : n=0 ∨ (∃ k, 0<k ∧ n=2*k) ∨ (∃ k, n=2*k+1) := by
  by_cases pos : n=0
  · exact .inl pos
  by_cases bit : n%2=0
  · exact .inr (.inl ⟨n/2,by omega,by omega⟩)
  · exact .inr (.inr ⟨n/2,by omega⟩)

theorem Eval.left {e ρ x y : T} (h : Eval e ρ (.pair x y)) : Eval (.fst e) ρ x :=
  .fst (v:=.pair x y) h

theorem Eval.right {e ρ x y : T} (h : Eval e ρ (.pair x y)) : Eval (.snd e) ρ y :=
  .snd (v:=.pair x y) h

theorem Eval.positive {x ρ no yes v : T} {n : ℕ} (h : Eval x ρ (num n)) (pos : 0<n)
    (ok : Eval yes ρ v) : Eval (.branch x no yes) ρ v := by
  rw [num_pos pos] at h
  exact .yes h ok

theorem Eval.half {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) : Eval (.snd x) ρ (num (n/2)) := by
  by_cases pos : 0<n
  · rw [num_pos pos] at h
    exact h.right
  · have eq : n=0 := by omega
    subst n
    rw [num_zero] at h
    change Eval _ _ (num 0)
    rw [num_zero]
    exact .snd (v:=.nil) h

theorem Eval.low {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.fst x) ρ (.bit (decide (n%2=1))) := by
  by_cases pos : 0<n
  · rw [num_pos pos] at h
    exact h.left
  · have eq : n=0 := by omega
    subst n
    rw [num_zero] at h
    exact .fst (v:=.nil) h

def zeroCode : T := .lam (.branch .arg (.literal (.bit true)) (.literal (.bit false)))

theorem zero_eval {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.app zeroCode x) ρ (.bit (decide (n=0))) := by
  refine .app .lam h ?_
  by_cases eq : n=0
  · subst n
    rw [num_zero]
    exact .no .arg .literal
  · rw [decide_eq_false eq]
    exact Eval.positive .arg (by omega) .literal

def succBody : T :=
  .branch .arg (.literal (.pair (.bit true) .nil))
    (.branch (.fst .arg)
      (.mk (.literal (.bit true)) (.snd .arg))
      (.mk (.literal (.bit false)) (.app .self (.snd .arg))))

def succCode : T := .lam succBody

theorem succ_body (ρ : T) (n : ℕ) :
    Eval succBody (.pair (num n) (.pair succBody ρ)) (num (n+1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases num_cases n with rfl | ⟨k,pos,rfl⟩ | ⟨k,rfl⟩
    · rw [show num (0+1)=.pair (.bit true) (num 0) from num_odd 0,num_zero]
      exact .no .arg .literal
    · rw [num_even k pos,num_odd]
      exact .yes .arg (.no (Eval.left .arg) (.mk .literal (Eval.right .arg)))
    · rw [show 2*k+1+1=2*(k+1) by omega,num_even (k+1) (by omega),num_odd k]
      exact .yes .arg (.yes (Eval.left .arg)
        (.mk .literal (.app .self (Eval.right .arg) (ih k (by omega)))))

theorem succ_eval {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.app succCode x) ρ (num (n+1)) :=
  .app .lam h (succ_body ρ n)

def predBody : T :=
  .branch .arg (.literal .nil)
    (.branch (.fst .arg)
      (.mk (.literal (.bit true)) (.app .self (.snd .arg)))
      (.branch (.snd .arg) (.literal .nil) (.mk (.literal (.bit false)) (.snd .arg))))

def predCode : T := .lam predBody

theorem pred_body (ρ : T) (n : ℕ) :
    Eval predBody (.pair (num n) (.pair predBody ρ)) (num (n-1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases num_cases n with rfl | ⟨k,pos,rfl⟩ | ⟨k,rfl⟩
    · change Eval _ _ (num 0)
      rw [num_zero]
      exact .no .arg .literal
    · rw [show 2*k-1=2*(k-1)+1 by omega,num_odd,num_even k pos]
      exact .yes .arg (.no (Eval.left .arg)
        (.mk .literal (.app .self (Eval.right .arg) (ih k (by omega)))))
    · rw [Nat.add_sub_cancel,num_odd]
      by_cases pos : 0<k
      · rw [num_even k pos]
        exact .yes .arg (.yes (Eval.left .arg)
          (Eval.positive (Eval.right .arg) pos (.mk .literal (Eval.right .arg))))
      · have eq : k=0 := by omega
        subst k
        rw [Nat.mul_zero,num_zero]
        exact .yes .arg (.yes (Eval.left .arg) (.no (Eval.right .arg) .literal))

theorem pred_eval {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.app predCode x) ρ (num (n-1)) :=
  .app .lam h (pred_body ρ n)

theorem nat_literal (ρ : T) (n : ℕ) : Realizes RN n (.literal (num n)) ρ :=
  ⟨_,.literal,rfl⟩

theorem nat_succ (ρ : T) : Realizes (Arrow RN (fun _=>RN)) Nat.succ succCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,succ_body ρ n,rfl⟩

theorem nat_pred (ρ : T) : Realizes (Arrow RN (fun _=>RN)) Nat.pred predCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,pred_body ρ n,by simp [RN,Nat.pred_eq_sub_one]⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.succ_eval
set_option linter.hashCommand false in
#print axioms BitXCode.pred_eval
