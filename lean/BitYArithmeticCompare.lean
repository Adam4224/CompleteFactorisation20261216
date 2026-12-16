module

public import BitYArithmetic

@[expose] public section

/-! Comparison descends through the shorter operand, carrying one bit.
Every taken branch and projection is charged. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

private def tie (m n : ℕ) (c : Bool) : Bool :=
  if m%2=1 then (if n%2=1 then c else false)
  else (if n%2=1 then true else c)

private theorem tie_spec (m n : ℕ) (c : Bool) :
    decide (m<n+c.toNat) = decide (m/2<n/2+(tie m n c).toNat) := by
  apply decide_eq_decide.mpr
  unfold tie
  split <;> split <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem tie_counted {ρ x y t : T} {m n : ℕ} {c : Bool}
    (a : Counted x ρ (num m) 3) (b : Counted y ρ (num n) 4)
    (flag : Counted t ρ (.bit c) 4) :
    Within (tieStep (.fst x) (.fst y) t) ρ (.bit (tie m n c)) 15 := by
  unfold tie
  by_cases u : m%2=1
  · rw [ite_eq_left u]
    by_cases v : n%2=1
    · rw [ite_eq_left v]
      exact ⟨_,by decide,.yes (odd a u) (.yes (odd b v) flag)⟩
    · rw [ite_eq_right v]
      exact ⟨_,by decide,.yes (odd a u) (.no (even b v) .literal)⟩
  · rw [ite_eq_right u]
    by_cases v : n%2=1
    · rw [ite_eq_left v]
      exact ⟨_,by decide,.no (even a u) (.yes (odd b v) .literal)⟩
    · rw [ite_eq_right v]
      exact ⟨_,by decide,.no (even a u) (.no (even b v) flag)⟩

theorem compare_body (ρ : T) (m n : ℕ) (c : Bool) :
    Within compareBody (.pair (.pair (num m) (.pair (num n) (.bit c))) (.pair compareBody ρ))
      (.bit (decide (m<n+c.toNat))) (38 * min m.size n.size + 13) := by
  induction m using Nat.strong_induction_on generalizing n c with
  | ind m ih =>
    let env := T.pair (.pair (num m) (.pair (num n) (.bit c))) (.pair compareBody ρ)
    have a : Counted (.fst .arg) env (num m) 3 := .fst (.fst .env)
    have b : Counted (.fst (.snd .arg)) env (num n) 4 := .fst (.snd (.fst .env))
    have flag : Counted (.snd (.snd .arg)) env (.bit c) 4 := .snd (.snd (.fst .env))
    by_cases hm : m=0
    · subst m
      by_cases hn : n=0
      · subst n
        rw [show decide (0<0+c.toNat)=c by cases c <;> decide]
        exact ⟨_,by decide,.no (zero a) (.no (zero b) flag)⟩
      · rw [decide_eq_true (show 0<n+c.toNat by omega)]
        exact ⟨_,by omega,.no (zero a) (positive b (by omega) .literal)⟩
    by_cases hn : n=0
    · subst n
      rw [decide_eq_false (show ¬m<0+c.toNat by cases c <;> simp; omega)]
      exact ⟨_,by omega,positive a (by omega) (.no (zero b) .literal)⟩
    have mp := Nat.pos_of_ne_zero hm
    have np := Nat.pos_of_ne_zero hn
    obtain ⟨d,hd,ed⟩ := tie_counted a b flag
    obtain ⟨k,hk,ek⟩ := ih (m/2) (by omega) (n/2) (tie m n c)
    rw [tie_spec,half_size mp,half_size np]
    refine ⟨_,?_,positive a mp (positive b np (.app (.snd .env)
      (.mk (half a) (.mk (half b) ed)) ek))⟩
    omega

variable {x y ρ : T} {m n p q : ℕ}

theorem compare_counted (c : Bool) (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (.app (.app (binary (compareEntry c)) x) y) ρ (.bit (decide (m<n+c.toNat)))
      (p+q+38 * min m.size n.size+37) := by
  rw [show p+q+38 * min m.size n.size+37 = p+q+(38*min m.size n.size+24)+13 by omega]
  refine binary_counted (fun cap => ?_) a b
  obtain ⟨k,hk,ek⟩ := compare_body (Frame (compareEntry c) cap m n) m n c
  exact ⟨_,by omega,.app .lam (.mk first (.mk second .literal)) ek⟩

theorem lt_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (.app (.app ltCode x) y) ρ (.bit (decide (m<n))) (p+q+38 * min m.size n.size+37) :=
  compare_counted false a b

theorem le_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (.app (.app leCode x) y) ρ (.bit (decide (m≤n))) (p+q+38 * min m.size n.size+37) := by
  rw [show decide (m≤n) = decide (m<n+true.toNat) by
    apply decide_eq_decide.mpr; simp]
  exact compare_counted true a b

theorem eq_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (.app (.app eqCode x) y) ρ (.bit (decide (m=n))) (p+q+76 * min m.size n.size+100) := by
  rw [show p+q+76 * min m.size n.size+100 = p+q+(76*min m.size n.size+87)+13 by omega]
  refine binary_counted (fun cap => ?_) a b
  obtain ⟨i,hi,lt⟩ := lt_counted (first (body:=eqBody) (ρ:=cap) (m:=m) (n:=n)) second
  by_cases h : m<n
  · rw [decide_eq_true h] at lt
    rw [decide_eq_false h.ne]
    exact ⟨_,by omega,.yes lt .literal⟩
  · rw [decide_eq_false h] at lt
    rw [show decide (m=n)=decide (m≤n) by apply decide_eq_decide.mpr; omega]
    obtain ⟨j,hj,le⟩ := le_counted (first (body:=eqBody) (ρ:=cap) (m:=m) (n:=n)) second
    exact ⟨_,by omega,.no lt le⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.eq_counted
