module

public import BitXCodeNat

@[expose] public section

/-! Binary operations use a curried interface and one paired argument
inside the recursive routine. Addition scans the input digits. A carry
increments the computed high part instead of iterating through the value. -/
namespace BitXCode

set_option autoImplicit false
set_option maxRecDepth 5000

def binary (body : T) : T :=
  .lam (.lam (.app (.lam body) (.mk (.fst .outer) .arg)))

abbrev Frame (body ρ : T) (m n : ℕ) : T :=
  .pair (.pair (num m) (num n)) (.pair body ρ)

theorem binary_eval {body v x y ρ : T} {m n : ℕ}
    (proof : ∀ cap, Eval body (Frame body cap m n) v)
    (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app (binary body) x) y) ρ v :=
  .app (.app .lam a .lam) b (.app .lam (.mk (Eval.left .outer) .arg) (proof _))

abbrev RN₂ := Arrow RN (fun _ => Arrow RN (fun _ => RN))

theorem binary_nat {body : T} {op : ℕ→ℕ→ℕ}
    (proof : ∀ ρ m n, Eval body (Frame body ρ m n) (num (op m n))) (ρ : T) :
    Realizes RN₂ op (binary body) ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (proof _ m n),rfl⟩

theorem Eval.first {body ρ : T} {m n : ℕ} :
    Eval (.fst .arg) (Frame body ρ m n) (num m) := Eval.left .arg

theorem Eval.second {body ρ : T} {m n : ℕ} :
    Eval (.snd .arg) (Frame body ρ m n) (num n) := Eval.right .arg

theorem Eval.even {x ρ : T} {m : ℕ} (a : Eval x ρ (num m)) (he : m%2 ≠ 1) :
    Eval (.fst x) ρ .nil := by
  have h := a.low
  rw [decide_eq_false he] at h
  exact h

theorem Eval.odd {x ρ : T} {m : ℕ} (a : Eval x ρ (num m)) (ho : m%2 = 1) :
    Eval (.fst x) ρ (.pair .nil .nil) := by
  have h := a.low
  rw [decide_eq_true ho] at h
  exact h

theorem Eval.zero {x ρ : T} (a : Eval x ρ (num 0)) : Eval x ρ .nil := by
  rwa [num_zero] at a

def addBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let sum := T.app .self (.mk (.snd x) (.snd y))
  .branch x y (.branch y x
    (.branch (.fst x)
      (.mk (.fst y) sum)
      (.branch (.fst y)
        (.mk (.literal (.bit true)) sum)
        (.mk (.literal (.bit false)) (.app succCode sum)))))

def addCode : T := binary addBody

theorem add_body (ρ : T) (m n : ℕ) : Eval addBody (Frame addBody ρ m n) (num (m+n)) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    by_cases hm : m=0
    · subst m
      rw [Nat.zero_add]
      exact .no (Eval.zero .first) .second
    refine Eval.positive .first (by omega) ?_
    by_cases hn : n=0
    · subst n
      exact .no (Eval.zero .second) .first
    refine Eval.positive .second (by omega) ?_
    have sum : Eval (.app .self (.mk (.snd (.fst .arg)) (.snd (.snd .arg))))
        (Frame addBody ρ m n) (num (m/2+n/2)) :=
      .app .self (.mk (Eval.half .first) (Eval.half .second)) (ih (m/2) (by omega) (n/2))
    by_cases a : m%2=1
    · refine .yes (Eval.odd .first a) ?_
      by_cases b : n%2=1
      · rw [show m+n=2*(m/2+n/2+1) by omega,num_even _ (by omega)]
        exact .yes (Eval.odd .second b) (.mk .literal (succ_eval sum))
      · rw [show m+n=2*(m/2+n/2)+1 by omega,num_odd]
        exact .no (Eval.even .second b) (.mk .literal sum)
    · refine .no (Eval.even .first a) ?_
      rw [num_pos (by omega : 0<m+n),show (m+n)/2=m/2+n/2 by omega,show (m+n)%2=n%2 by omega]
      exact .mk (Eval.low .second) sum

theorem add_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app addCode x) y) ρ (num (m+n)) :=
  binary_eval (fun cap => add_body cap m n) a b

theorem nat_add (ρ : T) : Realizes RN₂ Nat.add addCode ρ := binary_nat add_body ρ

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_add
