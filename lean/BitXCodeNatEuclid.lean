module

public import BitXCodeNatMul
public import BitXCodeNatDiv

@[expose] public section

/-! Euclidean gcd, exact quotient, and repeated squaring with reduction
after every multiplication. The proof parameter of divExact is ignored. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 12000

def gcdBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  .branch x y (.app .self (.mk (.app (.app modCode y) x) x))

def gcdCode := binary gcdBody

theorem gcd_body (ρ : T) (m n : ℕ) :
    Eval gcdBody (Frame gcdBody ρ m n) (num (Nat.gcd m n)) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    by_cases hm : m=0
    · subst m
      rw [Nat.gcd_zero_left]
      exact .no (Eval.zero .first) .second
    rw [Nat.gcd_rec m n]
    exact Eval.positive .first (by omega) (.app .self (.mk (mod_eval .second .first) .first)
      (ih (n%m) (Nat.mod_lt n (by omega)) m))

theorem nat_gcd (ρ : T) : Realizes RN₂ Nat.gcd gcdCode ρ := binary_nat gcd_body ρ

theorem gcd_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app gcdCode x) y) ρ (num (Nat.gcd m n)) :=
  binary_eval (fun cap => gcd_body cap m n) a b

def divExactCode : T :=
  let x := T.fst (.snd (.snd .outer))
  let y := T.fst .outer
  .lam (.lam (.lam (.app (.app divCode x) y)))

theorem nat_divExact (ρ : T) :
    Realizes (Arrow RN (fun m => Arrow RN (fun n => Arrow (Erased (n∣m)) (fun _ => RN))))
      Nat.divExact divExactCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  apply Realizes.lam
  intro h z _
  exact ⟨_,div_eval (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer),rfl⟩

def powModLoop : T :=
  let b := T.fst .arg
  let e := T.fst (.snd .arg)
  let m := T.snd (.snd .arg)
  let square := T.app (.app modCode (.app (.app mulCode b) b)) m
  let recCall := T.app .self (.mk square (.mk (.snd e) m))
  .branch e (.app (.app modCode (.literal (num 1))) m)
    (.branch (.fst e) recCall (.app (.app modCode (.app (.app mulCode recCall) b)) m))

abbrev PowFrame (ρ : T) (b e m : ℕ) : T :=
  .pair (.pair (num b) (.pair (num e) (num m))) (.pair powModLoop ρ)

theorem powMod_loop (ρ : T) (b e m : ℕ) :
    Eval powModLoop (PowFrame ρ b e m) (num (Nat.powMod b e m)) := by
  induction e using Nat.strong_induction_on generalizing b with
  | ind e ih =>
    have base : Eval (.fst .arg) (PowFrame ρ b e m) (num b) := Eval.left .arg
    have exponent : Eval (.fst (.snd .arg)) (PowFrame ρ b e m) (num e) := Eval.left (Eval.right .arg)
    have modulus : Eval (.snd (.snd .arg)) (PowFrame ρ b e m) (num m) := Eval.right (Eval.right .arg)
    by_cases zero : e=0
    · subst e
      rw [Nat.powMod_zero]
      exact .no exponent.zero (mod_eval .literal modulus)
    refine exponent.positive (by omega) ?_
    have square := mod_eval (mul_eval base base) modulus
    have recCall := Eval.app (Eval.self (x:=.pair (num b) (.pair (num e) (num m))) (f:=.pair powModLoop ρ))
      (.mk square (.mk exponent.half modulus)) (ih (e/2) (by omega) (b*b%m))
    rw [Nat.powMod,ite_eq_right zero]
    by_cases odd : e%2=1
    · rw [ite_eq_left odd]
      exact .yes (exponent.odd odd) (mod_eval (mul_eval recCall base) modulus)
    · rw [ite_eq_right odd]
      exact .no (exponent.even odd) recCall

def powModCode : T :=
  let b := T.fst (.snd (.snd .outer))
  let e := T.fst .outer
  .lam (.lam (.lam (.app (.lam powModLoop) (.mk b (.mk e .arg)))))

theorem nat_powMod (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow RN (fun _ => Arrow RN (fun _=>RN))))
      Nat.powMod powModCode ρ := by
  apply Realizes.lam
  rintro b x rfl
  apply Realizes.lam
  rintro e y rfl
  apply Realizes.lam
  rintro m z rfl
  exact ⟨_,.app .lam (.mk (Eval.left (Eval.right (Eval.right .outer)))
    (.mk (Eval.left .outer) .arg)) (powMod_loop _ b e m),rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_gcd
set_option linter.hashCommand false in
#print axioms BitXCode.nat_powMod
