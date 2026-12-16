module

public import BitXCodeNatSub

@[expose] public section

/-! Shift-and-add multiplication and binary powering. Bind the recursive
power to a local once, so squaring shares the actual earlier result. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 9000

def mulBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let dbl := T.app doubleCode (.app .self (.mk (.snd x) y))
  .branch x (.literal .nil) (.branch y (.literal .nil) (.branch (.fst x)
    dbl (.app (.app addCode dbl) y)))

def mulCode := binary mulBody

theorem mul_body (ρ : T) (m n : ℕ) : Eval mulBody (Frame mulBody ρ m n) (num (m*n)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m=0
    · subst m
      rw [Nat.zero_mul,num_zero]
      exact .no (Eval.zero .first) .literal
    refine Eval.positive .first (by omega) ?_
    by_cases hn : n=0
    · subst n
      rw [Nat.mul_zero,num_zero]
      exact .no (Eval.zero .second) .literal
    refine Eval.positive .second (by omega) ?_
    have half : Eval (.app .self (.mk (.snd (.fst .arg)) (.snd .arg)))
        (Frame mulBody ρ m n) (num ((m/2)*n)) :=
      .app .self (.mk (Eval.half .first) .second) (ih (m/2) (by omega))
    by_cases b : m%2=1
    · have eq : m*n=2*((m/2)*n)+n := by
        rw [←Nat.mul_assoc,←Nat.succ_mul,show (2*(m/2)).succ=m by omega]
      rw [eq]
      exact .yes (Eval.odd .first b) (add_eval (double_eval half) .second)
    · have eq : m*n=2*((m/2)*n) := by rw [←Nat.mul_assoc,show 2*(m/2)=m by omega]
      rw [eq]
      exact .no (Eval.even .first b) (double_eval half)

theorem mul_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app mulCode x) y) ρ (num (m*n)) :=
  binary_eval (fun cap => mul_body cap m n) a b

theorem nat_mul (ρ : T) : Realizes RN₂ Nat.mul mulCode ρ := binary_nat mul_body ρ

def powerStep : T :=
  let square := T.app (.app mulCode .arg) .arg
  let x := T.fst (.fst .outer)
  let n := T.snd (.fst .outer)
  .branch (.fst n) square (.app (.app mulCode square) x)

def powBody : T :=
  .branch (.snd .arg) (.literal (.pair (.bit true) .nil))
    (.app (.lam powerStep) (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))

def powCode := binary powBody

theorem pow_body (ρ : T) (m n : ℕ) : Eval powBody (Frame powBody ρ m n) (num (m^n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      rw [pow_zero,show num 1=.pair (.bit true) (num 0) from num_odd 0,num_zero]
      exact .no (Eval.zero .second) .literal
    refine Eval.positive .second (by omega) ?_
    refine .app .lam (.app .self (.mk .first (Eval.half .second)) (ih (n/2) (by omega))) ?_
    let frame := T.pair (num (m^(n/2))) (.pair powerStep (Frame powBody ρ m n))
    have base : Eval (.fst (.fst .outer)) frame (num m) := Eval.left (Eval.left .outer)
    have expo : Eval (.snd (.fst .outer)) frame (num n) := Eval.right (Eval.left .outer)
    have sq := mul_eval (show Eval .arg frame (num (m^(n/2))) from .arg) .arg
    by_cases b : n%2=1
    · have eq : m^n=m^(n/2)*m^(n/2)*m := by
        rw [←pow_add,←pow_succ,show n/2+n/2+1=n by omega]
      rw [eq]
      exact .yes (expo.odd b) (mul_eval sq base)
    · have eq : m^n=m^(n/2)*m^(n/2) := by rw [←pow_add,show n/2+n/2=n by omega]
      rw [eq]
      exact .no (expo.even b) sq

theorem pow_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app powCode x) y) ρ (num (m^n)) :=
  binary_eval (fun cap => pow_body cap m n) a b

theorem nat_pow (ρ : T) : Realizes RN₂ Nat.pow powCode ρ := binary_nat pow_body ρ

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_mul
set_option linter.hashCommand false in
#print axioms BitXCode.nat_pow
