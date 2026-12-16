module

public import BitXCodeNatBinaryRec
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! Repeated division for exact logarithms and one trial square per
pair of input digits for the integer square root. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 10000

def logBody : T :=
  let b := T.fst .arg
  let n := T.snd .arg
  .branch (.snd b) (.literal .nil)
    (.branch (.app (.app ltCode n) b)
      (.app succCode (.app .self (.mk b (.app (.app divCode n) b))))
      (.literal .nil))

def logCode := binary logBody

theorem log_body (ρ : T) (b n : ℕ) :
    Eval logBody (Frame logBody ρ b n) (num (Nat.log b n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have base := Eval.first (body:=logBody) (ρ:=ρ) (m:=b) (n:=n)
    have arg := Eval.second (body:=logBody) (ρ:=ρ) (m:=b) (n:=n)
    have half := base.half
    by_cases low : b≤1
    · rw [show b/2=0 by omega] at half
      rw [Nat.log_of_left_le_one low,num_zero]
      exact .no half.zero .literal
    refine half.positive (by omega) ?_
    have test := lt_eval arg base
    by_cases lt : n<b
    · rw [decide_eq_true lt] at test
      rw [Nat.log_of_lt lt,num_zero]
      exact .yes test .literal
    rw [decide_eq_false lt] at test
    rw [Nat.log_of_one_lt_of_le (by omega : 1<b) (by omega : b≤n)]
    exact .no test (succ_eval (.app .self (.mk base (div_eval arg base))
      (ih (n/b) (Nat.div_lt_self (by omega) (by omega)))))

theorem log_eval {x y ρ : T} {b n : ℕ} (a : Eval x ρ (num b)) (v : Eval y ρ (num n)) :
    Eval (.app (.app logCode x) y) ρ (num (Nat.log b n)) :=
  binary_eval (fun cap => log_body cap b n) a v

theorem nat_log (ρ : T) : Realizes RN₂ Nat.log logCode ρ := binary_nat log_body ρ

def clogBody : T :=
  let b := T.fst .arg
  let n := T.snd .arg
  .branch (.snd b) (.literal .nil)
    (.branch (.snd n) (.literal .nil)
      (.app succCode (.app (.app logCode b) (.app predCode n))))

def clogCode := binary clogBody

theorem clog_body (ρ : T) (b n : ℕ) :
    Eval clogBody (Frame clogBody ρ b n) (num (Nat.clog b n)) := by
  have base := Eval.first (body:=clogBody) (ρ:=ρ) (m:=b) (n:=n)
  have arg := Eval.second (body:=clogBody) (ρ:=ρ) (m:=b) (n:=n)
  have hb := base.half
  have hn := arg.half
  by_cases low : b≤1
  · rw [show b/2=0 by omega] at hb
    rw [Nat.clog_of_left_le_one low,num_zero]
    exact .no hb.zero .literal
  refine hb.positive (by omega) ?_
  by_cases small : n≤1
  · rw [show n/2=0 by omega] at hn
    rw [Nat.clog_of_right_le_one small,num_zero]
    exact .no hn.zero .literal
  have pos : 1<b := by omega
  have eq : Nat.clog b n=Nat.log b (n-1)+1 := by
    apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow pos).mpr
      exact (show n=(n-1)+1 by omega).le.trans (Nat.lt_pow_succ_log_self pos (n-1))
    · apply Nat.succ_le_of_lt
      apply (Nat.log_lt_iff_lt_pow pos (show n-1≠0 by omega)).mpr
      exact lt_of_lt_of_le (by omega : n-1<n) (Nat.le_pow_clog pos n)
  rw [eq]
  exact hn.positive (by omega) (succ_eval (log_eval base (pred_eval arg)))

theorem nat_clog (ρ : T) : Realizes RN₂ Nat.clog clogCode ρ := binary_nat clog_body ρ

def sqrtStep : T :=
  let candidate := T.mk (.literal (.bit true)) .arg
  let square := T.app (.app mulCode candidate) candidate
  .branch (.app (.app leCode square) (.fst .outer)) (.app doubleCode .arg) candidate

def sqrtBody : T :=
  .branch .arg (.literal .nil) (.app (.lam sqrtStep) (.app .self (.snd (.snd .arg))))

def sqrtCode : T := .lam sqrtBody

theorem sqrt_body (ρ : T) (n : ℕ) :
    Eval sqrtBody (.pair (num n) (.pair sqrtBody ρ)) (num n.sqrt) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n=0
    · subst n
      rw [Nat.sqrt_zero,num_zero]
      exact .no .arg .literal
    refine Eval.positive .arg (by omega) ?_
    refine .app .lam (.app .self (Eval.half (Eval.half .arg)) (ih (n/2/2) (by omega))) ?_
    let a := (n/2/2).sqrt
    let frame := T.pair (num a) (.pair sqrtStep (.pair (num n) (.pair sqrtBody ρ)))
    have hi : Eval .arg frame (num a) := .arg
    have trial : Eval (.mk (.literal (.bit true)) .arg) frame (num (2*a+1)) := by
      rw [num_odd]; exact .mk .literal hi
    have test := le_eval (mul_eval trial trial) (show Eval (.fst .outer) frame (num n) from Eval.left .outer)
    have lo : 2*a≤n.sqrt := by
      rw [Nat.le_sqrt,Nat.mul_mul_mul_comm]
      have lower : a*a≤n/2/2 := Nat.sqrt_le _
      omega
    have upper : n.sqrt<2*(a+1) := by
      rw [Nat.sqrt_lt,Nat.mul_mul_mul_comm]
      have high : n/2/2<(a+1)*(a+1) := Nat.lt_succ_sqrt _
      omega
    by_cases ok : (2*a+1)*(2*a+1)≤n
    · have := Nat.le_sqrt.mpr ok
      rw [decide_eq_true ok] at test
      rw [show n.sqrt=2*a+1 by omega]
      exact .yes test trial
    · have := Nat.sqrt_lt.mpr (Nat.lt_of_not_ge ok)
      rw [decide_eq_false ok] at test
      rw [show n.sqrt=2*a by omega]
      exact .no test (double_eval hi)

theorem nat_sqrt (ρ : T) : Realizes (Arrow RN (fun _=>RN)) Nat.sqrt sqrtCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,sqrt_body ρ n,rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_clog
set_option linter.hashCommand false in
#print axioms BitXCode.nat_sqrt
