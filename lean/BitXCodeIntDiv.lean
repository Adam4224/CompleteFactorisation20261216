module

public import BitXCodeIntArith

@[expose] public section

/-! Signed Euclidean division including both zero-divisor results. The
negative constructor stores the predecessor of the magnitude. Its quotient
and remainder are corrected using that digit convention. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 12000

def intDivBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let q := T.app (.app divCode (.snd x)) (.app absCode y)
  .branch (.fst x)
    (.branch (.fst y)
      (.mk (.literal (.bit false)) q)
      (.app negOfNatCode q))
    (.branch (.fst y)
      (.branch (.snd y) (.literal (integer 0)) (.mk (.literal (.bit true)) q))
      (.mk (.literal (.bit false)) (.app succCode q)))

def intDivCode := binary intDivBody

theorem intDiv_body (ρ : T) (m n : ℤ) :
    Eval intDivBody (SignedFrame intDivBody ρ m n) (integer (m/n)) := by
  have x := Eval.firstInt (body:=intDivBody) (ρ:=ρ) (m:=m) (n:=n)
  have y := Eval.secondInt (body:=intDivBody) (ρ:=ρ) (m:=m) (n:=n)
  cases m with
  | ofNat a =>
    have q := div_eval x.right (abs_eval y)
    cases n with
    | ofNat b => exact .no x.left (.no y.left q.wrapPos)
    | negSucc b => exact .no x.left (.yes y.left (negOfNat_eval q))
  | negSucc a =>
    have q := div_eval x.right (abs_eval y)
    cases n with
    | ofNat b =>
      cases b with
      | zero => exact .yes x.left (.no y.left (.no y.right.zero .literal))
      | succ k => exact .yes x.left (.no y.left (y.right.positive (Nat.succ_pos k) q.wrapNeg))
    | negSucc b => exact .yes x.left (.yes y.left (succ_eval q).wrapPos)

theorem intDiv_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intDivCode x) y) ρ (integer (m/n)) :=
  two_eval (fun cap => intDiv_body cap m n) a b

theorem int_ediv (ρ : T) : Realizes RI₂ Int.ediv intDivCode ρ := binary_int intDiv_body ρ

def intModBody : T :=
  let x := T.fst .arg
  let d := T.app absCode (.snd .arg)
  let r := T.app (.app modCode (.snd x)) d
  .branch (.fst x) (.mk (.literal (.bit false)) r)
    (.app (.app subNatNatCode d) (.app succCode r))

def intModCode := binary intModBody

theorem intMod_body (ρ : T) (m n : ℤ) :
    Eval intModBody (SignedFrame intModBody ρ m n) (integer (m%n)) := by
  have x := Eval.firstInt (body:=intModBody) (ρ:=ρ) (m:=m) (n:=n)
  have d := abs_eval (Eval.secondInt (body:=intModBody) (ρ:=ρ) (m:=m) (n:=n))
  cases m with
  | ofNat a => exact .no x.left (mod_eval x.right d).wrapPos
  | negSucc a => exact .yes x.left (subNatNat_eval d (succ_eval (mod_eval x.right d)))

theorem intMod_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intModCode x) y) ρ (integer (m%n)) :=
  two_eval (fun cap => intMod_body cap m n) a b

theorem int_emod (ρ : T) : Realizes RI₂ Int.emod intModCode ρ := binary_int intMod_body ρ

def intDivExactCode : T :=
  let x := T.fst (.snd (.snd .outer))
  let y := T.fst .outer
  .lam (.lam (.lam (.app (.app intDivCode x) y)))

theorem int_divExact (ρ : T) :
    Realizes (Arrow RI (fun m => Arrow RI (fun n => Arrow (Erased (n∣m)) (fun _ => RI))))
      Int.divExact intDivExactCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  apply Realizes.lam
  intro h z _
  exact ⟨_,intDiv_eval (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer),rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.int_ediv
set_option linter.hashCommand false in
#print axioms BitXCode.int_emod
