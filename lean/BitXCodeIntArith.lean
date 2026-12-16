module

public import BitXCodeInt

@[expose] public section

/-! Signed arithmetic follows the constructor cases of Lean's integers.
All magnitude operations use the binary routines, including the mixed-sign
cases where the magnitude passes through zero. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 12000

abbrev PairFrame (body ρ x y : T) : T := .pair (.pair x y) (.pair body ρ)
abbrev SignedFrame (body ρ : T) (m n : ℤ) := PairFrame body ρ (integer m) (integer n)
abbrev RI₂ := Arrow RI (fun _ => Arrow RI (fun _ => RI))

theorem two_eval {body v x y ρ a b : T}
    (proof : ∀ cap, Eval body (PairFrame body cap a b) v)
    (ha : Eval x ρ a) (hb : Eval y ρ b) :
    Eval (.app (.app (binary body) x) y) ρ v :=
  .app (.app .lam ha .lam) hb (.app .lam (.mk (Eval.left .outer) .arg) (proof _))

theorem binary_int {body : T} {op : ℤ→ℤ→ℤ}
    (proof : ∀ ρ m n, Eval body (SignedFrame body ρ m n) (integer (op m n))) (ρ : T) :
    Realizes RI₂ op (binary body) ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (proof _ m n),rfl⟩

theorem Eval.firstInt {body ρ : T} {m n : ℤ} :
    Eval (.fst .arg) (SignedFrame body ρ m n) (integer m) := Eval.left .arg

theorem Eval.secondInt {body ρ : T} {m n : ℤ} :
    Eval (.snd .arg) (SignedFrame body ρ m n) (integer n) := Eval.right .arg

theorem Eval.wrapPos {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.mk (.literal (.bit false)) x) ρ (integer (.ofNat n)) := .mk .literal h

theorem Eval.wrapNeg {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.mk (.literal (.bit true)) x) ρ (integer (.negSucc n)) := .mk .literal h

def subNatNatBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  .branch (.app (.app ltCode x) y)
    (.mk (.literal (.bit false)) (.app (.lam subLoop) .arg))
    (.app negOfNatCode (.app (.lam subLoop) (.mk y x)))

def subNatNatCode := binary subNatNatBody

theorem subNatNat_body (ρ : T) (m n : ℕ) :
    Eval subNatNatBody (Frame subNatNatBody ρ m n) (integer (Int.subNatNat m n)) := by
  have lt := lt_eval (Eval.first (body:=subNatNatBody) (ρ:=ρ) (m:=m) (n:=n)) .second
  by_cases h : m<n
  · rw [decide_eq_true h] at lt
    have eq : Int.subNatNat m n = Int.negOfNat (n-m) := by
      unfold Int.subNatNat
      cases e : n-m with
      | zero => omega
      | succ => rfl
    rw [eq]
    exact .yes lt (negOfNat_eval (.app .lam (.mk .second .first) (sub_loop _ n m h.le)))
  · rw [decide_eq_false h] at lt
    have le : n≤m := by omega
    rw [Int.subNatNat,Nat.sub_eq_zero_of_le le]
    exact .no lt (.mk .literal (.app .lam .arg (sub_loop _ m n le)))

theorem subNatNat_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app subNatNatCode x) y) ρ (integer (Int.subNatNat m n)) :=
  binary_eval (fun cap => subNatNat_body cap m n) a b

theorem int_subNatNat (ρ : T) :
    Realizes (Arrow RN (fun _=>Arrow RN (fun _=>RI))) Int.subNatNat subNatNatCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (subNatNat_body _ m n),rfl⟩

def intAddBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let a := T.snd x
  let b := T.snd y
  let s := T.app (.app addCode a) b
  .branch (.fst x)
    (.branch (.fst y)
      (.mk (.literal (.bit false)) s)
      (.app (.app subNatNatCode a) (.app succCode b)))
    (.branch (.fst y)
      (.app (.app subNatNatCode b) (.app succCode a))
      (.mk (.literal (.bit true)) (.app succCode s)))

def intAddCode := binary intAddBody

theorem intAdd_body (ρ : T) (m n : ℤ) :
    Eval intAddBody (SignedFrame intAddBody ρ m n) (integer (m+n)) := by
  have x := Eval.firstInt (body:=intAddBody) (ρ:=ρ) (m:=m) (n:=n)
  have y := Eval.secondInt (body:=intAddBody) (ρ:=ρ) (m:=m) (n:=n)
  cases m <;> cases n
  · exact .no x.left (.no y.left (add_eval x.right y.right).wrapPos)
  · exact .no x.left (.yes y.left (subNatNat_eval x.right (succ_eval y.right)))
  · exact .yes x.left (.no y.left (subNatNat_eval y.right (succ_eval x.right)))
  · exact .yes x.left (.yes y.left (succ_eval (add_eval x.right y.right)).wrapNeg)

theorem intAdd_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intAddCode x) y) ρ (integer (m+n)) :=
  two_eval (fun cap => intAdd_body cap m n) a b

theorem int_add (ρ : T) : Realizes RI₂ Int.add intAddCode ρ := binary_int intAdd_body ρ

def intSubBody : T := .app (.app intAddCode (.fst .arg)) (.app intNegCode (.snd .arg))
def intSubCode := binary intSubBody

theorem intSub_body (ρ : T) (m n : ℤ) :
    Eval intSubBody (SignedFrame intSubBody ρ m n) (integer (m-n)) :=
  intAdd_eval .firstInt (intNeg_eval .secondInt)

theorem intSub_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intSubCode x) y) ρ (integer (m-n)) :=
  two_eval (fun cap => intSub_body cap m n) a b

theorem int_sub (ρ : T) : Realizes RI₂ Int.sub intSubCode ρ := binary_int intSub_body ρ

def intMulBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let z := T.app (.app mulCode (.app absCode x)) (.app absCode y)
  let pos := T.mk (.literal (.bit false)) z
  let neg := T.app negOfNatCode z
  .branch (.fst x) (.branch (.fst y) pos neg) (.branch (.fst y) neg pos)

def intMulCode := binary intMulBody

theorem intMul_body (ρ : T) (m n : ℤ) :
    Eval intMulBody (SignedFrame intMulBody ρ m n) (integer (m*n)) := by
  have x := Eval.firstInt (body:=intMulBody) (ρ:=ρ) (m:=m) (n:=n)
  have y := Eval.secondInt (body:=intMulBody) (ρ:=ρ) (m:=m) (n:=n)
  have z := mul_eval (abs_eval x) (abs_eval y)
  cases m <;> cases n
  · exact .no x.left (.no y.left z.wrapPos)
  · exact .no x.left (.yes y.left (negOfNat_eval z))
  · exact .yes x.left (.no y.left (negOfNat_eval z))
  · exact .yes x.left (.yes y.left z.wrapPos)

theorem intMul_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intMulCode x) y) ρ (integer (m*n)) :=
  two_eval (fun cap => intMul_body cap m n) a b

theorem int_mul (ρ : T) : Realizes RI₂ Int.mul intMulCode ρ := binary_int intMul_body ρ

def intPowBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let z := T.app (.app powCode (.app absCode x)) y
  let pos := T.mk (.literal (.bit false)) z
  .branch (.fst x) pos (.branch (.fst y) pos (.app negOfNatCode z))

def intPowCode := binary intPowBody

theorem intPow_body (ρ : T) (m : ℤ) (n : ℕ) :
    Eval intPowBody (PairFrame intPowBody ρ (integer m) (num n)) (integer (m^n)) := by
  have x : Eval (.fst .arg) (PairFrame intPowBody ρ (integer m) (num n)) (integer m) := Eval.left .arg
  have y : Eval (.snd .arg) (PairFrame intPowBody ρ (integer m) (num n)) (num n) := Eval.right .arg
  have z := pow_eval (abs_eval x) y
  cases m with
  | ofNat a => exact .no x.left z.wrapPos
  | negSucc a =>
    change Eval _ _ (integer (Int.pow (.negSucc a) n))
    rw [Int.pow]
    by_cases h : n%2=0
    · rw [ite_eq_left h]
      exact .yes x.left (.no (y.even (by omega)) z.wrapPos)
    · rw [ite_eq_right h]
      exact .yes x.left (.yes (y.odd (by omega)) (negOfNat_eval z))

theorem int_pow (ρ : T) :
    Realizes (Arrow RI (fun _=>Arrow RN (fun _=>RI))) Int.pow intPowCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (intPow_body _ m n),rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.int_mul
set_option linter.hashCommand false in
#print axioms BitXCode.int_pow
