module

public import BitXCodeIntDiv

@[expose] public section

/-! Comparisons use the sign or magnitude of an exact signed difference.
The result of each decision is represented by one boolean tag. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 15000

theorem Eval.isNeg {x ρ : T} {z : ℤ} (h : Eval x ρ (integer z)) :
    Eval (.fst x) ρ (.bit (decide (z<0))) := by
  cases z with
  | ofNat n =>
    rw [decide_eq_false (show ¬Int.ofNat n<0 from not_lt_of_ge (Int.natCast_nonneg n))]
    exact h.left
  | negSucc n =>
    rw [decide_eq_true (Int.negSucc_lt_zero n)]
    exact h.left

theorem Eval.isZero {x ρ : T} {z : ℤ} (h : Eval x ρ (integer z)) :
    Eval (.app zeroCode (.app absCode x)) ρ (.bit (decide (z=0))) := by
  rw [show decide (z=0)=decide (z.natAbs=0) by apply decide_eq_decide.mpr; omega]
  exact zero_eval (abs_eval h)

theorem int_dec {body : T} (p : ℤ→ℤ→Prop) (d : ∀ m n,Decidable (p m n))
    (proof : ∀ ρ m n, Eval body (SignedFrame body ρ m n) (.bit (@decide (p m n) (d m n)))) (ρ : T) :
    Realizes (Arrow RI (fun m => Arrow RI (fun n => RD (p m n)))) d (binary body) ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (proof _ m n),rfl⟩

def intLtBody : T := .fst (.app (.app intSubCode (.fst .arg)) (.snd .arg))
def intLeBody : T := .branch (.fst (.app (.app intSubCode (.snd .arg)) (.fst .arg)))
  (.literal (.bit true)) (.literal (.bit false))
def intEqBody : T := .app zeroCode (.app absCode (.app (.app intSubCode (.fst .arg)) (.snd .arg)))
def intDvdBody : T := .app zeroCode (.app absCode (.app (.app intModCode (.snd .arg)) (.fst .arg)))

def intLtCode := binary intLtBody
def intLeCode := binary intLeBody
def intEqCode := binary intEqBody
def intDvdCode := binary intDvdBody

theorem intLt_body (ρ : T) (m n : ℤ) :
    Eval intLtBody (SignedFrame intLtBody ρ m n) (.bit (decide (m<n))) := by
  rw [show decide (m<n)=decide (m-n<0) by apply decide_eq_decide.mpr; omega]
  exact (intSub_eval .firstInt .secondInt).isNeg

theorem intLe_body (ρ : T) (m n : ℤ) :
    Eval intLeBody (SignedFrame intLeBody ρ m n) (.bit (decide (m≤n))) := by
  have sign := (intSub_eval (Eval.secondInt (body:=intLeBody) (ρ:=ρ) (m:=m) (n:=n)) .firstInt).isNeg
  by_cases h : m≤n
  · rw [decide_eq_true h]
    rw [decide_eq_false (by omega : ¬n-m<0)] at sign
    exact .no sign .literal
  · rw [decide_eq_false h]
    rw [decide_eq_true (by omega : n-m<0)] at sign
    exact .yes sign .literal

theorem intEq_body (ρ : T) (m n : ℤ) :
    Eval intEqBody (SignedFrame intEqBody ρ m n) (.bit (decide (m=n))) := by
  rw [show decide (m=n)=decide (m-n=0) by apply decide_eq_decide.mpr; omega]
  exact (intSub_eval .firstInt .secondInt).isZero

theorem intDvd_body (ρ : T) (m n : ℤ) :
    Eval intDvdBody (SignedFrame intDvdBody ρ m n) (.bit (decide (m∣n))) := by
  rw [show decide (m∣n)=decide (n%m=0) from decide_eq_decide.mpr Int.dvd_iff_emod_eq_zero]
  exact (intMod_eval .secondInt .firstInt).isZero

theorem intLt_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intLtCode x) y) ρ (.bit (decide (m<n))) :=
  two_eval (fun cap => intLt_body cap m n) a b

theorem intLe_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intLeCode x) y) ρ (.bit (decide (m≤n))) :=
  two_eval (fun cap => intLe_body cap m n) a b

theorem intEq_eval {x y ρ : T} {m n : ℤ} (a : Eval x ρ (integer m)) (b : Eval y ρ (integer n)) :
    Eval (.app (.app intEqCode x) y) ρ (.bit (decide (m=n))) :=
  two_eval (fun cap => intEq_body cap m n) a b

theorem int_decLt (ρ : T) :
    Realizes (Arrow RI (fun m => Arrow RI (fun n => RD (m<n)))) Int.decLt intLtCode ρ :=
  int_dec (· < ·) Int.decLt intLt_body ρ

theorem int_decLe (ρ : T) :
    Realizes (Arrow RI (fun m => Arrow RI (fun n => RD (m≤n)))) Int.decLe intLeCode ρ :=
  int_dec (· ≤ ·) Int.decLe intLe_body ρ

theorem int_decEq (ρ : T) :
    Realizes (Arrow RI (fun m => Arrow RI (fun n => RD (m=n)))) Int.decEq intEqCode ρ :=
  int_dec (· = ·) Int.decEq intEq_body ρ

theorem int_decidableDvd (ρ : T) :
    Realizes (Arrow RI (fun m => Arrow RI (fun n => RD (m∣n)))) Int.decidableDvd intDvdCode ρ :=
  int_dec (· ∣ ·) Int.decidableDvd intDvd_body ρ

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.int_decEq
set_option linter.hashCommand false in
#print axioms BitXCode.int_decidableDvd
