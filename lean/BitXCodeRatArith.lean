module

public import BitXCodeRat

@[expose] public section

/-! Numerator and denominator arithmetic with one reduction per result.
All temporary cross-products are on signed binary integers. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

def scaled (a b : T) : T :=
  .app (.app intMulCode (.fst a)) (.mk (.literal (.bit false)) (.snd b))

theorem scaled_eval {a b : Rat} {x y ρ : T} (hx : Eval x ρ (rational a))
    (hy : Eval y ρ (rational b)) : Eval (scaled x y) ρ (integer (a.num * b.den)) :=
  intMul_eval hx.left hy.right.wrapPos

def crossBody (op : T) : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  .app (.app mkRatCode (.app (.app op (scaled x y)) (scaled y x)))
    (.app (.app mulCode (.snd x)) (.snd y))

def ratAddCode := binary (crossBody intAddCode)
def ratSubCode := binary (crossBody intSubCode)

theorem ratAdd_body (ρ : T) (a b : Rat) :
    Eval (crossBody intAddCode) (RatFrame (crossBody intAddCode) ρ a b) (rational (a+b)) := by
  rw [Rat.add_def']
  exact mkRat_eval (intAdd_eval (scaled_eval .firstRat .secondRat) (scaled_eval .secondRat .firstRat))
    (mul_eval (Eval.right .firstRat) (Eval.right .secondRat))

theorem ratSub_body (ρ : T) (a b : Rat) :
    Eval (crossBody intSubCode) (RatFrame (crossBody intSubCode) ρ a b) (rational (a-b)) := by
  rw [Rat.sub_def']
  exact mkRat_eval (intSub_eval (scaled_eval .firstRat .secondRat) (scaled_eval .secondRat .firstRat))
    (mul_eval (Eval.right .firstRat) (Eval.right .secondRat))

theorem rat_add (ρ : T) : Realizes RQ₂ Rat.add ratAddCode ρ := binary_rat ratAdd_body ρ
theorem rat_sub (ρ : T) : Realizes RQ₂ Rat.sub ratSubCode ρ := binary_rat ratSub_body ρ

def ratMulBody : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  .app (.app mkRatCode (.app (.app intMulCode (.fst x)) (.fst y)))
    (.app (.app mulCode (.snd x)) (.snd y))

def ratMulCode := binary ratMulBody

theorem ratMul_body (ρ : T) (a b : Rat) :
    Eval ratMulBody (RatFrame ratMulBody ρ a b) (rational (a*b)) := by
  rw [Rat.mul_def']
  exact mkRat_eval (intMul_eval (Eval.left .firstRat) (Eval.left .secondRat))
    (mul_eval (Eval.right .firstRat) (Eval.right .secondRat))

theorem ratMul_eval {a b : Rat} {x y ρ : T} (hx : Eval x ρ (rational a))
    (hy : Eval y ρ (rational b)) : Eval (.app (.app ratMulCode x) y) ρ (rational (a*b)) :=
  two_eval (fun cap=>ratMul_body cap a b) hx hy

theorem rat_mul (ρ : T) : Realizes RQ₂ Rat.mul ratMulCode ρ := binary_rat ratMul_body ρ

def ratNegCode : T := .lam (.mk (.app intNegCode (.fst .arg)) (.snd .arg))

theorem rat_neg (ρ : T) : Realizes (Arrow RQ (fun _=>RQ)) Rat.neg ratNegCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  exact ⟨_,.mk (intNeg_eval (Eval.left .arg)) (Eval.right .arg),rfl⟩

def ratInvBody : T :=
  .app (.app divIntCode (.mk (.literal (.bit false)) (.snd .arg))) (.fst .arg)

def ratInvCode := T.lam ratInvBody

theorem ratInv_body (ρ : T) (a : Rat) :
    Eval ratInvBody (.pair (rational a) (.pair ratInvBody ρ)) (rational (a⁻¹)) := by
  rw [Rat.inv_def]
  exact divInt_eval (Eval.wrapPos (Eval.right .arg)) (Eval.left .arg)

theorem ratInv_eval {a : Rat} {x ρ : T} (hx : Eval x ρ (rational a)) :
    Eval (.app ratInvCode x) ρ (rational (a⁻¹)) := .app .lam hx (ratInv_body _ _)

theorem rat_inv (ρ : T) : Realizes (Arrow RQ (fun _=>RQ)) Rat.inv ratInvCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  exact ⟨_,ratInv_body _ _,rfl⟩

def ratDivBody : T := .app (.app ratMulCode (.fst .arg)) (.app ratInvCode (.snd .arg))
def ratDivCode := binary ratDivBody

theorem ratDiv_body (ρ : T) (a b : Rat) :
    Eval ratDivBody (RatFrame ratDivBody ρ a b) (rational (a/b)) :=
  ratMul_eval .firstRat (ratInv_eval .secondRat)

theorem rat_div (ρ : T) : Realizes RQ₂ Rat.div ratDivCode ρ := binary_rat ratDiv_body ρ

def ratPowBody : T :=
  let x := T.fst .arg
  let n := T.snd .arg
  .mk (.app (.app intPowCode (.fst x)) n) (.app (.app powCode (.snd x)) n)

def ratPowCode := binary ratPowBody

theorem ratPow_body (ρ : T) (a : Rat) (n : ℕ) :
    Eval ratPowBody (PairFrame ratPowBody ρ (rational a) (num n)) (rational (a^n)) :=
  .mk (two_eval (fun cap => intPow_body cap a.num n) (Eval.left (Eval.left .arg)) (Eval.right .arg))
    (pow_eval (Eval.right (Eval.left .arg)) (Eval.right .arg))

theorem ratPow_eval {a : Rat} {n : ℕ} {x y ρ : T} (hx : Eval x ρ (rational a))
    (hy : Eval y ρ (num n)) : Eval (.app (.app ratPowCode x) y) ρ (rational (a^n)) :=
  two_eval (fun cap=>ratPow_body cap a n) hx hy

theorem rat_pow (ρ : T) : Realizes (Arrow RQ (fun _=>Arrow RN (fun _=>RQ))) Rat.pow ratPowCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (ratPow_body _ a n),rfl⟩

def ratZpowBody : T :=
  let x := T.fst .arg
  let n := T.snd .arg
  let z := T.app (.app ratPowCode x) (.app absCode n)
  .branch (.fst n) z (.app ratInvCode z)

def ratZpowCode := binary ratZpowBody

theorem ratZpow_body (ρ : T) (a : Rat) (n : ℤ) :
    Eval ratZpowBody (PairFrame ratZpowBody ρ (rational a) (integer n)) (rational (a^n)) := by
  have x : Eval (.fst .arg) (PairFrame ratZpowBody ρ (rational a) (integer n)) (rational a) := Eval.left .arg
  have y : Eval (.snd .arg) (PairFrame ratZpowBody ρ (rational a) (integer n)) (integer n) := Eval.right .arg
  have z := ratPow_eval x (abs_eval y)
  cases n with
  | ofNat k => exact .no y.left z
  | negSucc k => exact .yes y.left (ratInv_eval z)

theorem rat_zpow (ρ : T) : Realizes (Arrow RQ (fun _=>Arrow RI (fun _=>RQ))) Rat.zpow ratZpowCode ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (ratZpow_body _ a n),rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.rat_add
set_option linter.hashCommand false in
#print axioms BitXCode.rat_zpow
