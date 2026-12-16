module

public import BitXCodeNatOps

@[expose] public section

/-! Signed integers. One tag distinguishes the two Lean constructors,
with a canonical natural as their payload. This avoids negative zero. -/
namespace BitXCode
set_option autoImplicit false
universe u

def integer : ℤ → T
  | .ofNat n => .pair (.bit false) (num n)
  | .negSucc n => .pair (.bit true) (num n)

abbrev RI : Rel ℤ := fun z v => v=integer z

def ofNatCode : T := .lam (.mk (.literal (.bit false)) .arg)
def negSuccCode : T := .lam (.mk (.literal (.bit true)) .arg)

theorem int_literal (ρ : T) (z : ℤ) : Realizes RI z (.literal (integer z)) ρ :=
  ⟨_,.literal,rfl⟩

theorem int_ofNat (ρ : T) : Realizes (Arrow RN (fun _ => RI)) Int.ofNat ofNatCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,.mk .literal .arg,rfl⟩

theorem int_negSucc (ρ : T) : Realizes (Arrow RN (fun _ => RI)) Int.negSucc negSuccCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,.mk .literal .arg,rfl⟩

def intRecBody : T :=
  let pos := T.fst (.snd (.snd .outer))
  let neg := T.fst .outer
  .branch (.fst .arg) (.app pos (.snd .arg)) (.app neg (.snd .arg))

def intRecCode : T := .lam (.lam (.lam intRecBody))

theorem int_rec {motive : ℤ → Sort u} (R : ∀ z, Rel (motive z)) (ρ : T) :
    Realizes (Arrow (Arrow RN (fun n => R (.ofNat n))) (fun _ =>
      Arrow (Arrow RN (fun n => R (.negSucc n))) (fun _ => Arrow RI R)))
      (@Int.rec motive) intRecCode ρ := by
  apply Realizes.lam
  intro pos p hp
  apply Realizes.lam
  intro neg q hq
  apply Realizes.lam
  rintro z x rfl
  cases z with
  | ofNat n =>
    obtain ⟨v,ap,rv⟩ := hp n _ rfl
    exact ⟨v,.no (Eval.left .arg)
      (ap.run (Eval.left (Eval.right (Eval.right .outer))) (Eval.right .arg)),rv⟩
  | negSucc n =>
    obtain ⟨v,ap,rv⟩ := hq n _ rfl
    exact ⟨v,.yes (Eval.left .arg) (ap.run (Eval.left .outer) (Eval.right .arg)),rv⟩

def negOfNatCode : T :=
  .lam (.branch .arg (.literal (integer 0)) (.mk (.literal (.bit true)) (.app predCode .arg)))

theorem negOfNat_eval {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.app negOfNatCode x) ρ (integer (Int.negOfNat n)) := by
  refine .app .lam h ?_
  cases n with
  | zero => exact .no (Eval.zero .arg) .literal
  | succ n => exact Eval.positive .arg (Nat.succ_pos n) (.mk .literal (pred_eval .arg))

theorem int_negOfNat (ρ : T) : Realizes (Arrow RN (fun _=>RI)) Int.negOfNat negOfNatCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  cases n with
  | zero => exact ⟨_,.no (Eval.zero .arg) .literal,rfl⟩
  | succ n => exact ⟨_,Eval.positive .arg (Nat.succ_pos n) (.mk .literal (pred_eval .arg)),rfl⟩

def intNegBody : T :=
  .branch (.fst .arg) (.app negOfNatCode (.snd .arg))
    (.mk (.literal (.bit false)) (.app succCode (.snd .arg)))

def intNegCode : T := .lam intNegBody

theorem intNeg_body (ρ : T) (z : ℤ) :
    Eval intNegBody (.pair (integer z) (.pair intNegBody ρ)) (integer (-z)) := by
  cases z with
  | ofNat n => exact .no (Eval.left .arg) (negOfNat_eval (Eval.right .arg))
  | negSucc n => exact .yes (Eval.left .arg) (.mk .literal (succ_eval (Eval.right .arg)))

theorem intNeg_eval {x ρ : T} {z : ℤ} (h : Eval x ρ (integer z)) :
    Eval (.app intNegCode x) ρ (integer (-z)) := .app .lam h (intNeg_body ρ z)

theorem int_neg (ρ : T) : Realizes (Arrow RI (fun _=>RI)) Int.neg intNegCode ρ := by
  apply Realizes.lam
  rintro z x rfl
  exact ⟨_,intNeg_body ρ z,rfl⟩

def absBody : T := .branch (.fst .arg) (.snd .arg) (.app succCode (.snd .arg))
def absCode : T := .lam absBody

theorem abs_body (ρ : T) (z : ℤ) :
    Eval absBody (.pair (integer z) (.pair absBody ρ)) (num z.natAbs) := by
  cases z with
  | ofNat n => exact .no (Eval.left .arg) (Eval.right .arg)
  | negSucc n => exact .yes (Eval.left .arg) (succ_eval (Eval.right .arg))

theorem abs_eval {x ρ : T} {z : ℤ} (h : Eval x ρ (integer z)) :
    Eval (.app absCode x) ρ (num z.natAbs) := .app .lam h (abs_body ρ z)

theorem int_natAbs (ρ : T) : Realizes (Arrow RI (fun _=>RN)) Int.natAbs absCode ρ := by
  apply Realizes.lam
  rintro z x rfl
  exact ⟨_,abs_body ρ z,rfl⟩

def toNatCode : T := .lam (.branch (.fst .arg) (.snd .arg) (.literal (num 0)))

theorem int_toNat (ρ : T) : Realizes (Arrow RI (fun _=>RN)) Int.toNat toNatCode ρ := by
  apply Realizes.lam
  rintro z x rfl
  cases z with
  | ofNat n => exact ⟨_,.no (Eval.left .arg) (Eval.right .arg),rfl⟩
  | negSucc n => exact ⟨_,.yes (Eval.left .arg) .literal,rfl⟩

def signCode : T := .lam (.branch (.fst .arg)
  (.branch (.snd .arg) (.literal (integer 0)) (.literal (integer 1))) (.literal (integer (-1))))

theorem int_sign (ρ : T) : Realizes (Arrow RI (fun _=>RI)) Int.sign signCode ρ := by
  apply Realizes.lam
  rintro z x rfl
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨_,.no (Eval.left .arg) (.no (Eval.zero (Eval.right .arg)) .literal),rfl⟩
    | succ n => exact ⟨_,.no (Eval.left .arg)
        (Eval.positive (Eval.right .arg) (Nat.succ_pos n) .literal),rfl⟩
  | negSucc n => exact ⟨_,.yes (Eval.left .arg) .literal,rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.int_rec
set_option linter.hashCommand false in
#print axioms BitXCode.int_neg
