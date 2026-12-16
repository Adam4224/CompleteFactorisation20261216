module

public import BitXCodeIntOps
public import Mathlib.Data.Int.GCD

@[expose] public section

/-! Euclidean reduction with signed Bézout coefficients. Each recursive
call consumes a smaller first remainder. The two rows are kept together
to make the base case and the register shift projections. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

def bezRow (a : ℕ × ℤ × ℤ) : T := .pair (num a.1) (.pair (integer a.2.1) (integer a.2.2))

def xgcdStep (q s s' : T) : T := .app (.app intSubCode s') (.app (.app intMulCode q) s)

def xgcdLoop : T :=
  let a := T.fst .arg
  let b := T.snd .arg
  let r := T.fst a
  let u := T.fst b
  let q := T.mk (.literal (.bit false)) (.app (.app divCode u) r)
  let s := xgcdStep q (.fst (.snd a)) (.fst (.snd b))
  let t := xgcdStep q (.snd (.snd a)) (.snd (.snd b))
  .branch r b (.app .self (.mk (.mk (.app (.app modCode u) r) (.mk s t)) a))

abbrev XFrame (ρ : T) (r : ℕ) (s t : ℤ) (u : ℕ) (v w : ℤ) :=
  T.pair (.pair (bezRow (r,s,t)) (bezRow (u,v,w))) (.pair xgcdLoop ρ)

theorem xgcd_loop (ρ : T) (r : ℕ) (s t : ℤ) (u : ℕ) (v w : ℤ) :
    Eval xgcdLoop (XFrame ρ r s t u v w) (bezRow (Nat.xgcdAux r s t u v w)) := by
  induction r using Nat.strong_induction_on generalizing s t u v w with
  | ind r ih =>
    have a : Eval (.fst .arg) (XFrame ρ r s t u v w) (bezRow (r,s,t)) := Eval.left .arg
    have b : Eval (.snd .arg) (XFrame ρ r s t u v w) (bezRow (u,v,w)) := Eval.right .arg
    by_cases h : r=0
    · subst r
      rw [Nat.xgcd_zero_left]
      exact .no (Eval.zero a.left) b
    have pos := Nat.pos_of_ne_zero h
    have q := (div_eval b.left a.left).wrapPos
    have sv := intSub_eval b.right.left (intMul_eval q a.right.left)
    have tw := intSub_eval b.right.right (intMul_eval q a.right.right)
    rw [Nat.xgcdAux_rec pos]
    exact .positive a.left pos (.app .self (.mk (.mk (mod_eval b.left a.left) (.mk sv tw)) a)
      (ih (u%r) (Nat.mod_lt u pos) _ _ _ _ _))

def xgcdBody : T :=
  let a := T.mk (.fst .arg) (.literal (.pair (integer 1) (integer 0)))
  let b := T.mk (.snd .arg) (.literal (.pair (integer 0) (integer 1)))
  .snd (.app (.lam xgcdLoop) (.mk a b))

def xgcdCode := binary xgcdBody

theorem xgcd_body (ρ : T) (m n : ℕ) :
    Eval xgcdBody (Frame xgcdBody ρ m n) (.pair (integer (Nat.gcdA m n)) (integer (Nat.gcdB m n))) :=
  Eval.right (.app .lam (.mk (.mk .first .literal) (.mk .second .literal)) (xgcd_loop _ m 1 0 n 0 1))

theorem xgcd_eval {x y ρ : T} {m n : ℕ} (hx : Eval x ρ (num m)) (hy : Eval y ρ (num n)) :
    Eval (.app (.app xgcdCode x) y) ρ (.pair (integer (Nat.gcdA m n)) (integer (Nat.gcdB m n))) :=
  two_eval (fun cap => xgcd_body cap m n) hx hy

theorem nat_xgcd (ρ : T) :
    Realizes (Arrow RN (fun _=>Arrow RN (fun _=>RP RI RI))) Nat.xgcd xgcdCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (xgcd_body _ m n),_,_,rfl,rfl,rfl⟩

def gcdACode : T := .lam (.lam (.fst (.app (.app xgcdCode (.fst .outer)) .arg)))

theorem nat_gcdA (ρ : T) :
    Realizes (Arrow RN (fun _=>Arrow RN (fun _=>RI))) Nat.gcdA gcdACode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,(xgcd_eval (Eval.left .outer) .arg).left,rfl⟩

def intGcdABody : T :=
  let a := T.fst .arg
  let b := T.snd .arg
  let z := T.fst (.app (.app xgcdCode (.app absCode a)) (.app absCode b))
  .branch (.fst a) z (.app intNegCode z)

theorem intGcdA_body (ρ : T) (m n : ℤ) :
    Eval intGcdABody (SignedFrame intGcdABody ρ m n) (integer (Int.gcdA m n)) := by
  have a := Eval.firstInt (body:=intGcdABody) (ρ:=ρ) (m:=m) (n:=n)
  have b := Eval.secondInt (body:=intGcdABody) (ρ:=ρ) (m:=m) (n:=n)
  have h := (xgcd_eval (abs_eval a) (abs_eval b)).left
  cases m with
  | ofNat k => exact .no a.left h
  | negSucc k => exact .yes a.left (intNeg_eval h)

theorem int_gcdA (ρ : T) : Realizes RI₂ Int.gcdA (binary intGcdABody) ρ :=
  binary_int intGcdA_body ρ

def gcdBCode : T := .lam (.lam (.snd (.app (.app xgcdCode (.fst .outer)) .arg)))

theorem nat_gcdB (ρ : T) :
    Realizes (Arrow RN (fun _=>Arrow RN (fun _=>RI))) Nat.gcdB gcdBCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,(xgcd_eval (Eval.left .outer) .arg).right,rfl⟩

def intGcdBBody : T :=
  let a := T.fst .arg
  let b := T.snd .arg
  let z := T.snd (.app (.app xgcdCode (.app absCode a)) (.app absCode b))
  .branch (.fst b) z (.app intNegCode z)

theorem intGcdB_body (ρ : T) (m n : ℤ) :
    Eval intGcdBBody (SignedFrame intGcdBBody ρ m n) (integer (Int.gcdB m n)) := by
  have a := Eval.firstInt (body:=intGcdBBody) (ρ:=ρ) (m:=m) (n:=n)
  have b := Eval.secondInt (body:=intGcdBBody) (ρ:=ρ) (m:=m) (n:=n)
  have h := (xgcd_eval (abs_eval a) (abs_eval b)).right
  cases n with
  | ofNat k => exact .no b.left h
  | negSucc k => exact .yes b.left (intNeg_eval h)

theorem int_gcdB (ρ : T) : Realizes RI₂ Int.gcdB (binary intGcdBBody) ρ :=
  binary_int intGcdB_body ρ

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_xgcd
set_option linter.hashCommand false in
#print axioms BitXCode.int_gcdA
