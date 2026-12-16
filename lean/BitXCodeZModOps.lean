module

public import BitXCodeZModArith
public import BitXCodeNatXgcd
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! Modular inversion uses the first signed Bézout coefficient even if
the element is not a unit. Only field division takes a primality witness. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

theorem intSign_eval {a : ℤ} {x ρ : T} (hx : Eval x ρ (integer a)) :
    Eval (.app signCode x) ρ (integer a.sign) := by
  obtain ⟨v,h,rfl⟩ := (int_sign ρ).app (show Realizes RI a x ρ from ⟨_,hx,rfl⟩)
  exact h

def zmodInvBody (n a : T) : T :=
  .branch n (.app signCode a) (zmodIntCastBody n (.fst (.app (.app xgcdCode a) n)))

def zmodInvCode : T := .lam (.lam (zmodInvBody (.fst .outer) .arg))

theorem zmodInv_body {n : ℕ} {a : ZMod n} {x y ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) : Eval (zmodInvBody x y) ρ (residue n (a⁻¹)) := by
  cases n with
  | zero => exact .no hx (intSign_eval hy)
  | succ n =>
    exact .positive hx (Nat.succ_pos n) (zmodIntCast_body hx (xgcd_eval hy hx).left)

theorem zmod_inv (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RZ n) (fun _=>RZ n))) ZMod.inv zmodInvCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,zmodInv_body (a:=a) (Eval.left .outer) .arg,rfl⟩

def zmodDivCode : T :=
  let n := T.fst (.snd (.snd (.snd (.snd .outer))))
  .lam (.lam (.lam (.lam (zmodMulBody n (.fst .outer) (zmodInvBody n .arg)))))

theorem zmod_div (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (Erased (Fact n.Prime)) (fun _=>
      Arrow (RZ n) (fun _=>Arrow (RZ n) (fun _=>RZ n)))))
      (fun (n : ℕ) (_ : Fact n.Prime) (a b : ZMod n) => a / b) zmodDivCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  intro hn h _
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  refine ⟨residue n (a / b),?_,rfl⟩
  rw [div_eq_mul_inv]
  exact zmodMul_body (a:=a) (b:=b⁻¹)
    (Eval.left (Eval.right (Eval.right (Eval.right (Eval.right .outer)))))
    (Eval.left .outer) (zmodInv_body (a:=b)
      (Eval.left (Eval.right (Eval.right (Eval.right (Eval.right .outer))))) .arg)

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.zmod_inv
set_option linter.hashCommand false in
#print axioms BitXCode.zmod_div
