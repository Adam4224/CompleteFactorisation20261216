module

public import BitXCodeIntOps
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

/-! Residues use the signed representation at modulus zero and the Fin
representation otherwise. The modulus is an explicit input to each primitive. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

def residue : (n : ℕ) → ZMod n → T
  | 0,z => integer z
  | _+1,z => num z.val

def RZ (n : ℕ) : Rel (ZMod n) := fun z v => v = residue n z

theorem rz_zero : RZ 0 = RI := rfl
theorem rz_succ (n : ℕ) : RZ (n+1) = RF (n+1) := rfl

theorem zmod_literal (n : ℕ) (ρ : T) (a : ZMod n) :
    Realizes (RZ n) a (.literal (residue n a)) ρ := ⟨_,.literal,rfl⟩

def zmodValCode : T := .lam (.lam (.branch (.fst .outer) (.app absCode .arg) .arg))

theorem zmod_val (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RZ n) (fun _=>RN))) (@ZMod.val) zmodValCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  refine ⟨num a.val,?_,rfl⟩
  cases n with
  | zero => exact .no (Eval.left .outer) (abs_eval .arg)
  | succ n => exact .positive (Eval.left .outer) (Nat.succ_pos n) .arg

def zmodNatCastBody (n a : T) : T :=
  .branch n (.mk (.literal (.bit false)) a) (.app (.app modCode a) n)

def zmodNatCastCode : T := .lam (.lam (zmodNatCastBody (.fst .outer) .arg))

theorem zmodNatCast_body {n a : ℕ} {x y ρ : T} (hx : Eval x ρ (num n)) (hy : Eval y ρ (num a)) :
    Eval (zmodNatCastBody x y) ρ (residue n a) := by
  cases n with
  | zero => exact .no hx hy.wrapPos
  | succ n => exact .positive hx (Nat.succ_pos n) (mod_eval hy hx)

theorem zmod_natCast (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow RN (fun _=>RZ n)))
      (fun (n a : ℕ) => (a : ZMod n)) zmodNatCastCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,zmodNatCast_body (Eval.left .outer) .arg,rfl⟩

def zmodIntCastBody (n a : T) : T :=
  .branch n a (.snd (.app (.app intModCode a) (.mk (.literal (.bit false)) n)))

def zmodIntCastCode : T := .lam (.lam (zmodIntCastBody (.fst .outer) .arg))

theorem zmodIntCast_body {n : ℕ} {a : ℤ} {x y ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (integer a)) : Eval (zmodIntCastBody x y) ρ (residue n a) := by
  cases n with
  | zero => exact .no hx hy
  | succ n =>
    have h := intMod_eval hy hx.wrapPos
    rw [show Int.ofNat (n+1) = ((n+1 : ℕ) : ℤ) by rfl, ← ZMod.val_intCast] at h
    exact .positive hx (Nat.succ_pos n) h.right

theorem zmod_intCast (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow RI (fun _=>RZ n)))
      (fun (n : ℕ) (a : ℤ) => (a : ZMod n)) zmodIntCastCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,zmodIntCast_body (Eval.left .outer) .arg,rfl⟩

def zmodMinBody (n a : T) : T :=
  let z := T.mk (.literal (.bit false)) a
  .branch n a (.branch (.app (.app leCode a) (.snd n))
    (.app (.app intSubCode z) (.mk (.literal (.bit false)) n)) z)

theorem zmodMin_body {n : ℕ} {a : ZMod n} {x y ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) : Eval (zmodMinBody x y) ρ (integer a.valMinAbs) := by
  cases n with
  | zero => exact .no hx hy
  | succ n =>
    change Eval y ρ (num a.val) at hy
    have h := le_eval hy hx.half
    apply Eval.positive hx (Nat.succ_pos n)
    rw [ZMod.valMinAbs]
    split
    · rename_i e
      rw [decide_eq_true e] at h
      exact .yes h hy.wrapPos
    · rename_i e
      rw [decide_eq_false e] at h
      exact .no h (intSub_eval hy.wrapPos hx.wrapPos)

def zmodValMinAbsCode : T := .lam (.lam (zmodMinBody (.fst .outer) .arg))

theorem zmod_valMinAbs (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RZ n) (fun _=>RI)))
      (@ZMod.valMinAbs) zmodValMinAbsCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,zmodMin_body (a:=a) (Eval.left .outer) .arg,rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.zmod_intCast
set_option linter.hashCommand false in
#print axioms BitXCode.zmod_valMinAbs
