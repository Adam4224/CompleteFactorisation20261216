module

public import BitXCodeZMod

@[expose] public section

/-! Binary ring operations, using modular exponentiation directly on
positive moduli. No unreduced power is formed on that branch. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

def zmodNegBody (n a : T) : T :=
  .branch n (.app intNegCode a) (.app (.app modCode (.app (.app subCode n) a)) n)

theorem zmodNeg_body {n : ℕ} {a : ZMod n} {x y ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) : Eval (zmodNegBody x y) ρ (residue n (-a)) := by
  cases n with
  | zero => exact .no hx (intNeg_eval hy)
  | succ n => exact .positive hx (Nat.succ_pos n) (mod_eval (sub_eval hx hy) hx)

def zmodNegCode : T := .lam (.lam (zmodNegBody (.fst .outer) .arg))

theorem zmod_neg (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RZ n) (fun _=>RZ n)))
      (fun (n : ℕ) (a : ZMod n) => -a) zmodNegCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,zmodNeg_body (a:=a) (Eval.left .outer) .arg,rfl⟩

def ternaryZ (body : T → T → T → T) : T :=
  .lam (.lam (.lam (body (.fst (.snd (.snd .outer))) (.fst .outer) .arg)))

abbrev RZ₂ := Arrow RN (fun n=>Arrow (RZ n) (fun _=>Arrow (RZ n) (fun _=>RZ n)))

theorem binary_zmod {body : T → T → T → T} {op : ∀ n, ZMod n → ZMod n → ZMod n}
    (proof : ∀ {n : ℕ} {a b : ZMod n} {x y z ρ : T},
      Eval x ρ (num n) → Eval y ρ (residue n a) → Eval z ρ (residue n b) →
        Eval (body x y z) ρ (residue n (op n a b))) (ρ : T) :
    Realizes RZ₂ op (ternaryZ body) ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  exact ⟨_,proof (a:=a) (b:=b) (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer) .arg,rfl⟩

def zmodAddBody (n a b : T) : T :=
  .branch n (.app (.app intAddCode a) b)
    (.app (.app modCode (.app (.app addCode a) b)) n)

theorem zmodAdd_body {n : ℕ} {a b : ZMod n} {x y z ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) (hz : Eval z ρ (residue n b)) :
    Eval (zmodAddBody x y z) ρ (residue n (a+b)) := by
  cases n with
  | zero => exact .no hx (intAdd_eval hy hz)
  | succ n => exact .positive hx (Nat.succ_pos n) (mod_eval (add_eval hy hz) hx)

def zmodAddCode := ternaryZ zmodAddBody

theorem zmod_add (ρ : T) :
    Realizes RZ₂ (fun (n : ℕ) (a b : ZMod n) => a+b) zmodAddCode ρ :=
  binary_zmod zmodAdd_body ρ

def zmodSubBody (n a b : T) : T :=
  .branch n (.app (.app intSubCode a) b)
    (.app (.app modCode (.app (.app addCode (.app (.app subCode n) b)) a)) n)

theorem zmodSub_body {n : ℕ} {a b : ZMod n} {x y z ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) (hz : Eval z ρ (residue n b)) :
    Eval (zmodSubBody x y z) ρ (residue n (a-b)) := by
  cases n with
  | zero => exact .no hx (intSub_eval hy hz)
  | succ n => exact .positive hx (Nat.succ_pos n) (mod_eval (add_eval (sub_eval hx hz) hy) hx)

def zmodSubCode := ternaryZ zmodSubBody

theorem zmod_sub (ρ : T) :
    Realizes RZ₂ (fun (n : ℕ) (a b : ZMod n) => a-b) zmodSubCode ρ :=
  binary_zmod zmodSub_body ρ

def zmodMulBody (n a b : T) : T :=
  .branch n (.app (.app intMulCode a) b)
    (.app (.app modCode (.app (.app mulCode a) b)) n)

theorem zmodMul_body {n : ℕ} {a b : ZMod n} {x y z ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) (hz : Eval z ρ (residue n b)) :
    Eval (zmodMulBody x y z) ρ (residue n (a*b)) := by
  cases n with
  | zero => exact .no hx (intMul_eval hy hz)
  | succ n => exact .positive hx (Nat.succ_pos n) (mod_eval (mul_eval hy hz) hx)

def zmodMulCode := ternaryZ zmodMulBody

theorem zmod_mul (ρ : T) :
    Realizes RZ₂ (fun (n : ℕ) (a b : ZMod n) => a*b) zmodMulCode ρ :=
  binary_zmod zmodMul_body ρ

def zmodPowBody (n a b : T) : T :=
  .branch n (.app (.app intPowCode a) b) (.app (.lam powModLoop) (.mk a (.mk b n)))

theorem zmodPow_body {n : ℕ} {a : ZMod n} {b : ℕ} {x y z ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) (hz : Eval z ρ (num b)) :
    Eval (zmodPowBody x y z) ρ (residue n (a^b)) := by
  cases n with
  | zero => exact .no hx (two_eval (fun cap=>intPow_body cap a b) hy hz)
  | succ n =>
    exact .positive hx (Nat.succ_pos n) (.app .lam (.mk hy (.mk hz hx)) (powMod_loop _ a.val b (n+1)))

def zmodPowCode := ternaryZ zmodPowBody

theorem zmod_pow (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RZ n) (fun _=>Arrow RN (fun _=>RZ n))))
      (fun (n : ℕ) (a : ZMod n) (b : ℕ) => a^b) zmodPowCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  exact ⟨_,zmodPow_body (a:=a) (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer) .arg,rfl⟩

def zmodEqBody (n a b : T) : T :=
  .branch n (.app (.app intEqCode a) b) (.app (.app eqCode a) b)

theorem zmodEq_body {n : ℕ} {a b : ZMod n} {x y z ρ : T} (hx : Eval x ρ (num n))
    (hy : Eval y ρ (residue n a)) (hz : Eval z ρ (residue n b)) :
    Eval (zmodEqBody x y z) ρ (.bit (decide (a=b))) := by
  cases n with
  | zero =>
    exact .no hx (intEq_eval hy hz)
  | succ n =>
    rw [decide_eq_decide.mpr (show a=b ↔ a.val=b.val from Fin.ext_iff)]
    exact .positive hx (Nat.succ_pos n) (eq_eval hy hz)

def zmodEqCode := ternaryZ zmodEqBody

theorem zmod_decEq (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RZ n) (fun a=>Arrow (RZ n) (fun b=>RD (a=b)))))
      ZMod.decidableEq zmodEqCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  exact ⟨_,zmodEq_body (a:=a) (b:=b) (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer) .arg,rfl⟩

theorem zmod_zero (ρ : T) :
    Realizes (Arrow RN (fun n=>RZ n)) (fun n => (0 : ZMod n))
      (.lam (zmodNatCastBody .arg (.literal (num 0)))) ρ := by
  apply Realizes.lam
  rintro n x rfl
  refine ⟨_,zmodNatCast_body .arg (.literal (v:=num 0)),?_⟩
  show residue n (((0 : ℕ)) : ZMod n) = residue n 0
  rw [Nat.cast_zero]

theorem zmod_one (ρ : T) :
    Realizes (Arrow RN (fun n=>RZ n)) (fun n => (1 : ZMod n))
      (.lam (zmodNatCastBody .arg (.literal (num 1)))) ρ := by
  apply Realizes.lam
  rintro n x rfl
  refine ⟨_,zmodNatCast_body .arg (.literal (v:=num 1)),?_⟩
  show residue n (((1 : ℕ)) : ZMod n) = residue n 1
  rw [Nat.cast_one]

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.zmod_pow
set_option linter.hashCommand false in
#print axioms BitXCode.zmod_decEq
