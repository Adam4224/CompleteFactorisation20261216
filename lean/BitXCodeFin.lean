module

public import BitXCodeZModArith

@[expose] public section

/-! Finite ordinals contain only the binary value. Equality, comparisons
and bound changes need no run-time bound. Arithmetic takes the modulus. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

theorem fin_succ (n : ℕ) (ρ : T) :
    Realizes (Arrow (RF n) (fun _=>RF (n+1))) (@Fin.succ n) succCode ρ := by
  obtain ⟨v,h,hv⟩ := nat_succ ρ
  exact ⟨v,h,fun a x hx=>hv a.val x hx⟩

theorem fin_last (ρ : T) :
    Realizes (Arrow RN (fun n=>RF (n+1))) Fin.last (.lam .arg) ρ := by
  apply Realizes.lam
  exact fun _ _ h=>⟨_,.arg,h⟩

theorem fin_castSucc (n : ℕ) (ρ : T) :
    Realizes (Arrow (RF n) (fun _=>RF (n+1))) (@Fin.castSucc n) (.lam .arg) ρ := by
  apply Realizes.lam
  exact fun _ _ h=>⟨_,.arg,h⟩

theorem fin_castAdd (n : ℕ) (ρ : T) :
    Realizes (Arrow RN (fun m=>Arrow (RF n) (fun _=>RF (n+m))))
      (@Fin.castAdd n) (.lam (.lam .arg)) ρ := by
  apply Realizes.lam
  intro m x _
  apply Realizes.lam
  exact fun _ _ h=>⟨_,.arg,h⟩

theorem fin_castLT (n m : ℕ) (ρ : T) :
    Realizes (Arrow (RF m) (fun a=>Arrow (Erased (a.val<n)) (fun _=>RF n)))
      (@Fin.castLT n m) (.lam (.lam (.fst .outer))) ρ := by
  apply Realizes.lam
  intro a x h
  apply Realizes.lam
  exact fun _ _ _=>⟨_,Eval.left .outer,h⟩

theorem fin_castLE (n m : ℕ) (ρ : T) :
    Realizes (Arrow (Erased (n≤m)) (fun _=>Arrow (RF n) (fun _=>RF m)))
      (@Fin.castLE n m) (.lam (.lam .arg)) ρ := by
  apply Realizes.lam
  intro eq x _
  apply Realizes.lam
  exact fun _ _ h=>⟨_,.arg,h⟩

theorem fin_cast (n m : ℕ) (ρ : T) :
    Realizes (Arrow (Erased (n=m)) (fun _=>Arrow (RF n) (fun _=>RF m)))
      (@Fin.cast n m) (.lam (.lam .arg)) ρ := by
  apply Realizes.lam
  intro eq x _
  apply Realizes.lam
  exact fun _ _ h=>⟨_,.arg,h⟩

theorem fin_natAdd (m : ℕ) (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF m) (fun _=>RF (n+m))))
      (@Fin.natAdd m) (.lam (.lam (.app (.app addCode (.fst .outer)) .arg))) ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,add_eval (Eval.left .outer) .arg,rfl⟩

theorem fin_subNat (n : ℕ) (ρ : T) :
    Realizes (Arrow RN (fun m=>Arrow (RF (n+m)) (fun a=>Arrow (Erased (m≤a.val)) (fun _=>RF n))))
      (@Fin.subNat n) (.lam (.lam (.lam (.app (.app subCode (.fst .outer)) (.fst (.snd (.snd .outer))))))) ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  intro h z _
  exact ⟨_,sub_eval (Eval.left .outer) (Eval.left (Eval.right (Eval.right .outer))),rfl⟩

theorem fin_modNat (m : ℕ) (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF (m*n)) (fun _=>RF n)))
      (@Fin.modNat m) (.lam (.lam (.app (.app modCode .arg) (.fst .outer)))) ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,mod_eval .arg (Eval.left .outer),rfl⟩

theorem fin_divNat (m : ℕ) (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF (m*n)) (fun _=>RF m)))
      (@Fin.divNat m) (.lam (.lam (.app (.app divCode .arg) (.fst .outer)))) ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,div_eval .arg (Eval.left .outer),rfl⟩


theorem fin_decLt (n : ℕ) (ρ : T) :
    Realizes (Arrow (RF n) (fun a=>Arrow (RF n) (fun b=>RD (a<b))))
      (@Fin.decLt n) (.lam (.lam (.app (.app ltCode (.fst .outer)) .arg))) ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro b y rfl
  refine ⟨_,lt_eval (Eval.left .outer) .arg,?_⟩
  rfl

theorem fin_decLe (n : ℕ) (ρ : T) :
    Realizes (Arrow (RF n) (fun a=>Arrow (RF n) (fun b=>RD (a≤b))))
      (@Fin.decLe n) (.lam (.lam (.app (.app leCode (.fst .outer)) .arg))) ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro b y rfl
  refine ⟨_,le_eval (Eval.left .outer) .arg,?_⟩
  rfl

theorem fin_decEq (n : ℕ) (ρ : T) :
    Realizes (Arrow (RF n) (fun a=>Arrow (RF n) (fun b=>RD (a=b))))
      (@instDecidableEqFin n) (.lam (.lam (.app (.app eqCode (.fst .outer)) .arg))) ρ := by
  apply Realizes.lam
  rintro a x rfl
  apply Realizes.lam
  rintro b y rfl
  refine ⟨_,eq_eval (Eval.left .outer) .arg,?_⟩
  exact congrArg T.bit (decide_eq_decide.mpr Fin.ext_iff.symm)


theorem fin_ofNat (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (Erased (NeZero n)) (fun _=>Arrow RN (fun _=>RF n))))
      (@Fin.ofNat) (ternaryZ (fun n _ a=>.app (.app modCode a) n)) ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  intro hn h _
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,mod_eval .arg (Eval.left (Eval.right (Eval.right .outer))),rfl⟩

theorem fin_internalOfNat (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (Erased (0<n)) (fun _=>Arrow RN (fun _=>RF n))))
      (@Fin.Internal.ofNat) (ternaryZ (fun n _ a=>.app (.app modCode a) n)) ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  intro hn h _
  apply Realizes.lam
  rintro a y rfl
  exact ⟨_,mod_eval .arg (Eval.left (Eval.right (Eval.right .outer))),rfl⟩

theorem fin_intCast (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (Erased (NeZero n)) (fun _=>Arrow RI (fun _=>RF n))))
      (@Fin.intCast) (ternaryZ (fun n _ a=>zmodIntCastBody n a)) ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  intro hn h _
  apply Realizes.lam
  rintro a y rfl
  cases n with
  | zero => exact (hn.out rfl).elim
  | succ n => exact ⟨_,zmodIntCast_body (Eval.left (Eval.right (Eval.right .outer))) .arg,rfl⟩

theorem fin_neg (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF n) (fun _=>RF n)))
      (fun (n : ℕ) (a : Fin n) => -a) zmodNegCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  cases n with
  | zero => exact Fin.elim0 a
  | succ n => exact ⟨_,zmodNeg_body (n:=n+1) (a:=a) (Eval.left .outer) .arg,rfl⟩

theorem fin_add (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF n) (fun _=>Arrow (RF n) (fun _=>RF n))))
      (@Fin.add) zmodAddCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  cases n with
  | zero => exact Fin.elim0 a
  | succ n => exact ⟨_,zmodAdd_body (n:=n+1) (a:=a) (b:=b)
      (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer) .arg,rfl⟩

theorem fin_mul (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF n) (fun _=>Arrow (RF n) (fun _=>RF n))))
      (@Fin.mul) zmodMulCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  cases n with
  | zero => exact Fin.elim0 a
  | succ n => exact ⟨_,zmodMul_body (n:=n+1) (a:=a) (b:=b)
      (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer) .arg,rfl⟩

theorem fin_sub (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF n) (fun _=>Arrow (RF n) (fun _=>RF n))))
      (@Fin.sub) zmodSubCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  cases n with
  | zero => exact Fin.elim0 a
  | succ n => exact ⟨_,zmodSub_body (n:=n+1) (a:=a) (b:=b)
      (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer) .arg,rfl⟩

theorem fin_pow (ρ : T) :
    Realizes (Arrow RN (fun n=>Arrow (RF n) (fun _=>Arrow RN (fun _=>RF n))))
      (@Fin.npow) zmodPowCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  apply Realizes.lam
  rintro a y rfl
  apply Realizes.lam
  rintro b z rfl
  cases n with
  | zero => exact Fin.elim0 a
  | succ n => exact ⟨_,zmodPow_body (n:=n+1) (a:=a) (b:=b)
      (Eval.left (Eval.right (Eval.right .outer))) (Eval.left .outer) .arg,rfl⟩

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.fin_cast
set_option linter.hashCommand false in
#print axioms BitXCode.fin_pow
