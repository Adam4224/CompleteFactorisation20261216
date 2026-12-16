module

public import BitXCodeZModOps

@[expose] public section

/-! The inverse CRT on a pair of coprime moduli. An integer Bézout
linear combination is reduced modulo the product. When one modulus
is zero the other is one, so the integer component is returned as is. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 18000

private theorem crt_inv_eq {m n : ℕ} (h : m.Coprime n) (x : ZMod m) (y : ZMod n) :
    (ZMod.chineseRemainder h).symm (x,y) =
      if m*n=0 then (if m=1 then ZMod.cast y else ZMod.cast x)
      else ((Nat.chineseRemainder h x.val y.val).val : ZMod (m*n)) := rfl

private theorem crt_inv_pos {m n : ℕ} (h : m.Coprime n) (hm : 0<m) (hn : 0<n)
    (x : ZMod m) (y : ZMod n) :
    (ZMod.chineseRemainder h).symm (x,y) =
    (((m : ℤ)*Nat.gcdA m n*y.val+(n : ℤ)*Nat.gcdB m n*x.val : ℤ) : ZMod (m*n)) := by
  have pos := Nat.mul_pos hm hn
  rw [crt_inv_eq,ite_eq_right pos.ne',Nat.chineseRemainder,Nat.chineseRemainder',
    dite_eq_right hm.ne',dite_eq_right hn.ne']
  change (((((m : ℤ)*Nat.gcdA m n*y.val+(n : ℤ)*Nat.gcdB m n*x.val : ℤ) /
    (Nat.gcd m n : ℤ) % (Nat.lcm m n : ℤ)).toNat : ℕ) : ZMod (m*n)) = _
  rw [h.gcd_eq_one,h.lcm_eq_mul,Nat.cast_one,Int.ediv_one,
    ← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr pos.ne')),
    ZMod.intCast_mod]

def crtSum : T :=
  let z := T.fst .arg
  let m := T.fst (.fst (.snd .arg))
  let n := T.snd (.fst (.snd .arg))
  let x := T.fst (.snd (.snd .arg))
  let y := T.snd (.snd (.snd .arg))
  let term := fun (a b c : T) =>
    T.app (.app intMulCode (.app (.app intMulCode (.mk (.literal (.bit false)) a)) b))
      (.mk (.literal (.bit false)) c)
  .app (.app intAddCode (term m (.fst z) y)) (term n (.snd z) x)

def crtInvBody (m n x y : T) : T :=
  let z := T.app (.app xgcdCode m) n
  let t := T.app (.lam crtSum) (.mk z (.mk (.mk m n) (.mk x y)))
  .branch m x (.branch n y (zmodIntCastBody (.app (.app mulCode m) n) t))

theorem crtInv_body {m n : ℕ} (h : m.Coprime n) {x : ZMod m} {y : ZMod n}
    {u v a b ρ : T} (hu : Eval u ρ (num m)) (hv : Eval v ρ (num n))
    (ha : Eval a ρ (residue m x)) (hb : Eval b ρ (residue n y)) :
    Eval (crtInvBody u v a b) ρ (residue (m*n) ((ZMod.chineseRemainder h).symm (x,y))) := by
  cases m with
  | zero =>
    have hn : n = 1 := by simpa using h
    subst n
    exact .no hu ha
  | succ m =>
    apply Eval.positive hu (Nat.succ_pos m)
    cases n with
    | zero =>
      have hm : m+1=1 := by simpa using h
      obtain rfl : m=0 := by omega
      exact .no hv hb
    | succ n =>
      have z := xgcd_eval hu hv
      change Eval a ρ (num x.val) at ha
      change Eval b ρ (num y.val) at hb
      rw [crt_inv_pos h (Nat.succ_pos _) (Nat.succ_pos _)]
      refine .positive hv (Nat.succ_pos n) (zmodIntCast_body (mul_eval hu hv)
        (.app .lam (.mk z (.mk (.mk hu hv) (.mk ha hb))) ?_))
      exact intAdd_eval
        (intMul_eval (intMul_eval (Eval.left (Eval.left (Eval.right .arg))).wrapPos
          (Eval.left (Eval.left .arg))) (Eval.right (Eval.right (Eval.right .arg))).wrapPos)
        (intMul_eval (intMul_eval (Eval.right (Eval.left (Eval.right .arg))).wrapPos
          (Eval.right (Eval.left .arg))) (Eval.left (Eval.right (Eval.right .arg))).wrapPos)

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.crtInv_body
