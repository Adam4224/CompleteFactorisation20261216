module

public import BitYLocalNatural

@[expose] public section

/-! Signed binary arithmetic used by the one-digit Hensel routine.
Every call of intPow in the lift has a nonnegative base. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
open BitYArithmetic (intAdd_counted intSub_counted intMul_counted intDiv_counted)
variable {A B : ℤ}

theorem zAdd (ha : A.natAbs.size ≤ window W) (hb : B.natAbs.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (integer A) i) (b : Within y ρ (integer B) j) :
    Within ((intAddCode.app x).app y) ρ (integer (A+B)) (i+j+unitCost W) := by
  obtain ⟨_,l,a'⟩ := a
  obtain ⟨_,r,b'⟩ := b
  exact Within.mono (intAdd_counted a' b') (by have := unit_ge W; omega)

theorem zSub (ha : A.natAbs.size ≤ window W) (hb : B.natAbs.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (integer A) i) (b : Within y ρ (integer B) j) :
    Within ((intSubCode.app x).app y) ρ (integer (A-B)) (i+j+unitCost W) := by
  obtain ⟨_,l,a'⟩ := a
  obtain ⟨_,r,b'⟩ := b
  exact Within.mono (intSub_counted a' b') (by have := unit_ge W; omega)

theorem zMul (ha : A.natAbs.size ≤ window W) (hb : B.natAbs.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (integer A) i) (b : Within y ρ (integer B) j) :
    Within ((intMulCode.app x).app y) ρ (integer (A*B)) (i+j+unitCost W) := by
  obtain ⟨_,l,a'⟩ := a
  obtain ⟨_,r,b'⟩ := b
  exact Within.mono (intMul_counted a' b') (by have := signed_mul_le ha hb; omega)

theorem zDiv (ha : A.natAbs.size ≤ window W) (hb : B.natAbs.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (integer A) i) (b : Within y ρ (integer B) j) :
    Within ((intDivCode.app x).app y) ρ (integer (A/B)) (i+j+unitCost W) := by
  obtain ⟨_,l,a'⟩ := a
  obtain ⟨_,r,b'⟩ := b
  exact Within.mono (intDiv_counted a' b') (by have := signed_div_le ha hb; omega)

theorem zPow (h : (n^m).size ≤ window W) (k : m.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (integer n) i) (b : Within y ρ (num m) j) :
    Within ((intPowCode.app x).app y) ρ (integer ((n : ℤ)^m)) (i+j+unitCost W+70) := by
  let cap := push (num m) (intPowCode.right.right) (push (integer n) intPowCode.right ρ)
  let e := push (T.pair (integer n) (num m)) intPowBody cap
  have arg : Within T.arg e (T.pair (integer n) (num m)) 2 := .arg
  have abs : Within (absCode.app T.arg.fst) e (num n) 14 :=
    (Within.app .lam arg.left (.no Within.arg.left Within.arg.right)).mono (by decide)
  have z := nPow h k abs arg.right
  have body : Within intPowBody e (integer (↑(n^m : ℕ))) (unitCost W+50) :=
    (Within.no arg.left.left (Within.mk .literal z)).mono (by omega)
  rw [← Nat.cast_pow]
  exact (Within.app (.app .lam a .lam) b (.app .lam (.mk Within.outer.left .arg) body)).mono
    (by omega)

theorem castWrap (h : Within x ρ (num n) i) :
    Within (((ofNatCode.app (index 0)).lam).app x) ρ (integer n) (i+12) :=
  (Within.app .lam h (wrap .arg)).mono (by omega)

theorem twoSmall (W : ℕ) : Nat.size 2 ≤ window W := by
  rw [show Nat.size 2 = 2 from rfl]
  unfold window
  omega

theorem oneSmall (W : ℕ) : Nat.size 1 ≤ window W :=
  (Nat.size_le_size (by decide : 1 ≤ 2)).trans (twoSmall W)

end BitYLocal
#print axioms BitYLocal.zPow
