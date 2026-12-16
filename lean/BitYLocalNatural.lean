module

public import BitYLocalBudget

@[expose] public section

/-! Binary operations at the slightly widened intermediate precision.
No charge depends on the numeric value of a prime or discriminant. -/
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
open BitYPre (within_value indexed mod_apply add_apply sub_apply mul_apply pow_apply)
open BitYArithmetic (intDivCost)

theorem nAdd (h : n.size ≤ window W) (k : m.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((addCode.app x).app y) ρ (num (n+m)) (i+j+unitCost W) :=
  (add_apply a b).mono (by have := unit_ge W; omega)

theorem nSub (h : n.size ≤ window W) (k : m.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((subCode.app x).app y) ρ (num (n-m)) (i+j+unitCost W) :=
  (sub_apply a b).mono (by have := unit_ge W; omega)

theorem nMul (h : n.size ≤ window W) (k : m.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((mulCode.app x).app y) ρ (num (n*m)) (i+j+unitCost W) :=
  (mul_apply a b).mono (by have := mul_le h k; omega)

theorem nDiv (h : n.size ≤ window W)
    {m : ℕ} {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((divCode.app x).app y) ρ (num (n/m)) (i+j+unitCost W) := by
  obtain ⟨_,s,x⟩ := a
  obtain ⟨_,t,y⟩ := b
  obtain ⟨_,u,z⟩ := BitYArithmetic.div_counted x y
  exact ⟨_,by have := div_le h m; omega,z⟩

theorem nMod (h : n.size ≤ window W)
    {m : ℕ} {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((modCode.app x).app y) ρ (num (n%m)) (i+j+unitCost W) :=
  (mod_apply a b).mono (by have := div_le h m; omega)

theorem nPow (h : (n^m).size ≤ window W) (k : m.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((powCode.app x).app y) ρ (num (n^m)) (i+j+unitCost W) :=
  (pow_apply a b).mono (by have := pow_le h k; omega)

theorem wrap (h : Within x ρ (num n) i) : Within (ofNatCode.app x) ρ (integer n) (i+6) :=
  (Within.app .lam h (.mk .literal .arg)).mono (by omega)

theorem zCast (h : n.size ≤ window W) (k : D.natAbs.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (integer D) j) :
    Within ((zmodIntCastCode.app x).app y) ρ (residue n D) (i+j+unitCost W) := by
  let body := zmodIntCastBody (.fst .outer) .arg
  let e := push (integer D) body (push (num n) body.lam ρ)
  have u : Within (.fst .outer) e (num n) 4 := Within.outer.left
  have v : Within .arg e (integer D) 2 := .arg
  have t := BitYCarried.cast le_rfl le_rfl u v
  exact (Within.app (.app .lam a .lam) b t).mono (by have := signed_div_le k h; omega)

theorem castNat (p : 0<n) (k : m.size ≤ window W)
    {x y ρ : T} {i j : ℕ} (a : Within x ρ (num n) i) (b : Within y ρ (num m) j) :
    Within ((zmodNatCastCode.app x).app y) ρ (residue n m) (i+j+unitCost W) :=
  (BitYPre.residue_cast_counted p a b).mono (by have := div_le k n; omega)

theorem value (hn : 0<n) {c : ZMod n} {x y ρ : T} {i j : ℕ}
    (a : Within x ρ (num n) i) (b : Within y ρ (residue n c) j) :
    Within ((zmodValCode.app x).app y) ρ (num c.val) (i+j+14) := by
  rw [BitYPre.residue_pos hn] at b
  exact (Within.app (.app .lam a .lam) b
    (Within.positive Within.outer.left hn .arg)).mono (by omega)

theorem one (h : 0<p) {x ρ : T} {i : ℕ} (a : Within x ρ (num p) i) :
    Within ((zmodNatCastBody .arg (.literal (num 1))).lam.app x) ρ (residue p 1) (i+410) := by
  let body := zmodNatCastBody .arg (.literal (num 1))
  have z : Within .arg (push (num p) body ρ) (num p) 2 := .arg
  have l : Within (.literal (num 1)) (push (num p) body ρ) (num 1) 1 := .literal
  have r := zmodNatCast_body z.value l.value
  rw [Nat.cast_one] at r
  exact (Within.app .lam a (within_value (z.positive h (mod_apply l z)) r)).mono
    (by unfold BitYArithmetic.divCost; rw [show Nat.size 1=1 from rfl]; omega)

theorem nonzero (h : 0<n) {a b c x y z e ρ : T} {i j k l : ℕ}
    (r : Within a ρ (num n) i) (s : Within b ρ x j) (t : Within c ρ (.pair y e) k)
    (next : Within y (push (num (n-1)) y e) z l) :
    Within (((BitYChoices.natCases.app a).app b).app c) ρ z (i+j+k+l+15*n.size+40) := by
  cases n with
  | zero => omega
  | succ n => exact BitYCarried.high r s t next

theorem rebuilt (pos : 0<p) {x ρ : T} {i : ℕ} (a : Within x ρ (num (p-1)) i) :
    Within (succCode.app x) ρ (num p) (i+15*p.size+6) := by
  have z := BitYPre.succ_apply a
  rw [Nat.sub_add_cancel pos] at z
  exact z.mono (by have := Nat.size_le_size (Nat.sub_le p 1); omega)

end BitYLocal
#print axioms BitYLocal.zCast
#print axioms BitYLocal.one
