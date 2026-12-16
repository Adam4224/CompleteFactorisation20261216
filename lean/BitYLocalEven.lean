module

public import BitYLocalOption

@[expose] public section

/-! Last step of the even-valuation selector, including the
intermediate arithmetic for the larger modulus p^(m+2*t). -/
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
variable {x y z a v s g u f r ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Ramify
open BitYArithmetic (size_add size_mul)
variable [Fact p.Prime] {t : ℕ} {D' : ℤ} {α : ZMod (p^m)}
noncomputable def code := YPrograms.code.KalaiRamifiedRoots.evenLift
noncomputable def body := (T.right^[9]) code
noncomputable def done := body.right.left.right

theorem shape : code = curry 9 body := rfl

def bound (W : ℕ) := 13*unitCost W+600

theorem bound_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => bound (w N x)) :=
  ((Rate.c 13).left (unit_rate h)).add (Rate.c 600)

theorem double (h : m+2*t ≤ W) {x y ρ : T} {i j : ℕ}
    (a : Within x ρ (num m) i) (b : Within y ρ (num t) j) :
    Within ((addCode.app x).app ((mulCode.app (num 2).literal).app y)) ρ (num (m+2*t))
      (i+j+2*unitCost W+2) := by
  have u := nMul (twoSmall W) (small (show t ≤ W by omega)) Within.literal b
  exact (nAdd (small (show m ≤ W by omega)) (small (show 2*t ≤ W by omega)) a u).mono (by omega)

theorem done_run (h : m+2*t ≤ W) (hpw : (p^(m+2*t)).size ≤ W)
    (hd : n.size ≤ 3*W+1) (p9 : Spot ρ 9 (num p))
    (p8 : Spot ρ 8 (num m)) (p7 : Spot ρ 7 (num t)) (p0 : Spot ρ 0 (num n)) :
    ∃ y, Within done ρ y (7*unitCost W+250) := by
  have hp := (Fact.out : p.Prime)
  have q := double h p8.atIndex p7.atIndex
  have pw := nPow (relax hpw) (small h) p9.atIndex q
  have ht := subpower hp hpw (show t ≤ m+2*t by omega)
  have v := nPow (relax ht) (small (show t ≤ W by omega)) p9.atIndex p7.atIndex
  have hn : n.size ≤ window W := by unfold window; omega
  have x := nMul (relax ht) hn v p0.atIndex
  have htn : (p^t*n).size ≤ window W := (size_mul _ _).trans (by unfold window; omega)
  have z := castNat (modulus_pos hp _) htn pw x
  exact ⟨_,(Within.app (.app .lam z .lam) .literal Within.outer.left).mono (by omega)⟩

theorem go (h : m+2*t ≤ W) (hpw : (p^(m+2*t)).size ≤ W)
    (hi : i < p^t) (p8 : Spot ρ 8 (num p)) (p7 : Spot ρ 7 (num m))
    (p6 : Spot ρ 6 (num t)) (p1 : Spot ρ 1 (num i)) (p0 : Spot ρ 0 (residue _ α)) :
    ∃ y, Within body ρ y (bound W-60) := by
  have hp := (Fact.out : p.Prime)
  have hm := subpower hp hpw (show m ≤ m+2*t by omega)
  have ht := subpower hp hpw (show t ≤ m+2*t by omega)
  have hi' := (Nat.size_le_size hi.le).trans ht
  have ha := (Nat.size_le_size α.val_lt.le).trans hm
  have hw := (size_mul (p^m) i).trans (by omega : _ ≤ 2*W)
  have hs : (α.val+p^m*i).size ≤ 3*W+1 := (size_add _ _).trans (by omega)
  have pw := nPow (relax hm) (small (show m ≤ W by omega)) p8.atIndex p7.atIndex
  have pr := nMul (relax hm) (relax hi') pw (Within.app .lam p1.atIndex Within.arg)
  have a := value (modulus_pos hp _) pw (Within.app .lam p0.atIndex Within.arg)
  have w : _ ≤ window W := hw.trans (by unfold window; omega)
  have x := nAdd (relax ha) w a pr
  obtain ⟨y,r⟩ := done_run (ρ:=push (num (α.val+p^m * i)) done ρ) h hpw hs
    p8.next p7.next p6.next rfl
  exact ⟨_,(Within.app .lam x r).mono (by unfold bound; omega)⟩

theorem run (h : m+2*t ≤ W) (hpw : (p^(m+2*t)).size ≤ W)
    (hi : i < p^t)
    {A B C E F G H I J ρ : T} {x y z a : T} {j k l s q r n e w : ℕ}
    (u1 : Within A ρ (num p) j) (u2 : Within B ρ (num m) k) (u3 : Within C ρ (num t) l)
    (u4 : Within E ρ x s) (u5 : Within F ρ y q) (u6 : Within G ρ z r)
    (u7 : Within H ρ a n) (u8 : Within I ρ (num i) e) (u9 : Within J ρ (residue _ α) w) :
    ∃ v, Within (((((((((code.app A).app B).app C).app E).app F).app G).app H).app I).app J)
      ρ v (j+k+l+s+q+r+n+e+w+bound W) := by
  let env := put [num p,num m,num t,x,y,z,a,num i,residue _ α] code ρ
  obtain ⟨v,r⟩ := go (α:=α) (ρ:=env) h hpw hi rfl rfl rfl rfl rfl
  exact ⟨v,(Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam u1 .lam) u2 .lam)
    u3 .lam) u4 .lam) u5 .lam) u6 .lam) u7 .lam) u8 .lam) u9 r).mono (by unfold bound at *; omega)⟩

end Ramify
end BitYLocal
#print axioms BitYLocal.Ramify.run
