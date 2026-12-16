module

public import BitYCarriedCrtSum
import all BitXCodeZModCRT

@[expose] public section

/-! The emitted curried root pair join, with the Bézout coefficients
reduced modulo the positive product of the two coprime moduli. -/
noncomputable section
namespace BitYCarried
open KalaiLocalRootCRT (PrimePower moduli modulus_positive carriedWeight)
open KalaiCarriedFactors (addPrime merge merged_product coefficientFactors coefficient_product)
open KalaiPhysicalFilter (modulus)
open KalaiPrimePowerRoots (weight)
open KalaiDyadicProposal (bandUpper)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {n m k q p W : ℕ} {xs d u v : List ℕ} {f : PrimePower} {fs : List PrimePower}
open BitXCode BitYCost
open BitXCode (index)
open BitYDelayed (delay)
open BitYDelayCost (head closure)
open BitYPre (indexed eq_apply add_apply mul_apply pow_apply)
variable {a b c d' x y z t g r u' e ρ η : T} {i j l : ℕ}
open BitYArithmetic (intMulCost intDivCost coeffLimit xgcdCost)
open BitYBird (int_size_mul int_size_add)
open KalaiRootCRT (ModularRoot)
open KalaiPhysicalFilter (joinLocal LocalRoots CoprimeChain joinAll)
variable {D : ℤ}

open private crt_inv_pos from BitXCodeZModCRT
open BitYPre (residue_pos)

def crtFee (W : ℕ) := 2*(W*(64*W+60)) + xgcdCost W + sumFee W +
  intDivCost (termWidth W+1) (W+W) + 330

theorem cast {r : ℤ} {V : ℕ} (h : r.natAbs.size ≤ V) (w : n.size ≤ W)
    (x : Within a ρ (num n) i) (y : Within b ρ (integer r) j) :
    Within (zmodIntCastBody a b) ρ (residue n r)
      (2*i+j+intDivCost V W+4) := by
  obtain ⟨_,l,c⟩ := x
  obtain ⟨_,k,d⟩ := y
  obtain ⟨_,h',z⟩ := BitYArithmetic.zmodIntCast_counted c d
  exact ⟨_,h'.trans (by unfold intDivCost; gcongr),z⟩

theorem local_price {x : ZMod m} {y : ZMod n} (cop : m.Coprime n) (pm : 0<m) (pn : 0<n)
    (hm : m.size ≤ W) (hn : n.size ≤ W)
    (u : Within (index 4) ρ (num m) 10) (v : Within (index 3) ρ (num n) 8)
    (r : Within (index 1) ρ (residue m x) 4) (s : Within .arg ρ (residue n y) 2) :
    Within (crtInvBody (index 4) (index 3) (index 1) .arg) ρ
      (residue (m*n) ((ZMod.chineseRemainder cop).symm (x,y))) (crtFee W) := by
  let _ : NeZero m := ⟨pm.ne'⟩
  let _ : NeZero n := ⟨pn.ne'⟩
  have hx := (Nat.size_le_size (ZMod.val_lt x).le).trans hm
  have hy := (Nat.size_le_size (ZMod.val_lt y).le).trans hn
  rw [residue_pos pm] at r
  rw [residue_pos pn] at s
  have h : Within (.app (.app xgcdCode (index 4)) (index 3)) ρ
      (.pair (integer (Nat.gcdA m n)) (integer (Nat.gcdB m n))) (18+xgcdCost W) := by
    obtain ⟨_,l,a⟩ := u
    obtain ⟨_,k,b⟩ := v
    obtain ⟨_,e,z⟩ := BitYArithmetic.xgcd_counted a b hm hn
    exact ⟨_,by omega,z⟩
  obtain ⟨a,z⟩ := crt_sum hm hn hx hy ρ
  have sum := Within.app .lam (h.mk ((u.mk v).mk (r.mk s))) a
  have msize := (BitYArithmetic.size_mul m n).trans (Nat.add_le_add hm hn)
  have w := cast z msize (mul_apply u v) sum
  have small : m.size*(64*n.size+60) ≤ W*(64*W+60) := by gcongr
  rw [crt_inv_pos cop pm pn]
  exact (u.positive pm (v.positive pn w)).mono (by unfold crtFee; omega)

theorem local_run {x : ModularRoot D m} {y : ModularRoot D n}
    {A B C E F G ρ : T} {i j k l r s : ℕ}
    (cop : m.Coprime n) (pm : 0<m) (pn : 0<n) (hm : m.size ≤ W) (hn : n.size ≤ W)
    (h0 : Within A ρ (integer D) i) (h1 : Within B ρ (num m) j)
    (h2 : Within C ρ (num n) k) (h3 : Within E ρ .nil l)
    (h4 : Within F ρ (residue m x.val) r) (h5 : Within G ρ (residue n y.val) s) :
    Within (.app (.app (.app (.app (.app (.app kalaiJoinCode A) B) C) E) F) G) ρ
      (residue (m*n) (joinLocal cop x y).val)
      (i+j+k+l+r+s+crtFee W+15) := by
  let b := crtInvBody (index 4) (index 3) (index 1) .arg
  let e := push (residue n y.val) b (push (residue m x.val) b.lam (push .nil b.lam.lam
    (push (num n) b.lam.lam.lam (push (num m) b.lam.lam.lam.lam
      (push (integer D) b.lam.lam.lam.lam.lam ρ)))))
  have h := local_price (x:=x.val) (y:=y.val) cop pm pn hm hn
    (indexed 4 (ρ:=e) rfl) (indexed 3 rfl) (indexed 1 rfl) .arg
  exact (Within.app (.app (.app (.app (.app (.app .lam h0 .lam) h1 .lam) h2 .lam)
    h3 .lam) h4 .lam) h5 h).mono (by omega)

end BitYCarried
#print axioms BitYCarried.local_run
