module

public import BitYLocalAccess
public import BitYScalarArithmetic
public import BitYPreDenseOps

@[expose] public section

/-! A common polynomial upper bound for the binary operations used in
prime-power preparation and root selection. The wider window allows
squares, intermediate digit products and the sign of the discriminant. -/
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
open BitYArithmetic (divCost powCost powStepCost intMulCost intDivCost powModStep mulRed invCost)
open BitYPre (residueBasicCost residueInvCost)

def window (W : ℕ) := 8*W+20
def unitCost (W : ℕ) := 100000*(window W+2)^4

theorem unit_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => unitCost (w N x)) := by
  have c := Rate.c (X:=X)
  exact (c 100000).left (((((c 8).left h).add (c 20)).add (c 2)).pow 4)

theorem unit_ge (W : ℕ) : 1000*window W+10000 ≤ unitCost W := by
  unfold unitCost
  ring_nf
  omega

theorem mul_le (x : n.size ≤ window W) (y : m.size ≤ window W) :
    n.size*(64*m.size+60)+22 ≤ unitCost W := by
  refine le_trans (b:=window W*(64*window W+60)+22) (by gcongr) ?_
  unfold unitCost
  ring_nf
  omega

theorem signed_mul_le (x : n ≤ window W) (y : m ≤ window W) :
    intMulCost n m ≤ unitCost W := by
  refine le_trans (b:=intMulCost (window W) (window W)) (by unfold intMulCost; gcongr) ?_
  unfold intMulCost unitCost
  ring_nf
  omega

theorem div_le (x : n.size ≤ window W) (m : ℕ) : divCost n m+100 ≤ unitCost W := by
  unfold divCost
  have le := (min_le_left n.size m.size).trans x
  refine le_trans (b:=window W*(159*window W+192)+100) (by gcongr) ?_
  unfold unitCost
  ring_nf
  omega

theorem signed_div_le (x : n ≤ window W) (y : m ≤ window W) :
    intDivCost n m+100 ≤ unitCost W := by
  refine le_trans (b:=intDivCost (window W) (window W)+100) (by unfold intDivCost; gcongr) ?_
  unfold intDivCost unitCost
  ring_nf
  omega

theorem pow_le (x : (n^m).size ≤ window W) (y : m.size ≤ window W) :
    powCost n m+100 ≤ unitCost W := by
  have l : max 1 (n^m).size ≤ window W := max_le (by unfold window; omega) x
  unfold powCost
  refine le_trans (b:=window W*powStepCost (window W)+18+100) (by unfold powStepCost; gcongr) ?_
  unfold powStepCost unitCost
  ring_nf
  omega

theorem basic_le (x : n.size ≤ window W) : residueBasicCost n.size+100 ≤ unitCost W := by
  refine le_trans (b:=residueBasicCost (window W)+100) (by unfold residueBasicCost; gcongr) ?_
  unfold residueBasicCost unitCost
  ring_nf
  omega

theorem inverse_le (x : n.size ≤ window W) : residueInvCost n.size+23 ≤ unitCost W := by
  have h := BitYArithmetic.invCost_bound n.size
  unfold invCost at h
  unfold residueInvCost unitCost
  exact le_trans (by omega : _ ≤ 100000*(n.size+1)^4) (by gcongr; omega)

theorem mod_pow_le (x : n.size ≤ window W) (y : m.size ≤ window W) :
    m.size*powModStep n.size+440 ≤ unitCost W := by
  refine le_trans (b:=window W*powModStep (window W)+440) (by unfold powModStep mulRed; gcongr) ?_
  unfold unitCost powModStep mulRed
  ring_nf
  omega

theorem modulus_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < p^e := pow_pos hp.pos _

theorem subpower (hp : p.Prime) (a : (p^e).size ≤ W) (b : m ≤ e) : (p^m).size ≤ W :=
  (Nat.size_le_size (Nat.pow_le_pow_right hp.pos b)).trans a

theorem divisor_size (n m : ℕ) : (n/m).size ≤ n.size := Nat.size_le_size (Nat.div_le_self n m)

theorem small (h : n ≤ W) : n.size ≤ window W := (size_self _).trans (by unfold window; omega)

theorem relax (h : n ≤ W) : n ≤ window W := by unfold window; omega

end BitYLocal
#print axioms BitYLocal.mod_pow_le
#print axioms BitYLocal.inverse_le
