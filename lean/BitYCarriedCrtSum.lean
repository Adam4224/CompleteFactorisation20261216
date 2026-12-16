module

public import BitYCarriedInsert
public import BitYBirdSum

@[expose] public section

/-! Signed Bézout products in the inverse CRT body, including binary
coefficients and their full intermediate widths. -/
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


theorem signed (h : Within a ρ (num n) i) :
    Within (.mk (.literal (.bit false)) a) ρ (integer n) (i+2) :=
  (Within.literal.mk h).mono (by omega)

theorem times {r s : ℤ} {V : ℕ}
    (hr : r.natAbs.size ≤ W) (hs : s.natAbs.size ≤ V)
    (u : Within a ρ (integer r) i) (v : Within b ρ (integer s) j) :
    Within (.app (.app intMulCode a) b) ρ (integer (r*s)) (i+j+intMulCost W V) := by
  obtain ⟨_,l,c⟩ := u
  obtain ⟨_,k,d⟩ := v
  obtain ⟨_,h,z⟩ := BitYArithmetic.intMul_counted c d
  exact ⟨_,h.trans (by unfold intMulCost; gcongr),z⟩

theorem plus {r s : ℤ}
    (hr : r.natAbs.size ≤ W) (hs : s.natAbs.size ≤ W)
    (u : Within a ρ (integer r) i) (v : Within b ρ (integer s) j) :
    Within (.app (.app intAddCode a) b) ρ (integer (r+s)) (i+j+121*(W+W)+125) := by
  obtain ⟨_,l,c⟩ := u
  obtain ⟨_,k,d⟩ := v
  obtain ⟨_,h,z⟩ := BitYArithmetic.intAdd_counted c d
  exact ⟨_,by omega,z⟩

def termCode (m r y : T) :=
  T.app (.app intMulCode (.app (.app intMulCode (.mk (.literal (.bit false)) m)) r))
    (.mk (.literal (.bit false)) y)
def termWidth (W : ℕ) := W+coeffLimit W+W
def termFee (W : ℕ) := intMulCost W (coeffLimit W)+intMulCost (W+coeffLimit W) W+4

theorem signedTerm {r : ℤ}
    (hm : m.size ≤ W) (hr : r.natAbs.size ≤ coeffLimit W) (hn : n.size ≤ W)
    (u : Within a ρ (num m) i) (v : Within b ρ (integer r) j)
    (w : Within c ρ (num n) l) :
    Within (termCode a b c) ρ (integer ((m:ℤ)*r*n)) (i+j+l+termFee W) ∧
      ((m:ℤ)*r*n).natAbs.size ≤ termWidth W := by
  have b1 : (m:ℤ).natAbs.size ≤ W := hm
  have b2 : (n:ℤ).natAbs.size ≤ W := hn
  have t := (int_size_mul _ _).trans (Nat.add_le_add b1 hr)
  exact ⟨(times t b2 (times b1 hr (signed u) v) (signed w)).mono
    (by unfold termFee; omega),(int_size_mul _ _).trans (Nat.add_le_add t b2)⟩

def sumFee (W : ℕ) := 2*termFee W+121*(termWidth W+termWidth W)+170
def sumValue (m n x y : ℕ) :=
  (m:ℤ)*Nat.gcdA m n*y + (n:ℤ)*Nat.gcdB m n*x

theorem crt_sum {x y : ℕ} (hm : m.size ≤ W) (hn : n.size ≤ W)
    (hx : x.size ≤ W) (hy : y.size ≤ W) (ρ : T) :
    let data := T.pair (.pair (integer (Nat.gcdA m n)) (integer (Nat.gcdB m n)))
      (.pair (.pair (num m) (num n)) (.pair (num x) (num y)))
    Within crtSum (push data crtSum ρ) (integer (sumValue m n x y)) (sumFee W) ∧
    (sumValue m n x y).natAbs.size ≤ termWidth W+1 := by
  intro data
  have h := Within.arg (x:=data) (f:=.pair crtSum ρ)
  obtain ⟨_,s,t⟩ := BitYArithmetic.xgcd_body ρ m n W hm hn
  obtain ⟨a,u⟩ := signedTerm hm s hy h.right.left.left h.left.left h.right.right.right
  obtain ⟨b,v⟩ := signedTerm hn t hx h.right.left.right h.left.right h.right.right.left
  refine ⟨(plus u v a b).mono (by unfold sumFee; omega),?_⟩
  unfold sumValue
  exact (int_size_add _ _).trans (Nat.succ_le_succ (max_le u v))

end BitYCarried
#print axioms BitYCarried.crt_sum
