module

public import BitYReconstructArchivePaid
public import BitYPreResidue
public import BitYFeasible
public import BitFlagScanVolume
public import LiteralPublicRational

@[expose] public section

/-! Binary pairing and the negated product for a correction term. -/
noncomputable section
namespace BitYReconstructEncounter
open BitXCode BitYCost BitYPre
open BitYPublic (RRows RRecords RPair RWord)
open NativeMixedLedger (Archive FieldSlot slotID slotID_injective)
open BitYReconstructArchive
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitYPublic (RAtom)
open FifthSignedSourceWord (RationalKey correction)
open NativePhysicalExponents (entries)
open LiteralPublicRational (Entry code)
open BitYArithmetic (size_mul size_add)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
variable {raw k W K i j l n m : ℕ} {A : Archive raw k}
variable {x y z t f g u v ρ P Q : T}
variable {α : Type} {R : Rel α} {xs ys : List α}

def arith (W : ℕ) := (W+2)*(64*(W+2)+60)+500*W+1000

def pairCode (a b : T) :=
  ((ltCode.app a).app b).branch
    ((addCode.app ((addCode.app ((mulCode.app a).app a)).app a)).app b)
    ((addCode.app ((mulCode.app b).app b)).app a)

theorem pair_run (ha : Within x ρ (num m) i) (hb : Within y ρ (num n) j)
    (a : m.size ≤ W+2) (b : n.size ≤ W+2) :
    Within (pairCode x y) ρ (num (Nat.pair m n)) (4*i+4*j+arith W) := by
  have test := lt_apply ha hb
  unfold pairCode Nat.pair arith
  by_cases z : m < n
  · rw [ite_eq_left z]
    rw [decide_eq_true z] at test
    have num' := add_apply (mul_apply hb hb) ha
    have w := size_mul n n
    have t : n.size*(64*n.size+60) ≤ (W+2)*(64*(W+2)+60) := by gcongr
    exact (Within.yes test num').mono (by omega)
  · rw [ite_eq_right z]
    rw [decide_eq_false z] at test
    have num' := add_apply (add_apply (mul_apply ha ha) ha) hb
    have w := size_mul m m
    have w' := size_add (m*m) m
    have t : m.size*(64*m.size+60) ≤ (W+2)*(64*(W+2)+60) := by gcongr
    exact (Within.no test num').mono (by omega)

def minusCode (a b : T) := negOfNatCode.app ((mulCode.app a).app b)

theorem minus_run (ha : Within x ρ (num m) i) (hb : Within y ρ (num n) j)
    (a : m.size ≤ W) (b : n.size ≤ W) :
    Within (minusCode x y) ρ (integer ((m:ℤ)*(-(n:ℤ)))) (i+j+arith W) := by
  rw [mul_neg,← Nat.cast_mul]
  obtain ⟨u,hu,run⟩ := mul_apply ha hb
  have w := size_mul m n
  have t : m.size*(64*n.size+60) ≤ (W+2)*(64*(W+2)+60) := by gcongr <;> omega
  obtain ⟨c,hc,r⟩ := BitYArithmetic.negOfNat_counted run
  exact ⟨c,by unfold arith; omega,r⟩

end BitYReconstructEncounter
#print axioms BitYReconstructEncounter.minus_run
