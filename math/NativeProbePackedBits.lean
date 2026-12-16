module

public import NativeProbeFairBits

@[expose] public section

/-! Astra 6.2. A single fixed-length fair-bit sequence stores one bounded
raw proposal. Packing is explicit by sums and products of finite
addresses, with no appeal to a cardinality-chosen encoding. -/
namespace NativeProbePackedBits

open NativeProbeFairBits NativeProbeLazyRoots NativeProbeLiteralProposal PrivateVirtualUniform
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 11000

def cat (a b : ℕ) : Bits a×Bits b ≃ Bits (a+b) :=
  ((Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm).trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

def uncurry (I J : Type*) :
    (I→J→Bool) ≃ (I×J→Bool) where
  toFun f ij := f ij.1 ij.2
  invFun f i j := f (i,j)
  left_inv _ := rfl
  right_inv _ := rfl

def blocks (a b : ℕ) : (Fin a→Bits b) ≃ Bits (a*b) :=
  (uncurry (Fin a) (Fin b)).trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

def rank (d : ℕ) (hd : 2≤d) : Rank d≃Fin d :=
  ((Equiv.sumCongr (Equiv.refl (Fin (d-2))) oneBit).trans finSumFinEquiv).trans
    (finCongr (by omega))

def addresses (d b : ℕ) (hd : 2≤d) :
    Address d b d ≃ Fin (d*(b*d)) :=
  ((Equiv.refl (Fin d)).prodCongr
    (((Equiv.refl (Fin b)).prodCongr (rank d hd)).trans finProdFinEquiv)).trans finProdFinEquiv

abbrev width (e d : ℕ) := wordSize (2^e) d

def bitCap (e d b : ℕ) : ℕ := (e-1)+((d*(b*d))*(b*width e d)+b*width e d)

def rootBits (e d b : ℕ) (hd : 2≤d) :
    (Address d b d→Fin b→Bits (width e d)) ≃ Bits ((d*(b*d))*(b*width e d)) :=
  ((Equiv.arrowCongr (addresses d b hd) (blocks b (width e d))).trans
    (blocks (d*(b*d)) (b*width e d)))

def packed (e d b : ℕ) (hd : 2≤d) : RawBits e d b ≃ Bits (bitCap e d b) :=
  ((Equiv.refl (Bits (e-1))).prodCongr
    (((Equiv.prodComm (Fin b→Bits (width e d)) (Address d b d→Fin b→Bits (width e d))).trans
      ((rootBits e d b hd).prodCongr (blocks b (width e d)))).trans (cat _ _))).trans (cat _ _)

theorem packed_exact (e d b : ℕ) :
    bitCap e d b = (e-1)+(d^2*b+1)*b*width e d := by
  unfold bitCap
  ring

theorem packed_law (e d b : ℕ) (he : 0<e) (hd : 2≤d)
    (test : NativeProbeLiteralProposal.Tape (2^e) d b→Prop) :
    prob (fun t : Bits (bitCap e d b)=>test (literal e d b he ((packed e d b hd).symm t)))=prob test :=
  prob_equiv ((packed e d b hd).symm.trans (literal e d b he)) test

end NativeProbePackedBits
