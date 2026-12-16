module

public import BitOrderedBinarySeed
public import BitCantorDenseDivision
public import BitPublicAttempt
public import Batteries.Tactic.OpenPrivate
import all FifthOwnSeparated

@[expose] public section

/-! Recover the printed centered coefficients for the chosen binary seed.
The binary correction is calculated on its actual finite coefficient word. -/
namespace BitOrderedBaseSeed

open Polynomial FifthIncomingPublic LateOpenedFieldColumns
open SparseBitPolynomial (Word)
open BitCantorDenseCoefficients (poly add sub fromFn)
open scoped Polynomial
open private univariate univariateCoeff from FifthOwnSeparated

set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def centered (Q r j : ℕ) (z : ℤ) : ℤ :=
  ((z : ZMod Q) * ((r : ZMod Q)^j)⁻¹).valMinAbs

def digits (Q r : ℕ) : ℕ → ℤ → ℕ → ℤ
  | 0,z => fun _ => z
  | d+1,z =>
    let a := centered Q r (d+1) z
    let next := digits Q r d ((z-a*(r:ℤ)^(d+1))/(Q:ℤ))
    fun i => if i=d+1 then a else next i

theorem digits_eq (Q r d : ℕ) (z : ℤ) : digits Q r d z=(RoughDeterministicSeeds.digits Q r d z).1 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    simp only [digits,RoughDeterministicSeeds.digits,RoughDeterministicSeeds.residual,
      RoughDeterministicSeeds.centeredDigit,centered,ih]

def coefficients (d : ℕ) (c : ℕ → ℤ) : Word := fromFn (fun j : Fin (d+1) => (c j.val : ZMod 2))

private theorem coefficients_eq (d : ℕ) (c : ℕ → ℤ) : poly (coefficients d c)=univariate d c := by
  rw [coefficients,BitCantorDenseCoefficients.from_fn]
  ext j
  rw [univariateCoeff]
  by_cases h : j≤d
  · rw [if_pos h]
    exact CoefficientFibres.packCoeff _ ⟨j,Nat.lt_succ_of_le h⟩
  · rw [if_neg h]
    exact CoefficientFibres.packHigh _ (by omega)

theorem dense_value (w : Word) : poly w = BitOrderedBinarySeed.polynomial w := by
  ext i
  exact BitCantorDenseCoefficients.coeff_eq w i

def quotient (d r : ℕ) (c : ℕ → ℤ) (B : Word) : Word :=
  (BitCantorDenseDivision.divMod (sub B (coefficients d c)) [-((r:ℕ):ZMod 2),1]).1

theorem quotient_eq (d r : ℕ) (c : ℕ → ℤ) (B : Word) :
    poly (quotient d r c B)=RoughDeterministicSeeds.correction d r c (BitOrderedBinarySeed.polynomial B) := by
  rw [quotient,BitCantorDenseDivision.div_eq,BitCantorDenseCoefficients.sub_eq,coefficients_eq,dense_value,
    RoughDeterministicSeeds.correction]
  congr 1
  simp [poly,sub_eq_add_neg,add_comm,CharTwo.neg_eq]

def correction (d r : ℕ) (c : ℕ → ℤ) (B : Word) : ℕ → ℤ :=
  let q := quotient d r c B
  fun j => (q.getD j 0).val

theorem correction_digit_eq (d r : ℕ) (c : ℕ → ℤ) (B : Word) (j : ℕ) :
    correction d r c B j=RoughDeterministicSeeds.correctionDigit d r c (BitOrderedBinarySeed.polynomial B) j := by
  unfold correction RoughDeterministicSeeds.correctionDigit
  have h : (poly (quotient d r c B)).coeff j=
      (RoughDeterministicSeeds.correction d r c (BitOrderedBinarySeed.polynomial B)).coeff j :=
    congrArg (fun p : (ZMod 2)[X] => p.coeff j) (quotient_eq d r c B)
  rw [BitCantorDenseCoefficients.coeff_eq] at h
  exact congrArg (fun x : ZMod 2 => (x.val:ℤ)) h

theorem correction_eq (d r : ℕ) (c : ℕ → ℤ) (B : Word) :
    correction d r c B=RoughDeterministicSeeds.correctionDigit d r c (BitOrderedBinarySeed.polynomial B) :=
  funext (correction_digit_eq d r c B)

def seed (N n height : ℕ) (odd : Odd N) (large : 4≤height) : Seed N n height :=
  let B := BitOrderedBinarySeed.seed (n+2) (by omega)
  let c := fun Q r => digits Q r (n+2) (N:ℤ)
  let binaryWord := BitOrderedBinarySeed.word (n+2)
  let e := fun Q r => correction (n+2) r (c Q r) binaryWord
  ⟨B.f,B.monic,B.irred,B.exactDegree,⟨c,e,by
    intro Q hQ r hr
    simpa only [c,e,B,binaryWord,BitOrderedBinarySeed.seed,digits_eq,correction_eq,RoughDeterministicSeeds.base] using
      (RoughDeterministicSeeds.base N n height large odd B.f B.irred B.exactDegree).valid Q hQ r hr⟩⟩

theorem form_eq (N n height : ℕ) (odd : Odd N) (large : 4≤height) (Q r : ℕ) :
    (seed N n height odd large).base.form Q r =
      RoughDeterministicSeeds.form N n Q r (seed N n height odd large).binary := by
  simp only [seed,BaseFamily.form,RoughDeterministicSeeds.form,BitOrderedBinarySeed.seed,digits_eq,correction_eq]

open BitSeedSelection.IntegerSchedule
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

private theorem relabel_eq {N n h n' h' : ℕ} (degree : n=n') (height : h=h') (odd : Odd N)
    (fit : 4≤h) (fit' : 4≤h') :
    BitSeedSelection.relabel degree height (seed N n h odd fit)=seed N n' h' odd fit' := by
  subst n'; subst h'; rfl

def mainSeed {k N : ℕ} (ready : BitPublicAttempt.Ready k N) : Seed N (BitPublicAttempt.mainIndex N) (M N) :=
  let pos := Nat.size_pos.mp ready.positiveBits
  let h := mainHeight_eq pos
  let d := congrArg (fun i : ℕ => i-2) (mainDegree_eq pos)
  show Seed N (FifthWindowCase.mainDegree N-2) (M N) from
    d ▸ h ▸ seed N (mainDegree N-2) (mainHeight N)
      (Nat.odd_iff.mpr ready.1) (h.symm ▸ ready.2.2.1)

def auxiliarySeed {k N : ℕ} (ready : BitPublicAttempt.Ready k N) : Seed N (BitPublicAttempt.auxiliaryIndex k N) (fieldHeight k N) :=
  let pos := Nat.size_pos.mp ready.positiveBits
  let h := auxiliaryHeight_eq (k:=k) pos
  let d := congrArg (fun i : ℕ => i-2) (auxiliaryDegree_eq (k:=k) pos)
  show Seed N (LateAuxiliarySchedule.fieldDegree k N-2) (fieldHeight k N) from
    d ▸ h ▸ seed N (auxiliaryDegree k N-2) (auxiliaryHeight k N)
      (Nat.odd_iff.mpr ready.1) (h.symm ▸ ready.2.2.2.1)

theorem main_value {k N : ℕ} (ready : BitPublicAttempt.Ready k N) :
    mainSeed ready=seed N (BitPublicAttempt.mainIndex N) (M N) (Nat.odd_iff.mpr ready.1) ready.2.2.1 := by
  unfold mainSeed
  dsimp only
  apply relabel_eq

theorem auxiliary_value {k N : ℕ} (ready : BitPublicAttempt.Ready k N) :
    auxiliarySeed ready=seed N (BitPublicAttempt.auxiliaryIndex k N) (fieldHeight k N)
      (Nat.odd_iff.mpr ready.1) ready.2.2.2.1 := by
  unfold auxiliarySeed
  dsimp only
  apply relabel_eq

end BitOrderedBaseSeed

set_option linter.hashCommand false in
#print axioms BitOrderedBaseSeed.form_eq
