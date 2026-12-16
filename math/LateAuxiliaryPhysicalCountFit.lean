module

public import LateAuxiliaryPhysicalFibre
public import PhysicalLateMarkedCount

@[expose] public section

/-! Astra 6.2. The physical auxiliary count uses the very same rational
draw and finite coefficient tape as the local analytic estimates. -/
noncomputable section
namespace LateAuxiliaryPhysicalCountFit

open Finset FiniteExpectation OriginalFieldLaw FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryPhysicalLaw NativeAuxiliarySamplerLaw
open NativeAuxiliaryAcceptedCount (Word)
open LateAuxiliaryProjectionReference (weightedReference)
open PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 19500

variable {N : ℕ} (S : LateAuxiliaryRationalTape.Setup N)

theorem markedNumerator (pr : S.q.Prime) (large : 64≤N.size)
    (F : ℕ→ℕ→ZMod S.q→Word→ℝ) :
    PhysicalRootedLaw.count (raw S) (mark S) (fun z=>F z.1.1.1 z.1.1.2 z.2 z.1.2)=
      markedMean (AuxiliaryActualRootLaw.sampler N large) S.height S.f F := by
  rw [LateAuxiliaryPhysicalFibre.primeCount S pr]
  unfold PhysicalRootedLaw.count raw
  let G := fun Q r xs=>∑t : ZMod S.q,if marked Q r (S.f Q r) t xs then F Q r t xs else 0
  change ((joint (PhysicalUnmarkedLaw.rational S.height S.env) (fun _=>coeff S.n N S.jp)).mean
    (fun z=>G z.1.1 z.1.2 z.2))=_
  rw [PhysicalUnmarkedLaw.integrate (coeff S.n N S.jp) S.height S.env G]
  have h (Q r : ℕ) :
      (coeff S.n N S.jp).mean (G Q r)=SamplerTransfer.vector (AuxiliaryActualRootLaw.sampler N large).mean
        (S.n+2) (G Q r) :=
    OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  simp_rw [h]
  rfl

theorem ownNumerator (one : S.q=1) (F : ℕ→ℕ→Word→ℝ) :
    PhysicalRootedLaw.count (raw S) (mark S) (fun z=>F z.1.1.1 z.1.1.2 z.1.2)=
      originalMean S.height (fun Q r=>DyadicCoefficientDraw.tape
        (AuxiliaryPrintedScales.noise N) N.size (S.n+2) (F Q r)) := by
  rw [unmarkedCount S one (fun z=>F z.1.1 z.1.2 z.2)]
  unfold raw
  rw [PhysicalUnmarkedLaw.integrate (coeff S.n N S.jp) S.height S.env F]
  have h (Q r : ℕ) : (coeff S.n N S.jp).mean (F Q r)=DyadicCoefficientDraw.tape
      (AuxiliaryPrintedScales.noise N) N.size (S.n+2) (F Q r) :=
    OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  simp_rw [h]

def count {j : ℕ} {R : Row} (p : ℕ) (o : Request (exponent j R N))
    (Q a : ℕ) (s : ZMod S.q) (xs : Word) : ℝ :=
  AuxiliaryCompletedLaw.observed (LateAuxiliaryCountDecomposition.hits p Q a s (S.f Q a) o)
    (PhysicalAuxiliaryCountLaw.completed xs)

theorem markedComplete {j : ℕ} {R : Row} (p : ℕ) (o : Request (exponent j R N))
    (pr : S.q.Prime) (z : PhysicalRootedLaw.Tape) (s : ZMod S.q) (h : mark S z s) :
    count S p o z.1.1 z.1.2 s z.2=LateAuxiliaryCountDecomposition.hits p z.1.1 z.1.2 s
      (S.f z.1.1 z.1.2) o (PhysicalFiniteSampler.decode (S.n+2) z.2) := by
  have roots := h.2.resolve_left pr.ne_one
  have g : z.2=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (S.n+2) z.2) := roots.1
  simp only [count,PhysicalAuxiliaryCountLaw.completed,if_pos g,AuxiliaryCompletedLaw.observed,Option.elim_some]

theorem maskedNumerator {j : ℕ} {R : Row} (p : ℕ) (o : Request (exponent j R N))
    (pr : S.q.Prime) (large : 64≤N.size)
    (F : ℕ→ℕ→ZMod S.q→Word→ℝ→ℝ) :
    PhysicalRootedLaw.count (raw S) (mark S)
      (fun z=>F z.1.1.1 z.1.1.2 z.2 z.1.2 (count S p o z.1.1.1 z.1.1.2 z.2 z.1.2))=
      markedMean (AuxiliaryActualRootLaw.sampler N large) S.height S.f (fun Q a s xs=>
        F Q a s xs (LateAuxiliaryCountDecomposition.hits p Q a s (S.f Q a) o
          (PhysicalFiniteSampler.decode (S.n+2) xs))) := by
  rw [←markedNumerator S pr large]
  unfold PhysicalRootedLaw.count
  apply Law.congr
  intro z _
  apply sum_congr rfl
  intro s _
  by_cases h : mark S z s
  · simp only [if_pos h,markedComplete S p o pr z s h]
  · simp only [if_neg h]

end LateAuxiliaryPhysicalCountFit
#print axioms LateAuxiliaryPhysicalCountFit.markedNumerator
#print axioms LateAuxiliaryPhysicalCountFit.ownNumerator
#print axioms LateAuxiliaryPhysicalCountFit.maskedNumerator
