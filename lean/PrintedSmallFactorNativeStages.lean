module

public import PrintedSmallFactorCursor
public import SmallFactorLiteralStages

@[expose] public section

/-! Replacing the stage generator's logical prime decision by the verified
polynomial primality predicate preserves the actual preliminary tape. -/
noncomputable section
namespace PrintedSmallFactorNativeStages

open Filter FairStoppedSuffix FairStoppedSuffix.Reader
open scoped Topology
open SmallFactorBranch SmallFactorPreparation SmallFactorDispatcher
open SmallFactorStreamedTrials
open PrintedSmallFactorPreliminary

def node (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) (pos : 0<a) :
    Input (Outcome a) :=
  match SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a
      (GuardedCantorRecognition.cutoff y) pos with
  | .one h => SmallFactorStreamedWalk.skip a y L (.one h)
  | .prime h => SmallFactorStreamedWalk.skip a y L (.prime h)
  | .divide d => SmallFactorStreamedWalk.skip a y L (.divide d)
  | .compress w => SmallFactorStreamedWalk.skip a y L (.compress w)
  | .curves big _ =>
    letI : NeZero a := ⟨by omega⟩
    letI : Fact (1<a) := ⟨big⟩
    transform (SmallFactorLiteralStages.streamed a y L)
      (fun z => match z with | some d => Outcome.divide d | none => Outcome.exhausted big)

theorem node_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) (pos : 0<a) :
    node rh grh a y L pos = SmallFactorStreamedWalk.node rh grh a y L pos := by
  unfold node SmallFactorStreamedWalk.node
  cases SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a (GuardedCantorRecognition.cutoff y) pos with
  | one h => rfl
  | prime h => rfl
  | divide d => rfl
  | compress w => rfl
  | curves big comp =>
    letI : NeZero a := ⟨by omega⟩
    letI : Fact (1<a) := ⟨big⟩
    simp only [SmallFactorLiteralStages.streamed_eq rh grh]
    congr 1

def execute (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L : ℕ) :
    (h a : ℕ) → 0<a → Input (SmallPart.Tree a)
  | 0,a,pos => ret (leaf a pos)
  | h+1,a,pos =>
    if one : a=1 then ret (one ▸ SmallPart.Tree.one) else
    thenRead (node rh grh a y L pos) (SmallFactorStreamedWalk.afterInput (execute rh grh y L h))

theorem execute_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a : ℕ) (pos : 0<a) :
    execute rh grh y L h a pos=SmallFactorStreamedWalk.execute rh grh y L h a pos := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    rw [execute,SmallFactorStreamedWalk.execute,node_eq]
    have eq : execute rh grh y L h=SmallFactorStreamedWalk.execute rh grh y L h := by
      funext a pos
      exact ih a pos
    rw [eq]

def readInput (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    Input (Option (Divisor N)) :=
  match power N with
  | some v => ret (some (powerFactor v))
  | none =>
    transform (execute rh grh (PrintedSmallFactorPreliminary.cutoff N) (confidence N) N N pos)
      (fun t => firstDivisor N (SmallPart.extract (PrintedSmallFactorPreliminary.cutoff N) t).1)

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    readInput rh grh N pos=PrintedSmallFactorCursor.readInput rh grh N pos := by
  unfold readInput PrintedSmallFactorCursor.readInput
  cases power N with
  | some v => rfl
  | none => rw [execute_eq]

theorem actual_failure (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : LPPStarkGeometry.Proposition42) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ N : ℕ in atTop, ∀ pos : 0<N, NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N →
      uniform (wordBits N) (fun w => miss ((readInput rh grh N pos w).bind (fun z => z.1))) ≤
        2*(N.size:ℝ)*Real.exp (-64*(N.size:ℝ)) := by
  simpa only [actual,←PrintedSmallFactorCursor.run_eq] using printed_failure rh grh stark picard geometry

end PrintedSmallFactorNativeStages
set_option linter.hashCommand false in
#print axioms PrintedSmallFactorNativeStages.actual_failure
