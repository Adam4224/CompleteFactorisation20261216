module

public import PrintedSmallFactorPreliminary

@[expose] public section

/-! The rough stage on the same tape starts at the unread suffix of the
preliminary caller. A returned proper divisor bypasses the continuation. -/
noncomputable section
namespace PrintedSmallFactorCursor

open PrintedSmallFactorPreliminary
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open SmallFactorBranch SmallFactorPreparation SmallFactorStreamedTrials
open scoped Topology

def readInput (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    Input (Option (Divisor N)) :=
  match power N with
  | some v => ret (some (powerFactor v))
  | none =>
    transform (SmallFactorStreamedWalk.execute rh grh (cutoff N) (confidence N) N N pos)
      (fun t => firstDivisor N (SmallPart.extract (cutoff N) t).1)

theorem run_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N)
    (w : List Bool) : run rh grh N pos w = (readInput rh grh N pos w).bind (fun z => z.1) := by
  cases h : power N with
  | some v => simp [run,readInput,h,ret]
  | none =>
    cases hw : SmallFactorStreamedWalk.execute rh grh (cutoff N) (confidence N) N N pos w with
    | none => simp [run,readInput,h,SmallFactorStreamedGuarantee.output,hw,transform,thenRead]
    | some v =>
      rcases v with ⟨t,rest⟩
      simp [run,readInput,h,SmallFactorStreamedGuarantee.output,hw,transform,thenRead,ret]

def reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    Reader (Option (Divisor N)) :=
  match power N with
  | some v => .done (some (powerFactor v))
  | none => mapped (SmallFactorFairTree.walk rh grh (cutoff N) (confidence N) N N pos)
      (fun t => firstDivisor N (SmallPart.extract (cutoff N) t).1)

theorem reader_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    (reader rh grh N pos).read = readInput rh grh N pos := by
  cases h : power N with
  | some v => simp only [reader,readInput,h]; rfl
  | none => rw [reader,readInput,h,read_map,SmallFactorStreamedWalk.agrees]

theorem depth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) :
    (reader rh grh N pos).depth≤wordBits N := by
  cases h : power N with
  | some v => simp [reader,h,Reader.depth]
  | none =>
    rw [reader,h]
    apply (SmallFactorFairBlocks.depth_map _ _).trans
    exact (SmallFactorFairTree.depth rh grh (cutoff N) (confidence N) N N N pos le_rfl).trans
      (Nat.mul_le_mul_right _ (SmallFactorTreePrice.chargeBits pos))

def joined (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N)
    (m : ℕ) (roughStage : List Bool → Option (Divisor N)) (w : List Bool) :
    Option (Divisor N) :=
  match readInput rh grh N pos w with
  | none => none
  | some (some d,_) => some d
  | some (none,rest) => roughStage (rest.take m)

theorem reached_law (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (pos : 0<N) (m : ℕ)
    (pay : Option (Divisor N)→List Bool→ℝ) :
    uniform (wordBits N+m) (fun w => match readInput rh grh N pos w with
      | none => 0 | some (divisor,rest) => pay divisor (rest.take m)) =
    (reader rh grh N pos).mean (fun v => uniform m (pay v)) := by
  refine Eq.trans ?_ (uniform_suffix _ _ _ (depth rh grh N pos) pay)
  apply congrArg (uniform _)
  funext w
  rw [reader_eq]
  cases readInput rh grh N pos w with
  | none => rfl
  | some x => cases x; rfl

theorem watchdog_miss_charge (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : LPPStarkGeometry.Proposition42) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ pos : 0<N, NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N → ∀ B : ℝ, 0≤B →
      ∀ cost : List Bool→ℝ, (∀ w, cost w≤miss (run rh grh N pos w)*B) →
      uniform (wordBits N) cost ≤ (2*(N.size:ℝ)*Real.exp (-64*(N.size:ℝ)))*B := by
  have mul_uniform (b : ℕ) (f : List Bool→ℝ) (B : ℝ) :
      uniform b (fun w => f w*B)=uniform b f*B := by
    induction b generalizing f with
    | zero => rfl
    | succ b ih =>
      simp only [uniform]
      rw [ih (fun w => f (false::w)),ih (fun w => f (true::w))]
      ring
  filter_upwards [printed_failure rh grh stark picard geometry] with N price
  intro pos test inad B B0 cost bound
  calc
    _ ≤ uniform (wordBits N) (fun w => miss (run rh grh N pos w)*B) :=
      uniform_mono _ _ _ (fun w _ => bound w)
    _ = uniform (wordBits N) (fun w => miss (run rh grh N pos w))*B := mul_uniform _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (price pos test inad) B0

end PrintedSmallFactorCursor
set_option linter.hashCommand false in
#print axioms PrintedSmallFactorCursor.reached_law
set_option linter.hashCommand false in
#print axioms PrintedSmallFactorCursor.watchdog_miss_charge
