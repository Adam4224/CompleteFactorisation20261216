module

public import BitPrivateFrameInput
public import BitPrivatePointInput
public import BitPrivateChildrenInput
public import BitPrivateRankInput
public import BitPrivateReportInput

@[expose] public section

/-! An active internal frame uses the integer schedule for this level and
a cursor for the next depth. -/
namespace BitPrivateInternalInput

open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorStreamedTrials (Input ret transform)
open FifthPrintedGateWiring (reject)
open FifthRecursiveSourceTransaction (Result)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedCounters (Calls)
open LateInternalGeometry (cut lower upper)
open LateInternalStopped (rawCount algCount candCount childrenRoom)
open FifthIncomingNormalization (M y)
open FifthIncoming (fieldPrimes offsets)
open BitScreenArithmeticGenusPrefix (Trial ExactTrial)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500

structure Params where
  fieldSize : ℕ
  width : ℕ
  rational : ℕ
  lower : ℕ
  upper : ℕ
  cut : ℕ
  high : Bool
  room : ℕ
  raw : ℕ
  algebraic : ℕ
  candidates : ℕ

open scoped Classical in
noncomputable def reference (k N e : ℕ) : Params where
  fieldSize := M N
  width := NativeLateMainSchedule.width k N e
  rational := y N
  lower := lower k N
  upper := upper k N
  cut := cut k N e
  high := decide (MainInternalRationalOddsScale.high N e)
  room := childrenRoom N
  raw := rawCount k N e
  algebraic := algCount k N e
  candidates := candCount N

def norm {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ × ℕ) : ℕ :=
  (List.ofFn (fun i : Fin (d+1) => F i * LiteralPublicFlags.binaryPow (v.1 : ℤ) i.val *
    LiteralPublicFlags.binaryPow (v.2 : ℤ) (d-i.val))).sum.natAbs

theorem norm_eq {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ × ℕ) :
    norm F v = FieldIncidences.norm F v := by
  simp only [norm, FieldIncidences.norm, FieldIncidences.evaluation,
    ProjectiveRoots.homogeneous, List.sum_ofFn, LiteralPublicFlags.binary_pow]

def afterRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N p Q r s : ℕ) (cfg : Params) {n : ℕ} (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (child : ∀ q : ℕ, ZMod q → Input (Outcome N Word)) (rank : ℕ) : Input (Result N Unit) :=
  match PhysicalStripRank.decode p cfg.fieldSize cfg.width Q r s rank with
  | none => ret ⟨reject, (), .failed⟩
  | some v =>
    let a := r*v.2-Q*v.1
    let b := norm F v / p
    transform (BitPrivatePointInput.run N p cfg.rational (2^cfg.cut) a b v
      (fun w => BitPrivateReportInput.rational rh grh genus N cfg.rational a w)
      (fun w => BitPrivateReportInput.internal rh grh genus N cfg.lower cfg.upper cfg.cut cfg.high b w)
      (BitPrivateChildrenInput.descend (2^cfg.lower) cfg.room bad child v)) ReachedInternalLiveDraft.internalize

theorem at_rank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N e n p Q r : ℕ) (s : ZMod p)
    (F : FieldIncidences.Form (n+2)) (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (rank : ReachedInternalLiveDraft.Rank k N e Q r p s) :
    afterRank rh grh genus N p Q r s.val (reference k N e) F bad (fun q t => (child q t).read) rank.val =
      (ReachedInternalLiveDraft.atRank rh grh k N e n p Q r s F bad child rank).read := by
  cases hit : PhysicalStripRank.decode p (M N) (NativeLateMainSchedule.width k N e) Q r s.val rank.val with
  | none => simp only [afterRank, reference, ReachedInternalLiveDraft.atRank, hit]; rfl
  | some v =>
    have childEq : BitPrivateChildrenInput.descend (2^lower k N) (childrenRoom N) bad
        (fun q t => (child q t).read) v =
        fun a => (ReachedInternalLiveDraft.descendList k N bad child v a).read :=
      funext (BitPrivateChildrenInput.descend_eq k bad child v)
    simp only [afterRank, reference, ReachedInternalLiveDraft.atRank, hit, norm_eq,
      BitPrivateReportInput.rational_eq rh grh genus law, BitPrivateReportInput.internal_eq rh grh genus law,
      childEq, BitPrivatePointInput.run_eq rh grh, SmallFactorStreamedTrials.read_bind]
    rfl

def trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N p Q r s : ℕ) (cfg : Params) {n : ℕ} (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (child : ∀ q : ℕ, ZMod q → Input (Outcome N Word)) : Input (Result N Unit) :=
  BitPrivateRankInput.rankThen p cfg.fieldSize cfg.width Q r s
    (afterRank rh grh genus N p Q r s cfg F bad child)

theorem trial_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N e n p Q r : ℕ) (s : ZMod p)
    (F : FieldIncidences.Form (n+2)) (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (pp : 0 < p) (hq : Q ∈ fieldPrimes (M N)) (hr : r ∈ offsets (M N))
    (fit : PhysicalStripFibres.low (M N) (NativeLateMainSchedule.width k N e) ≤
      PhysicalStripFibres.high (M N) (NativeLateMainSchedule.width k N e)) :
    trial rh grh genus N p Q r s.val (reference k N e) F bad (fun q t => (child q t).read) =
      (ReachedInternalLiveDraft.trial rh grh k N e n p Q r s F bad child).read := by
  unfold trial ReachedInternalLiveDraft.trial
  exact BitPrivateRankInput.rank_then rh grh s rfl pp hq hr fit _ _
    (at_rank rh grh genus law k N e n p Q r s F bad child)

def live (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N p Q r s : ℕ) (cfg : Params) {n : ℕ} (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (child : ∀ q : ℕ, ZMod q → Input (Outcome N Word)) : Input (Calls × Outcome N Word) :=
  BitPrivateFrameInput.drive (fun w => trial rh grh genus N p Q r s cfg F bad child w)
    cfg.raw cfg.algebraic cfg.candidates

theorem live_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N e n p Q r : ℕ) (s : ZMod p)
    (F : FieldIncidences.Form (n+2)) (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (pp : 0 < p) (hq : Q ∈ fieldPrimes (M N)) (hr : r ∈ offsets (M N))
    (fit : PhysicalStripFibres.low (M N) (NativeLateMainSchedule.width k N e) ≤
      PhysicalStripFibres.high (M N) (NativeLateMainSchedule.width k N e)) :
    live rh grh genus N p Q r s.val (reference k N e) F bad (fun q t => (child q t).read) =
      (ReachedInternalLiveDraft.live rh grh k N e n p Q r s F bad child).read := by
  rw [live, ReachedInternalLiveDraft.live, trial_eq rh grh genus law k N e n p Q r s F bad child pp hq hr fit]
  exact BitPrivateFrameInput.drive_eq _ _ _ _

end BitPrivateInternalInput

set_option linter.hashCommand false in
#print axioms BitPrivateInternalInput.live_eq
