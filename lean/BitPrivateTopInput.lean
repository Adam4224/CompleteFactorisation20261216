module

public import BitPrivateInternalInput
public import LateMainSourceWork

@[expose] public section

/-! The tagged top source differs from an internal frame in its slope,
norm argument, report cutoff and committed row. -/
namespace BitPrivateTopInput

open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorStreamedTrials (Input ret)
open FifthPrintedGateWiring (Report reject)
open FifthRecursiveSourceTransaction (Result)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome ordered)
open AuxiliaryExecutedCounters (Calls)
open FifthIncomingNormalization (M y)
open FifthIncoming (fieldPrimes offsets)
open FifthPrintedStoppedSource (rawFromInverse rawInverse algebraicInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open BitScreenArithmeticGenusPrefix (Trial ExactTrial)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

structure Params where
  fieldSize : ℕ
  width : ℕ
  rational : ℕ
  base : ℕ
  target : ℕ
  raw : ℕ
  algebraic : ℕ
  candidates : ℕ

noncomputable def reference (k N : ℕ) (i : Fin 5) : Params where
  fieldSize := M N
  width := NativeLateMainSchedule.sourceWidth k N i
  rational := y N
  base := LatePrivateCutoffs.base k N
  target := NativeLateMainSchedule.childCeiling k N i
  raw := rawFromInverse (rawInverse (LatePrivateCutoffs.zetaQ k) N) N
  algebraic := algebraicCap N (algebraicInverse (LatePrivateCutoffs.zetaQ k) N)
  candidates := candidateCap N

def slope (p Q r : ℕ) : ZMod p := (r : ZMod p) * (Q : ZMod p)⁻¹

def afterRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N p Q r : ℕ) (s : ZMod p) (cfg : Params) {n : ℕ} (F : FieldIncidences.Form (n+2))
    (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Input (Outcome N Word)) (rank : ℕ) : Input (Result N Unit) :=
  match PhysicalStripRank.decode p cfg.fieldSize cfg.width Q r s.val rank with
  | none => ret ⟨reject, (), .failed⟩
  | some v =>
    let a := FifthPrintedGateWiring.rationalArgument p Q r v
    let b := BitPrivateInternalInput.norm F v
    BitPrivatePointInput.run N p cfg.rational cfg.target a b v
      (fun w => BitPrivateReportInput.rational rh grh genus N cfg.rational a w)
      (fun w => BitPrivateReportInput.combined rh grh genus N cfg.base cfg.target b w)
      (BitPrivateChildrenInput.descend cfg.base (N.size+1) bad child v)

def trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N p Q r : ℕ) (s : ZMod p) (cfg : Params) {n : ℕ} (F : FieldIncidences.Form (n+2))
    (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Input (Outcome N Word)) : Input (Result N Unit) :=
  BitPrivateRankInput.rankThen p cfg.fieldSize cfg.width Q r s.val
    (afterRank rh grh genus N p Q r s cfg F bad child)

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N p Q r : ℕ) (cfg : Params) {n : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Input (Outcome N Word)) : Input (Calls × Outcome N Word) :=
  let s := slope p Q r
  let F := FifthIncoming.sampledForm Q r f xs
  BitPrivateFrameInput.drive (fun w => trial rh grh genus N p Q r s cfg F bad child w)
    cfg.raw cfg.algebraic cfg.candidates

noncomputable def refChildren {N : ℕ} (k : ℕ) (bad : ℤ)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (v : ℕ × ℕ) (a : Report) :
    Reader (Outcome N (List Word)) :=
  ReachedFloorTrialDraft.childrenReader (fun q => child q (FifthSourceIncidence.pointSlope q v))
    (N.size+1) (ordered (LatePrivateCutoffs.base k N) bad a.factors)

private theorem child_eq {N : ℕ} (k : ℕ) (bad : ℤ)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (v : ℕ × ℕ) (a : Report) :
    BitPrivateChildrenInput.descend (LatePrivateCutoffs.base k N) (N.size+1) bad
      (fun q t => (child q t).read) v a = (refChildren k bad child v a).read := by
  simp only [BitPrivateChildrenInput.descend, BitPrivateChildrenInput.child_list,
    BitPrivateChildrenInput.children_eq, refChildren]

theorem at_rank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial) (law : ExactTrial genus)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (rank : ReachedFloorTrialDraft.RawRank k N i p Q r) :
    afterRank rh grh genus N p Q r (slope p Q r) (reference k N i) (FifthIncoming.sampledForm Q r f xs) bad
      (fun q t => (child q t).read) rank.val =
      (ReachedFloorTrialDraft.atRank rh grh k N i n p Q r f xs (refChildren k bad child) rank).read := by
  cases hit : PhysicalStripRank.decode p (M N) (NativeLateMainSchedule.sourceWidth k N i) Q r
      (slope p Q r).val rank.val with
  | none =>
    simp only [slope] at hit
    simp only [afterRank, reference, ReachedFloorTrialDraft.atRank, slope, hit]
    rfl
  | some v =>
    simp only [slope] at hit
    have childMap : BitPrivateChildrenInput.descend (LatePrivateCutoffs.base k N) (N.size+1) bad
        (fun q t => (child q t).read) v = fun a => (refChildren k bad child v a).read :=
      funext (child_eq k bad child v)
    simp only [afterRank, reference, ReachedFloorTrialDraft.atRank, slope, hit,
      BitPrivateInternalInput.norm_eq, BitPrivateReportInput.rational_eq rh grh genus law,
      BitPrivateReportInput.top_eq rh grh genus law, childMap,
      BitPrivatePointInput.run_eq rh grh, FifthPrintedGateWiring.algebraicArgument]

theorem trial_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial) (law : ExactTrial genus)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (pp : 0 < p) (hq : Q ∈ fieldPrimes (M N)) (hr : r ∈ offsets (M N))
    (fit : PhysicalStripFibres.low (M N) (NativeLateMainSchedule.sourceWidth k N i) ≤
      PhysicalStripFibres.high (M N) (NativeLateMainSchedule.sourceWidth k N i)) :
    trial rh grh genus N p Q r (slope p Q r) (reference k N i) (FifthIncoming.sampledForm Q r f xs) bad
      (fun q t => (child q t).read) =
      (ReachedFloorTrialDraft.trialReader rh grh k N i n p Q r f xs (refChildren k bad child)).read := by
  unfold trial ReachedFloorTrialDraft.trialReader
  exact BitPrivateRankInput.rank_then rh grh (slope p Q r) rfl pp hq hr fit _ _
    (at_rank rh grh genus law k N i n p Q r f xs bad child)

theorem run_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial) (law : ExactTrial genus)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (pp : 0 < p) (hq : Q ∈ fieldPrimes (M N)) (hr : r ∈ offsets (M N))
    (fit : PhysicalStripFibres.low (M N) (NativeLateMainSchedule.sourceWidth k N i) ≤
      PhysicalStripFibres.high (M N) (NativeLateMainSchedule.sourceWidth k N i)) :
    run rh grh genus N p Q r (reference k N i) f xs bad (fun q t => (child q t).read) =
      (ReachedFloorTrialDraft.sourceReader rh grh k N i n p Q r f xs bad child).read := by
  dsimp only [run]
  rw [trial_eq rh grh genus law k N i n p Q r f xs bad child pp hq hr fit]
  exact BitPrivateFrameInput.drive_eq _ _ _ _

end BitPrivateTopInput

set_option linter.hashCommand false in
#print axioms BitPrivateTopInput.run_eq
