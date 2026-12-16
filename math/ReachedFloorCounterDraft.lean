module

public import ReachedProductMeanDraft
public import LateMainSourceWork

@[expose] public section

/-! The three native quotas on a live source, with records used only at reached trials. -/
noncomputable section
namespace ReachedFloorCounterDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome Tape)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls charge counted)
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 350000

local instance tapeNonempty {T : Type*} [Nonempty T] : ∀ raw, Nonempty (Tape T raw)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | raw+1 =>
    letI : Nonempty (Tape T raw) := tapeNonempty raw
    inferInstanceAs (Nonempty (T × Tape T raw))

def zeroCalls : Calls := ⟨0,0,0⟩

def drive {N : ℕ} (once : Reader (Result N Unit)) :
    ℕ → ℕ → ℕ → Reader (Calls × Outcome N Word)
  | 0,_,_ => .done (zeroCalls,.failed)
  | _+1,0,_ => .done (zeroCalls,.failed)
  | _+1,_+1,0 => .done (zeroCalls,.failed)
  | raw+1,alg+1,cand+1 => once.bind fun z =>
    let c := charge z
    if z.outcome.failedFlag then
      (drive once raw (alg+1-c.algebraic) (cand+1-c.candidates)).bind fun r =>
        .done (c.add r.1,r.2)
    else .done (c,z.outcome)

def onBook {N : ℕ} {T : Type} (step : T → Result N Unit) (raw alg cand : ℕ)
    (t : Tape T raw) : Calls × Outcome N Word :=
  let r := counted (fun _ => step) (MainInternalFreshTape.toList raw t) alg cand ()
  (r.1,r.2.2)

theorem counted_mean {N : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (step : T → Result N Unit) (once : Reader (Result N Unit))
    (localLaw : ∀ g : Result N Unit → ℝ, once.mean g = avg (fun t => g (step t)))
    (raw alg cand : ℕ) (pay : Calls × Outcome N Word → ℝ) :
    (drive once raw alg cand).mean pay =
      avg (fun t : Tape T raw => pay (onBook step raw alg cand t)) := by
  induction raw generalizing alg cand pay with
  | zero =>
    simp only [drive, onBook, counted, MainInternalFreshTape.toList, mean, avg_const, zeroCalls]
  | succ raw ih =>
    cases alg with
    | zero =>
      refine (avg_const (Tape T (raw+1)) (pay (zeroCalls,.failed))).symm.trans ?_
      apply congrArg avg
      funext t
      obtain ⟨_,_⟩ := t
      rfl
    | succ alg =>
      cases cand with
      | zero =>
        refine (avg_const (Tape T (raw+1)) (pay (zeroCalls,.failed))).symm.trans ?_
        apply congrArg avg
        funext t
        obtain ⟨_,_⟩ := t
        rfl
      | succ cand =>
        let branch (z : Result N Unit) : Reader (Calls × Outcome N Word) :=
          let c := charge z
          if z.outcome.failedFlag then
            (drive once raw (alg+1-c.algebraic) (cand+1-c.candidates)).bind fun r =>
              .done (c.add r.1,r.2)
          else .done (c,z.outcome)
        let bookBranch (z : Result N Unit) (tail : Tape T raw) : Calls × Outcome N Word :=
          let c := charge z
          if z.outcome.failedFlag then
            let q := onBook step raw (alg+1-c.algebraic) (cand+1-c.candidates) tail
            (c.add q.1,q.2)
          else (c,z.outcome)
        have conditional (z : Result N Unit) :
            (branch z).mean pay = avg (fun t => pay (bookBranch z t)) := by
          by_cases yes : z.outcome.failedFlag = true
          · simp only [branch, bookBranch, if_pos yes, mean_bind, mean]
            exact ih (alg+1-(charge z).algebraic) (cand+1-(charge z).candidates) _
          · simp only [branch, bookBranch, if_neg yes, mean, avg_const]
        rw [drive, mean_bind, localLaw]
        change avg (fun t : T => (branch (step t)).mean pay) = _
        simp_rw [conditional]
        calc
          _ = avg (fun z : T × Tape T raw => pay (bookBranch (step z.1) z.2)) :=
            (avg_prod (fun t u => pay (bookBranch (step t) u))).symm
          _ = _ := by
            apply congrArg avg
            funext t
            rcases t with ⟨head,tail⟩
            have stay : (step head).next = () := Subsingleton.elim _ _
            cases hb : (step head).outcome.failedFlag <;>
              simp only [bookBranch, onBook, MainInternalFreshTape.toList, counted, hb, stay,
                Bool.false_eq_true, if_true, if_false]

open LateMainSourceSearch (RatCoins AlgCoins Address)
open LateSourceCommonQuota (domain)
open FifthPrintedStoppedSource (algebraicInverse rawInverse rawFromInverse)
open RoutedSourceTransaction (RankBlock algebraicCap candidateCap)

theorem source_mean (k N : ℕ) (i : Fin 5) (n p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    {C : Type} [Fintype C] [Nonempty C] (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (once : Reader (Result N Unit))
    (localLaw : ∀ g : Result N Unit → ℝ, once.mean g =
      avg (fun t : RankBlock (domain k N i p Q r) (RatCoins N) (AlgCoins k N i)
        (Tape C (N.size+1)) => g (LateMainSourceFloor.trial k N i n p Q r f xs bad descend t)))
    (pay : Calls × Outcome N Word → ℝ) :
    let z := LatePrivateCutoffs.zetaQ k
    (drive once (rawFromInverse (rawInverse z N) N)
      (algebraicCap N (algebraicInverse z N)) (candidateCap N)).mean pay =
      avg (fun t : Address k N i p Q r C =>
        let result := LateMainSourceWork.metered k N i n p Q r f xs bad descend t
        pay (result.1,result.2.2)) := by
  intro z
  let raw := rawFromInverse (LateMainSourceSearch.rawTapeInverse k N) N
  let alg := algebraicCap N (algebraicInverse z N)
  let cand := candidateCap N
  letI : Nonempty (Fin (FifthOwnRawSearch.rankSpace (domain k N i p Q r).card)) :=
    ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  have lengthEq : rawFromInverse (rawInverse z N) N = raw :=
    congrArg (fun b => rawFromInverse b N) (LateMainSourceSearch.rawTapeInverse_eq k N).symm
  rw [lengthEq]
  simpa only [onBook, LateMainSourceWork.metered, raw, alg, cand, z] using!
    counted_mean (LateMainSourceFloor.trial k N i n p Q r f xs bad descend)
      once localLaw raw alg cand pay

end ReachedFloorCounterDraft

set_option linter.hashCommand false in
#print axioms ReachedFloorCounterDraft.source_mean
