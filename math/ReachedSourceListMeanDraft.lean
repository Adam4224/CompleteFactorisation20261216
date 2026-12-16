module

public import ReachedProductMeanDraft
public import LatePrivateFloorSearch

@[expose] public section

/-! Fold the exact local weighted laws on the actual reached factor list. -/
noncomputable section
namespace ReachedSourceListMeanDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open LatePrivatePhysicalSearch (Coins Addresses)
open LatePrivateSourceList (Block)
open PrivateFactorSearchLoop (consReturned)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 350000

local instance finiteFamily (k N Q r : ℕ) :
    ∀ i : Fin 5, Fintype (Coins k N Q r i) :=
  fun i => LateInternalRecursiveMachine.familyFintype k N Q r
    (MainExecutedGateJoin.RatCoins N) (LateInternalExecutedAlgebraic.Coins k N)
    N.size.size (MainRoutedSchedule.route i)

local instance finiteBlock (k N Q r : ℕ) :
    ∀ p : ℕ, Fintype (Block k N Q r (Coins k N Q r) p) :=
  fun p =>
    letI := finiteFamily k N Q r (PrivateFactorSearchLoop.slot N p)
    inferInstanceAs (Fintype (LateMainSourceSearch.Address k N
      (PrivateFactorSearchLoop.slot N p) p Q r (Coins k N Q r (PrivateFactorSearchLoop.slot N p))))

local instance finiteAddresses (k N Q r : ℕ) (fs : SmallPart.Factors) :
    Fintype (Addresses k N Q r fs) :=
  letI := finiteBlock k N Q r
  PrivateFactorSearchLoop.finiteCoins (Block k N Q r (Coins k N Q r)) fs

def execute {N : ℕ} (source : ℕ → Reader (Outcome N Word)) :
    SmallPart.Factors → Reader (Outcome N (List ((ℕ×ℕ)×Word)))
  | [] => .done (.row [])
  | pe::ps => (source pe.1).bind fun o => match o with
    | .failed => .done .failed
    | .factor d h => .done (.factor d h)
    | .row w => (execute source ps).bind fun tail => .done (consReturned pe w tail)

theorem floor_mean (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (source : ℕ → Reader (Outcome N Word))
    (fs : SmallPart.Factors)
    (localLaw : ∀ p : ℕ, ∀ g : Outcome N Word → ℝ, (source p).mean g =
      avg (fun t : Block k N Q r (Coins k N Q r) p =>
        g (LatePrivateFloorSearch.source k N n Q r f xs bad p t)))
    (pay : Outcome N (List ((ℕ×ℕ)×Word)) → ℝ) :
    (execute source fs).mean pay =
      avg (fun t : Addresses k N Q r fs =>
        pay (LatePrivateFloorSearch.run k N n Q r f xs bad fs t)) := by
  induction fs generalizing pay with
  | nil =>
    simp only [execute, mean, LatePrivateFloorSearch.run, PrivateFactorSearchLoop.run, avg_const]
  | cons pe ps ih =>
    let tail := LatePrivateFloorSearch.run k N n Q r f xs bad ps
    let branch (o : Outcome N Word) : Reader (Outcome N (List ((ℕ×ℕ)×Word))) := match o with
      | .failed => .done .failed
      | .factor d h => .done (.factor d h)
      | .row w => (execute source ps).bind fun t => .done (consReturned pe w t)
    let bookBranch (o : Outcome N Word) (t : Addresses k N Q r ps) :
        Outcome N (List ((ℕ×ℕ)×Word)) := match o with
      | .failed => .failed
      | .factor d h => .factor d h
      | .row w => consReturned pe w (tail t)
    have conditional (o : Outcome N Word) :
        (branch o).mean pay = avg (fun t => pay (bookBranch o t)) := by
      cases o with
      | failed => simp only [branch, bookBranch, mean, avg_const]
      | factor d h => simp only [branch, bookBranch, mean, avg_const]
      | row w =>
        simp only [branch, bookBranch, mean_bind, mean]
        exact ih (fun t => pay (consReturned pe w t))
    rw [execute, mean_bind, localLaw]
    change avg (fun t : Block k N Q r (Coins k N Q r) pe.1 =>
      (branch (LatePrivateFloorSearch.source k N n Q r f xs bad pe.1 t)).mean pay) = _
    simp_rw [conditional]
    calc
      _ = avg (fun t : Block k N Q r (Coins k N Q r) pe.1 × Addresses k N Q r ps =>
          pay (bookBranch (LatePrivateFloorSearch.source k N n Q r f xs bad pe.1 t.1) t.2)) :=
        (avg_prod (fun t u => pay (bookBranch
          (LatePrivateFloorSearch.source k N n Q r f xs bad pe.1 t) u))).symm
      _ = _ := by
        apply congrArg avg
        funext t
        rcases t with ⟨v,w⟩
        cases e : LatePrivateFloorSearch.source k N n Q r f xs bad pe.1 v <;>
          simp only [bookBranch, tail, LatePrivateFloorSearch.run, PrivateFactorSearchLoop.run,
            Prod.fst, Prod.snd, e]

/-- The checked rank permutation transports the full weighted law to the
original address book, including source failure and the first factor. -/
theorem physical_mean (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (source : ℕ → Reader (Outcome N Word))
    (fs : SmallPart.Factors)
    (fit : LateInternalFloorMachine.Fit k N Q r)
    (boxes : ∀ i : Fin 5,16≤FifthIncomingNormalization.M N*NativeLateMainSchedule.sourceWidth k N i)
    (positive : ∀ pe∈fs,0<pe.1)
    (localLaw : ∀ p : ℕ, ∀ g : Outcome N Word → ℝ, (source p).mean g =
      avg (fun t : Block k N Q r (Coins k N Q r) p =>
        g (LatePrivateFloorSearch.source k N n Q r f xs bad p t)))
    (pay : Outcome N (List ((ℕ×ℕ)×Word)) → ℝ) :
    (execute source fs).mean pay =
      avg (fun t : Addresses k N Q r fs =>
        pay (LatePrivatePhysicalSearch.physicalRun k N n Q r f xs bad fs t)) := by
  rw [floor_mean k N n Q r f xs bad source fs localLaw pay]
  obtain ⟨perm, eq⟩ := LatePrivateFloorSearch.coupled k N n Q r f xs bad fit boxes fs positive
  simp_rw [eq]
  exact avg_equiv perm (fun t => pay (LatePrivatePhysicalSearch.physicalRun k N n Q r f xs bad fs t))

end ReachedSourceListMeanDraft

set_option linter.hashCommand false in
#print axioms ReachedSourceListMeanDraft.physical_mean
