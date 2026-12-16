module

public import ReachedInternalDescentDraft
public import LatePrivateLaunchClock

@[expose] public section

/-! The concrete source-list Reader returns the recorded work and outcome together. -/
noncomputable section
namespace ReachedPrivateMeterDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open LatePrivatePhysicalSearch (Coins Addresses)
open PrivateFactorSearchLoop (slot consReturned)
open LatePrivateSourceList (Block)
open scoped Topology BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 350000

local instance finiteFamily (k N Q r : ℕ) :
    ∀ i : Fin 5, Fintype (Coins k N Q r i) := fun i =>
  LateInternalRecursiveMachine.familyFintype k N Q r
    (MainExecutedGateJoin.RatCoins N) (LateInternalExecutedAlgebraic.Coins k N)
    N.size.size (MainRoutedSchedule.route i)

local instance finiteBlock (k N Q r : ℕ) :
    ∀ p : ℕ, Fintype (Block k N Q r (Coins k N Q r) p) := fun p =>
  letI := finiteFamily k N Q r (slot N p)
  inferInstanceAs (Fintype (LateMainSourceSearch.Address k N
    (slot N p) p Q r (Coins k N Q r (slot N p))))

local instance finiteAddresses (k N Q r : ℕ) (fs : SmallPart.Factors) :
    Fintype (Addresses k N Q r fs) :=
  letI := finiteBlock k N Q r
  PrivateFactorSearchLoop.finiteCoins (Block k N Q r (Coins k N Q r)) fs

abbrev Returned (N : ℕ) := Outcome N (List ((ℕ×ℕ)×Word))

def execute (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d : ℕ) : SmallPart.Factors → Reader (ℝ × Returned N)
  | [] => .done (0,.row [])
  | pe::ps => (ReachedInternalDescentDraft.source rh grh k N (slot N pe.1) n pe.1 Q r f xs bad).bind
      fun z =>
        let c := LateMainSourceWork.chargeAmount k N C d (slot N pe.1) z.1
        match z.2 with
        | .failed => .done (c,.failed)
        | .factor u h => .done (c,.factor u h)
        | .row w => (execute rh grh k N n Q r f xs bad C d ps).bind
          fun y => .done (c+y.1,consReturned pe w y.2)

theorem execute_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d : ℕ) (fs : SmallPart.Factors) (pay : ℝ × Returned N → ℝ) :
    (execute rh grh k N n Q r f xs bad C d fs).mean pay =
      avg (fun t : Addresses k N Q r fs => pay (LatePrivateFloorMeter.execute k N n Q r f xs bad C d fs t)) := by
  induction fs generalizing pay with
  | nil => simp only [execute, mean, LatePrivateFloorMeter.execute, avg_const]
  | cons pe ps ih =>
    letI := LatePrivatePhysicalSearch.addressesNonempty k N Q r ps
    let i := slot N pe.1
    let head (u : Block k N Q r (Coins k N Q r) pe.1) :=
      let z := LateMainSourceWork.metered k N i n pe.1 Q r f xs bad
        (LateMainSourceFloorRecursion.descend k N n Q r f xs bad i) u
      (z.1,z.2.2)
    let tail := LatePrivateFloorMeter.execute k N n Q r f xs bad C d ps
    let charge := LateMainSourceWork.chargeAmount k N C d i
    let after (z : AuxiliaryExecutedCounters.Calls × Outcome N Word) : Reader (ℝ × Returned N) :=
      match z.2 with
      | .failed => .done (charge z.1,.failed)
      | .factor u h => .done (charge z.1,.factor u h)
      | .row w => (execute rh grh k N n Q r f xs bad C d ps).bind
        fun y => .done (charge z.1+y.1,consReturned pe w y.2)
    let onBook (z : AuxiliaryExecutedCounters.Calls × Outcome N Word) (t : Addresses k N Q r ps) :
        ℝ × Returned N := match z.2 with
      | .failed => (charge z.1,.failed)
      | .factor u h => (charge z.1,.factor u h)
      | .row w => (charge z.1+(tail t).1,consReturned pe w (tail t).2)
    have next (z : AuxiliaryExecutedCounters.Calls × Outcome N Word) :
        (after z).mean pay = avg (fun t => pay (onBook z t)) := by
      rcases z with ⟨u,o⟩
      cases o with
      | failed => simp only [after,onBook,Prod.fst,Prod.snd,mean,avg_const]
      | factor v h => simp only [after,onBook,Prod.fst,Prod.snd,mean,avg_const]
      | row w =>
        simp only [after,onBook,Prod.fst,Prod.snd,mean_bind,mean]
        exact ih (fun y => pay (charge u+y.1,consReturned pe w y.2))
    rw [execute, mean_bind, ReachedInternalDescentDraft.source_mean]
    change avg (fun t : Block k N Q r (Coins k N Q r) pe.1 => (after (head t)).mean pay) = _
    simp_rw [next]
    calc
      _ = avg (fun t : Block k N Q r (Coins k N Q r) pe.1 × Addresses k N Q r ps =>
          pay (onBook (head t.1) t.2)) := (avg_prod (fun u t => pay (onBook (head u) t))).symm
      _ = _ := by
        apply congrArg avg
        funext t
        rcases t with ⟨u,v⟩
        rfl

theorem physical_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d : ℕ) (fs : SmallPart.Factors) (fit : LateInternalFloorMachine.Fit k N Q r)
    (boxes : ∀ i : Fin 5,16≤FifthIncomingNormalization.M N*NativeLateMainSchedule.sourceWidth k N i)
    (positive : ∀ pe∈fs,0<pe.1) (pay : Returned N → ℝ) :
    (execute rh grh k N n Q r f xs bad C d fs).mean (fun z => pay z.2) =
      avg (fun t : Addresses k N Q r fs =>
        pay (LatePrivatePhysicalSearch.physicalRun k N n Q r f xs bad fs t)) := by
  rw [execute_mean]
  have result (t : Addresses k N Q r fs) :
      (LatePrivateFloorMeter.execute k N n Q r f xs bad C d fs t).2 =
        LatePrivateFloorSearch.run k N n Q r f xs bad fs t :=
    LatePrivateFloorMeter.result k N n Q r f xs bad C d fs t
  simp_rw [result]
  obtain ⟨perm,same⟩ := LatePrivateFloorSearch.coupled k N n Q r f xs bad fit boxes fs positive
  simp_rw [same]
  exact avg_equiv perm (fun t => pay (LatePrivatePhysicalSearch.physicalRun k N n Q r f xs bad fs t))

theorem launch_charge (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀{n Q r a : ℕ} (f : FieldIncidences.Form (n+2))
      (xs : List (Option ℤ)) (bad : ℤ) (st : MainPrivateScreenReports.State a),
    a≤N → (execute rh grh k N n Q r f xs bad C d st.factors).mean Prod.fst ≤
      Real.exp ((1921/2000:ℝ)*IntegerInputScales.H N) := by
  filter_upwards [LatePrivateFloorMeter.state late C d] with N h
  intro n Q r a f xs bad st ha
  let T := Addresses k N Q r st.factors
  letI : Nonempty T := LatePrivatePhysicalSearch.addressesNonempty k N Q r st.factors
  let X := Real.exp ((1921/2000:ℝ)*IntegerInputScales.H N)
  rw [execute_mean]
  have sum_le : (∑ t : T, (LatePrivateFloorMeter.execute k N n Q r f xs bad C d st.factors t).1) ≤
      ∑ _ : T, X := Finset.sum_le_sum (fun t _ => h f xs bad st t ha)
  calc
    _ ≤ avg (fun _ : T => X) := by
      unfold avg
      exact div_le_div_of_nonneg_right sum_le (Nat.cast_nonneg _)
    _ = _ := avg_const T X

end ReachedPrivateMeterDraft

set_option linter.hashCommand false in
#print axioms ReachedPrivateMeterDraft.execute_mean
set_option linter.hashCommand false in
#print axioms ReachedPrivateMeterDraft.physical_mean
set_option linter.hashCommand false in
#print axioms ReachedPrivateMeterDraft.launch_charge
