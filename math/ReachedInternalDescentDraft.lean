module

public import ReachedInternalLiveDraft
public import LateMainSourceFloorLink
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Follow the selected family coordinate at every depth of the same field. -/
noncomputable section
namespace ReachedInternalDescentDraft

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open ReachedInternalLiveDraft (GR GA)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open LateInternalRecursiveMachine (Key FamilyTape NodeTape legal)
open LateInternalGeometry (cut lower)
open NativeLateMainSchedule (levelBits)
open LateInternalStopped (rawCount)
open LateInternalRecursiveMachine (keyAt)
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 450000

abbrev Book (k N Q r h j : ℕ) := FamilyTape k N Q r (GR N) (GA k N) h j

local instance {k N : ℕ} (p : NativeLateMainIncoming.Incoming k N) : NeZero p.val :=
  ⟨(NativeLateMainIncoming.incomingData p).1.ne_zero⟩

local instance finiteFamily (k N Q r : ℕ) (i : Fin 5) :
    Fintype (LatePrivatePhysicalSearch.Coins k N Q r i) :=
  LateInternalRecursiveMachine.familyFintype k N Q r (GR N) (GA k N)
    N.size.size (MainRoutedSchedule.route i)

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ) :
    (fuel j : ℕ) → Key k N → Reader (Outcome N Word)
  | 0,_,_ => .done .failed
  | fuel+1,j,key =>
    let e := levelBits k N (j+1)
    if key.1.val≤2^e then
      if key.1.val≤2^cut k N e then run rh grh k N n Q r F bad fuel (j+1) key
      else
        let child := fun (q : ℕ) (s : ZMod q) =>
          if ok : legal k N q then run rh grh k N n Q r F bad fuel (j+1) (keyAt ok s)
          else .done .failed
        (ReachedInternalLiveDraft.live rh grh k N e n key.1.val Q r key.2 F bad child).bind
          fun z => .done z.2
    else .done .failed

def floor (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (fuel j : ℕ) (key : Key k N) (t : Book k N Q r fuel j) : Outcome N Word :=
  (LateInternalFloorMachine.run (LateInternalExecutedRecognition.internal k N n Q r F)
    bad fuel j key t ()).2

theorem run_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (fuel j : ℕ) (key : Key k N) (pay : Outcome N Word → ℝ) :
    (run rh grh k N n Q r F bad fuel j key).mean pay =
      avg (fun t : Book k N Q r fuel j => pay (floor k N n Q r F bad fuel j key t)) := by
  induction fuel generalizing j key pay with
  | zero => simp only [run, mean, floor, LateInternalFloorMachine.run, avg_const]
  | succ fuel ih =>
    let e := levelBits k N (j+1)
    let C := Book k N Q r fuel (j+1)
    letI : Fintype (Key k N) := inferInstance
    letI : DecidableEq (Key k N) := Classical.decEq _
    letI : Fintype C := LateInternalRecursiveMachine.familyFintype k N Q r
      (GR N) (GA k N) fuel (j+1)
    letI : Nonempty C := LateInternalRecursiveMachine.familyNonempty k N Q r
      (GR N) (GA k N) fuel (j+1)
    letI : Nonempty (Book k N Q r (fuel+1) j) := LateInternalRecursiveMachine.familyNonempty k N Q r
      (GR N) (GA k N) (fuel+1) j
    let K := fun q : Key k N => NodeTape k N Q r e (GR N) (GA k N) C q
    letI (q : Key k N) : Fintype (K q) := inferInstanceAs (Fintype
      (C × Tape (ReachedInternalLiveDraft.Leaf k N e Q r q.1.val q.2 C) (rawCount k N e)))
    letI : ∀ q : Key k N, Nonempty (K q) := fun q =>
      letI : Nonempty (Fin (FifthOwnRawSearch.rankSpace (LateInternalRanked.domain k N e Q r
          q.1.val q.2).card)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
      letI : Nonempty (ReachedInternalLiveDraft.Leaf k N e Q r q.1.val q.2 C) := inferInstance
      letI : Nonempty (Tape (ReachedInternalLiveDraft.Leaf k N e Q r q.1.val q.2 C)
          (rawCount k N e)) := MainInternalRecursiveExecution.tapeNonempty _ _
      inferInstanceAs (Nonempty (C × Tape _ (rawCount k N e)))
    letI : Nonempty (ReachedInternalLiveDraft.Rank k N e Q r key.1.val key.2) :=
      ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
    letI : Nonempty (Tape (ReachedInternalLiveDraft.Leaf k N e Q r key.1.val key.2 C)
        (rawCount k N e)) := MainInternalRecursiveExecution.tapeNonempty _ _
    by_cases cap : key.1.val≤2^e
    · by_cases carry : key.1.val≤2^cut k N e
      · have recursive_eq := ih (j+1) key pay
        simp only [run, floor, LateInternalFloorMachine.run, ←show e=levelBits k N (j+1) from rfl,
          if_pos cap, if_pos carry]
        change (run rh grh k N n Q r F bad fuel (j+1) key).mean pay =
          avg (fun t : Book k N Q r (fuel+1) j =>
            pay (floor k N n Q r F bad fuel (j+1) key (t key).1))
        rw [recursive_eq]
        let f : C→ℝ := fun c => pay (floor k N n Q r F bad fuel (j+1) key c)
        calc
          avg f = avg (fun cell : K key => f cell.1) :=
            (avg_fst (B:=Tape (ReachedInternalLiveDraft.Leaf k N e Q r key.1.val key.2 C)
              (rawCount k N e)) f).symm
          _ = _ := (avg_pi_at (A:=Key k N) (K:=K) key (fun cell => f cell.1)).symm
      · let reader (q : ℕ) (s : ZMod q) :=
          if ok : legal k N q then run rh grh k N n Q r F bad fuel (j+1) (keyAt ok s)
          else .done (.failed : Outcome N Word)
        let book (q : ℕ) (s : ZMod q) (t : C) :=
          if ok : legal k N q then floor k N n Q r F bad fuel (j+1) (keyAt ok s) t else .failed
        have child (q : ℕ) (s : ZMod q) (g : Outcome N Word → ℝ) :
            (reader q s).mean g = avg (fun t : C => g (book q s t)) := by
          by_cases ok : legal k N q
          · simpa only [reader,book,dif_pos ok] using ih (j+1) (keyAt ok s) g
          · simp only [reader,book,dif_neg ok,mean,avg_const]
        let Active := Tape (ReachedInternalLiveDraft.Leaf k N e Q r key.1.val key.2 C) (rawCount k N e)
        let work (t : Active) :=
          (LateInternalFloorTrial.frame k e key.1.val key.2
            (LateInternalExecutedRecognition.internal k N n Q r F) bad
            (fun (_ : Unit) q s c => ((),book q s c)) t ()).2.2
        have same (t : Active) :
            work t =
              (LateInternalFloorTrial.frame k e key.1.val key.2
                (LateInternalExecutedRecognition.internal k N n Q r F) bad
                (fun z q s c => if ok : legal k N q then
                  LateInternalFloorMachine.run (LateInternalExecutedRecognition.internal k N n Q r F)
                    bad fuel (j+1) (keyAt ok s) c z else (z,.failed)) t ()).2.2 := by
          have compare :
              (fun (_ : Unit) (q : ℕ) (s : ZMod q) (c : C) => ((),book q s c)) =
              (fun (z : Unit) (q : ℕ) (s : ZMod q) (c : C) =>
                if ok : legal k N q then
                  LateInternalFloorMachine.run (LateInternalExecutedRecognition.internal k N n Q r F)
                    bad fuel (j+1) (keyAt ok s) c z else (z,.failed)) := by
            funext z q s c
            cases z
            by_cases ok : legal k N q
            · simp only [book,dif_pos ok]
              apply Prod.ext
              · exact Subsingleton.elim _ _
              · rfl
            · simp only [book,dif_neg ok]
          exact congrArg (fun go => (LateInternalFloorTrial.frame k e key.1.val key.2
            (LateInternalExecutedRecognition.internal k N n Q r F) bad go t ()).2.2) compare
        simp only [run, floor, LateInternalFloorMachine.run,
          ←show e=levelBits k N (j+1) from rfl, if_pos cap, if_neg carry, mean_bind, mean]
        have price := ReachedInternalLiveDraft.live_mean rh grh
          k N e n key.1.val Q r key.2 F bad reader book child (fun z => pay z.2)
        change (ReachedInternalLiveDraft.live rh grh k N e n key.1.val Q r key.2 F bad reader).mean
          (fun z => pay z.2) = _
        change _ = avg (fun t : Active => pay (work t)) at price
        rw [price]
        calc
          _ = avg (fun x : C × Active => pay (work x.2)) := by
            rw [avg_prod (fun (_ : C) t => pay (work t)), avg_const]
          _ = avg (fun t : Book k N Q r (fuel+1) j => pay (work (t key).2)) :=
            (avg_pi_at (A:=Key k N) (K:=K) key (fun cell => pay (work cell.2))).symm
          _ = _ := by
            simp_rw [same]
            rfl
    · simp only [run, floor, LateInternalFloorMachine.run,
        ←show e=levelBits k N (j+1) from rfl, if_neg cap, mean, avg_const]

def launch (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (fuel j q : ℕ) (s : ZMod q) : Reader (Outcome N Word) :=
  if q≤2^lower k N then .done (.row [])
  else if ok : legal k N q then run rh grh k N n Q r F bad fuel j (keyAt ok s)
  else .done .failed

theorem launch_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (fuel j q : ℕ) (s : ZMod q) (pay : Outcome N Word → ℝ) :
    (launch rh grh k N n Q r F bad fuel j q s).mean pay =
      avg (fun t : Book k N Q r fuel j =>
        pay (LateMainSourceFloorRecursion.launch
          (LateInternalExecutedRecognition.internal k N n Q r F) bad fuel j q s t)) := by
  letI : Nonempty (Book k N Q r fuel j) :=
    LateInternalRecursiveMachine.familyNonempty k N Q r (GR N) (GA k N) fuel j
  by_cases base : q≤2^lower k N
  · simp only [launch, LateMainSourceFloorRecursion.launch, if_pos base, mean, avg_const]
  · by_cases ok : legal k N q
    · simpa only [launch, LateMainSourceFloorRecursion.launch, if_neg base, dif_pos ok, floor] using
        run_mean rh grh k N n Q r F bad fuel j (keyAt ok s) pay
    · simp only [launch, LateMainSourceFloorRecursion.launch, if_neg base, dif_neg ok, mean, avg_const]

/-- At the deepest live frame the child budgets are all exhausted. The theorem
still compares any weight on early factor, failure, and completed output. -/
theorem deepest_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (j : ℕ) (key : Key k N) (pay : Outcome N Word → ℝ) :
    (run rh grh k N n Q r F bad 1 j key).mean pay =
      avg (fun t : Book k N Q r 1 j => pay (floor k N n Q r F bad 1 j key t)) :=
  run_mean rh grh k N n Q r F bad 1 j key pay

def source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) :
    Reader (AuxiliaryExecutedCounters.Calls × Outcome N Word) :=
  ReachedFloorTrialDraft.sourceReader rh grh k N i n p Q r f xs bad
    (launch rh grh k N n Q r (MainParentChildIncidences.tapeForm Q r f xs)
      bad N.size.size (MainRoutedSchedule.route i))

theorem source_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ)
    (pay : AuxiliaryExecutedCounters.Calls × Outcome N Word → ℝ) :
    (source rh grh k N i n p Q r f xs bad).mean pay =
      avg (fun t : LateMainSourceSearch.Address k N i p Q r (LatePrivatePhysicalSearch.Coins k N Q r i) =>
        let z := LateMainSourceWork.metered k N i n p Q r f xs bad
          (LateMainSourceFloorRecursion.descend k N n Q r f xs bad i) t
        pay (z.1,z.2.2)) := by
  let F := MainParentChildIncidences.tapeForm Q r f xs
  let h := N.size.size
  let j := MainRoutedSchedule.route i
  letI : Nonempty (Book k N Q r h j) :=
    LateInternalRecursiveMachine.familyNonempty k N Q r (GR N) (GA k N) h j
  exact ReachedFloorTrialDraft.source_mean rh grh k N i n p Q r f xs bad
    (LateMainSourceFloorRecursion.descend k N n Q r f xs bad i)
    (launch rh grh k N n Q r F bad h j)
    (fun q s g => launch_mean rh grh k N n Q r F bad h j q s g) pay

end ReachedInternalDescentDraft

set_option linter.hashCommand false in
#print axioms ReachedInternalDescentDraft.launch_mean
set_option linter.hashCommand false in
#print axioms ReachedInternalDescentDraft.source_mean
