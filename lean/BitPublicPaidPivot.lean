module

public import Batteries.Tactic.OpenPrivate
public import BitAuxiliaryPaidMounted
public import BitPublicPivotCursor

@[expose] public section

/-! Astra 6.2. Process the ordered demand and field lists on the reached
suffix, billing only the attempts actually entered. -/
namespace BitPublicPaidPivot

open BitAuxiliaryPaidDrive (Pay cursor ret map map_value bind bind_value)
open BitAuxiliaryPaidPoint (extra extra_value)
open BitAuxiliaryNumberSchedule (Schedule)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open ReachedAuxiliaryPivot (Returned)
open LateAuxiliaryOrderedPivot (Draw)
open PrivateFactorSearchLoop (consReturned)
open SmallFactorStreamedTrials (Input thenRead transform)
open KalaiAdaptiveTranscript (Log)
open PrivateWordProduct (Records)
open OriginalPhysicalSetupPool (physical auxRun)
open ReachedAuxiliaryPivot (tag)

set_option maxHeartbeats 7500000
set_option maxRecDepth 22000

def scan {N : ℕ} {X : Type} (tick : ℕ) :
    (m : ℕ)→(Fin m→Pay (Outcome N X))→Pay (Outcome N X)
  | 0,_=>ret .failed
  | m+1,f=>extra tick <| bind (f 0) fun out=> match out with
    | .failed=>scan tick m (fun i=>f i.succ)
    | .factor d h=>ret (.factor d h)
    | .row x=>ret (.row x)

theorem scan_value {N : ℕ} {X : Type} (tick m : ℕ) (f : Fin m→Pay (Outcome N X)) :
    cursor (scan tick m f)=BitPublicPivotCursor.scanCursor m (fun i=>cursor (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scan,BitPublicPivotCursor.scanCursor]
    rw [extra_value,bind_value]
    apply congrArg (thenRead (cursor (f 0)))
    funext out
    cases out with
    | failed => exact ih (fun i=>f i.succ)
    | factor d h => rfl
    | row x => rfl

theorem scan_bound {N : ℕ} {X : Type} (tick U m : ℕ) (f : Fin m→Pay (Outcome N X))
    (cap : ∀i bits,(f i bits).1≤U) (bits : List Bool) :
    (scan tick m f bits).1≤m*(tick+U) := by
  induction m generalizing bits with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have head := cap 0 bits
    simp only [scan,extra,BitAuxiliaryPaidDrive.bind,Nat.succ_mul]
    cases (f 0 bits).2 with
    | none => exact (Nat.add_le_add_left head tick).trans (Nat.le_add_left _ _)
    | some got =>
      obtain ⟨out,tail⟩ := got
      cases out with
      | failed =>
        have suffix := ih (fun i=>f i.succ) (fun i=>cap i.succ) tail
        change tick+((f 0 bits).1+(scan tick m (fun i=>f i.succ) tail).1)≤m*(tick+U)+(tick+U)
        omega
      | factor d h =>
        change tick+((f 0 bits).1+0)≤_
        rw [Nat.add_zero]
        exact (Nat.add_le_add_left head tick).trans (Nat.le_add_left _ _)
      | row x =>
        change tick+((f 0 bits).1+0)≤_
        rw [Nat.add_zero]
        exact (Nat.add_le_add_left head tick).trans (Nat.le_add_left _ _)

def queue {N s : ℕ} (tick : ℕ) (atPrime : ℕ→Pay (Outcome N (Fin s×Word))) :
    List ℕ→Pay (Returned N s)
  | []=>ret (.row [])
  | p::ps=>extra tick <| bind (atPrime p) fun out=>match out with
    | .failed=>ret .failed
    | .factor d h=>ret (.factor d h)
    | .row w=>map (queue tick atPrime ps) (consReturned (p,1) w)

theorem queue_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tick N : ℕ) (S : Schedule)
    (xs : List Draw) {n : ℕ} (setup : Fin xs.length→Outcome N (FieldIncidences.Form (n+2)))
    (bad : Fin xs.length→ℤ) (atPrime : ℕ→Pay (Outcome N (Fin xs.length×Word)))
    (same : ∀p,cursor (atPrime p)=BitPublicPivotCursor.fields rh grh N S xs setup bad p) (ps : List ℕ) :
    cursor (queue tick atPrime ps)=BitPublicPivotCursor.queue rh grh N S xs setup bad ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [queue,BitPublicPivotCursor.queue]
    rw [extra_value,bind_value,same p]
    apply congrArg (thenRead (BitPublicPivotCursor.fields rh grh N S xs setup bad p))
    funext out
    cases out with
    | failed => rfl
    | factor d h => rfl
    | row w => rw [map_value,ih]

theorem queue_bound {N s : ℕ} (tick U : ℕ) (atPrime : ℕ→Pay (Outcome N (Fin s×Word)))
    (cap : ∀p bits,(atPrime p bits).1≤U) (ps : List ℕ) (bits : List Bool) :
    (queue tick atPrime ps bits).1≤ps.length*(tick+U) := by
  induction ps generalizing bits with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have head := cap p bits
    simp only [queue,extra,BitAuxiliaryPaidDrive.bind,List.length_cons,Nat.succ_mul]
    cases (atPrime p bits).2 with
    | none => exact (Nat.add_le_add_left head tick).trans (Nat.le_add_left _ _)
    | some got =>
      obtain ⟨out,tail⟩ := got
      cases out with
      | failed =>
        change tick+((atPrime p bits).1+0)≤_
        rw [Nat.add_zero]
        exact (Nat.add_le_add_left head tick).trans (Nat.le_add_left _ _)
      | factor d h =>
        change tick+((atPrime p bits).1+0)≤_
        rw [Nat.add_zero]
        exact (Nat.add_le_add_left head tick).trans (Nat.le_add_left _ _)
      | row x =>
        have suffix := ih tail
        change tick+((atPrime p bits).1+(queue tick atPrime ps tail).1)≤ps.length*(tick+U)+(tick+U)
        omega

def fields (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee tick N : ℕ) (S : Schedule)
    (xs : List Draw) {n : ℕ} (form : Fin xs.length→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (p : ℕ) : Pay (Outcome N (Fin xs.length×Word)) :=
  scan tick xs.length fun i=>
    let z := xs.get i
    map (BitAuxiliaryPaidMounted.source rh grh fee tick N S z.1 z.2.1 p (form i) (bad i)) (tag i)

theorem fields_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee tick N : ℕ) (S : Schedule)
    (xs : List Draw) {n : ℕ} (form : Fin xs.length→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (p : ℕ) : cursor (fields rh grh fee tick N S xs form bad p)=
      BitPublicPivotCursor.fields rh grh N S xs (fun i=>.row (form i)) bad p := by
  simp only [fields,scan_value,map_value,BitAuxiliaryPaidMounted.source_value,
    BitPublicPivotCursor.fields,BitPublicPivotCursor.attempt]

theorem fields_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee tick N : ℕ) (S : Schedule)
    (xs : List Draw) {n : ℕ} (form : Fin xs.length→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (price : BitAuxiliaryNumberSchedule.Frame→ℕ) (p : ℕ)
    (support : ∀i : Fin xs.length, (xs.get i).1∈FifthIncoming.fieldPrimes S.height ∧
      (xs.get i).2.1∈FifthIncoming.offsets S.height)
    (cover : ∀i : Fin xs.length,BitAuxiliaryPaidMounted.Covers fee N S (xs.get i).1 (xs.get i).2.1
      price (S.first::S.tail)) (bits : List Bool) :
    (fields rh grh fee tick N S xs form bad p bits).1≤
      xs.length*(tick+BitAuxiliaryPaidMounted.sourceAllowance tick N S price) := by
  apply scan_bound
  intro i w
  exact BitAuxiliaryPaidMounted.source_bound rh grh fee tick N S (xs.get i).1 (xs.get i).2.1 p
    (form i) (bad i) price w (support i).1 (support i).2 (cover i)

def execute (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee tick j N : ℕ)
    (xs : List Draw) {n : ℕ} (form : Fin xs.length→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) {Obs Res : Type*} {l : ℕ} (L : Log Obs Records Res l) : Pay (Returned N xs.length) :=
  let S := BitAuxiliaryNumberSchedule.mount j N
  queue tick (fields rh grh fee tick N S xs (BitPublicPivotCursor.memo form) bad) (BitPublicPivotCursor.demands S.base L)

theorem execute_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee tick j N : ℕ) [NeZero N]
    (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (form : Fin xs.length→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ)
    {Obs Res : Type*} {l : ℕ} (L : Log Obs Records Res l)
    (auxOK : ∃Fs,auxRun (physical (N:=N) f) xs=.row Fs)
    (formed : ∀i : Fin xs.length,physical (N:=N) f (xs.get i)=.row (form i)) :
    cursor (execute rh grh fee tick j N xs form bad L)=BitPublicPivotCursor.execute rh grh j N xs f bad L := by
  obtain ⟨Fs,ready⟩ := auxOK
  simp only [execute,BitPublicPivotCursor.execute,ready,BitPublicPivotCursor.memo_value,formed]
  exact queue_value rh grh tick N _ xs _ _ _ (fields_value rh grh fee tick N _ xs form bad) _

end BitPublicPaidPivot

set_option linter.hashCommand false in
#print axioms BitPublicPaidPivot.execute_value
set_option linter.hashCommand false in
#print axioms BitPublicPaidPivot.queue_bound
