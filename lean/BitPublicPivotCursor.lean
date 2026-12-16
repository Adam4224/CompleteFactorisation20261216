module

public import Batteries.Tactic.OpenPrivate
public import BitAuxiliaryMountedSource
public import BitIntegerProbeCursor
public import BitSparseDirectCursor
public import ReachedEveryProbeTable

@[expose] public section

/-! Astra 6.2. The retained public demand list runs on the same unread
word as the checked sparse solve. Field and probe metadata are mounted once. -/
noncomputable section
namespace BitPublicPivotCursor

open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorStreamedTrials (Input ret thenRead transform read_bind)
open NativeMixedLedger
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open PrivateFactorSearchLoop (consReturned)
open KalaiAdaptiveTranscript (Log)
open FifthIncoming (fieldPrimes offsets)
open LateAuxiliarySchedule (fieldHeight)
open LateAuxiliaryOrderedPivot (Draw)
open ReachedAuxiliaryPivot (Returned)
open OriginalPhysicalSetupPool (auxRun physical)
open BitAuxiliaryNumberSchedule (Schedule mount)
open ReachedAuxiliaryPivot (scan chooseFirst tag)

set_option maxHeartbeats 7800000
set_option maxRecDepth 27000
set_option synthInstance.maxSize 6000

def memo {n : ℕ} {A : Type*} (f : Fin n→A) : Fin n→A :=
  (BitSparseIndexed.tabulate f).get

theorem memo_value {n : ℕ} {A : Type*} (f : Fin n→A) : memo f=f :=
  funext (BitSparseIndexed.get_tabulate f)

def scanCursor {N : ℕ} {A : Type} :
    (m : ℕ) → (Fin m→Input (Outcome N A)) → Input (Outcome N A)
  | 0,_ => ret .failed
  | m+1,f => thenRead (f 0) fun out =>
    match out with
    | .failed => scanCursor m (fun i => f i.succ)
    | .factor d h => ret (.factor d h)
    | .row x => ret (.row x)

theorem scan_value {N : ℕ} {A : Type} (m : ℕ) (ref : Fin m→Reader (Outcome N A))
    (f : Fin m→Input (Outcome N A)) (same : ∀i,(ref i).read=f i) :
    (scan m ref).read=scanCursor m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [scan,scanCursor,read_bind,same]
    apply congrArg (thenRead (f 0))
    funext out
    cases out with
    | failed => exact ih (fun i=>ref i.succ) (fun i=>f i.succ) (fun i=>same i.succ)
    | factor d h => rfl
    | row a => rfl

def attempt (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (schedule : Schedule) (xs : List Draw) {n : ℕ}
    (setup : Fin xs.length→Outcome N (FieldIncidences.Form (n+2)))
    (bad : Fin xs.length→ℤ) (p : ℕ) (i : Fin xs.length) : Input (Outcome N Word) :=
  let z := xs.get i
  match setup i with
  | .failed => ret .failed
  | .factor d h => ret (.factor d h)
  | .row F => BitAuxiliaryMountedSource.sourceWith rh grh N schedule z.1 z.2.1 p F (bad i)

theorem attempt_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ)
    (p : ℕ) (i : Fin xs.length)
    (support : (xs.get i).1∈fieldPrimes (fieldHeight j N) ∧ (xs.get i).2.1∈offsets (fieldHeight j N)) :
    (ReachedAuxiliaryPivot.trial rh grh j N xs f bad p i).read =
      attempt rh grh N (mount j N) xs (fun j=>physical (N:=N) f (xs.get j)) bad p i := by
  unfold ReachedAuxiliaryPivot.trial attempt
  change (match physical (N:=N) f (xs.get i) with
    | .failed => Reader.done (.failed : Outcome N Word)
    | .factor d h => Reader.done (.factor d h : Outcome N Word)
    | .row F => ReachedAuxiliarySource.source rh grh j N (xs.get i).1 (xs.get i).2.1 p F (bad i)).read = _
  cases e : physical (N:=N) f (xs.get i) with
  | failed => simp only [e,Reader.read,ret]; rfl
  | factor d h => simp only [e,Reader.read,ret]; rfl
  | row F =>
    have pos : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
    have same := BitAuxiliaryMountedSource.mounted_value rh grh j N (xs.get i).1 (xs.get i).2.1 p F (bad i) pos
    simpa only [e,same] using
      (BitAuxiliarySourceCursor.source_value rh grh j N (xs.get i).1 (xs.get i).2.1
        p F (bad i) support.1 support.2)

def fields (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (schedule : Schedule) (xs : List Draw) {n : ℕ}
    (setup : Fin xs.length→Outcome N (FieldIncidences.Form (n+2)))
    (bad : Fin xs.length→ℤ) (p : ℕ) : Input (Outcome N (Fin xs.length×Word)) :=
  scanCursor xs.length (fun i=>transform (attempt rh grh N schedule xs setup bad p i) (tag i))

theorem fields_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ) (p : ℕ)
    (support : ∀i : Fin xs.length, (xs.get i).1∈fieldPrimes (fieldHeight j N) ∧
      (xs.get i).2.1∈offsets (fieldHeight j N)) :
    (ReachedAuxiliaryPivot.field rh grh j N xs f bad p).read =
      fields rh grh N (mount j N) xs (fun i=>physical (N:=N) f (xs.get i)) bad p := by
  unfold ReachedAuxiliaryPivot.field fields
  apply scan_value
  intro i
  rw [read_bind,attempt_value rh grh j N xs f bad p i (support i)]
  rfl

def queue (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (schedule : Schedule) (xs : List Draw) {n : ℕ}
    (setup : Fin xs.length→Outcome N (FieldIncidences.Form (n+2))) (bad : Fin xs.length→ℤ) :
    List ℕ→Input (Returned N xs.length)
  | [] => ret (.row [])
  | p::ps => thenRead (fields rh grh N schedule xs setup bad p) fun out =>
    match out with
    | .failed => ret .failed
    | .factor d h => ret (.factor d h)
    | .row w => transform (queue rh grh N schedule xs setup bad ps) (consReturned (p,1) w)

theorem queue_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ)
    (support : ∀i : Fin xs.length, (xs.get i).1∈fieldPrimes (fieldHeight j N) ∧
      (xs.get i).2.1∈offsets (fieldHeight j N)) (needed : List ℕ) :
    (ReachedAuxiliaryPivot.queue rh grh j N xs f bad needed).read =
      queue rh grh N (mount j N) xs (fun i=>physical (N:=N) f (xs.get i)) bad needed := by
  induction needed with
  | nil => rfl
  | cons p ps ih =>
    simp only [ReachedAuxiliaryPivot.queue,queue,read_bind,fields_value rh grh j N xs f bad p support]
    apply congrArg (thenRead (fields rh grh N (mount j N) xs
      (fun i=>physical (N:=N) f (xs.get i)) bad p))
    funext out
    cases out with
    | failed => rfl
    | factor d h => rfl
    | row w =>
      rw [read_bind,ih]
      rfl

def demands {Obs Res : Type*} {l : ℕ} (base : ℕ) (L : Log Obs Records Res l) : List ℕ :=
  ((RetainedPivotQueue.occurrences L).filter (fun p=>decide (base<p)) |>.mergeSort (·≤·)).destutter (·<·)

theorem demands_value {Obs Res : Type*} {l j N : ℕ} (pos : 0<N) (L : Log Obs Records Res l) :
    demands (mount j N).base L=LateAuxiliaryPivotQueue.demanded j N L := by
  change demands (BitAuxiliaryNumberSchedule.baseCut j N) L=_
  exact congrArg (fun b=>demands b L) (BitAuxiliaryNumberSchedule.baseCut_value pos)

def execute (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ) {Obs Res : Type*} {l : ℕ}
    (L : Log Obs Records Res l) : Input (Returned N xs.length) :=
  match auxRun (physical (N:=N) f) xs with
  | .failed => ret .failed
  | .factor d h => ret (.factor d h)
  | .row _ =>
    let schedule := mount j N
    queue rh grh N schedule xs (memo (fun i=>physical (N:=N) f (xs.get i))) bad
      (demands schedule.base L)

theorem execute_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ) {Obs Res : Type*} {l : ℕ}
    (L : Log Obs Records Res l)
    (support : ∀i : Fin xs.length, (xs.get i).1∈fieldPrimes (fieldHeight j N) ∧
      (xs.get i).2.1∈offsets (fieldHeight j N)) :
    (ReachedAuxiliaryPivot.execute rh grh j N xs f bad L).read=execute rh grh j N xs f bad L := by
  unfold ReachedAuxiliaryPivot.execute execute
  cases auxRun (physical (N:=N) f) xs with
  | failed => rfl
  | factor d h => rfl
  | row Fs =>
    rw [memo_value]
    change (ReachedAuxiliaryPivot.queue rh grh j N xs f bad (LateAuxiliaryPivotQueue.demanded j N L)).read=
      queue rh grh N (mount j N) xs (fun i=>physical (N:=N) f (xs.get i)) bad (demands (mount j N).base L)
    rw [demands_value (Nat.pos_of_ne_zero (NeZero.ne N))]
    exact queue_value rh grh j N xs f bad support _

open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers_exact)
open LiteralPublicFactorJoin (Factor)

section Actual
variable {k N n m : ℕ} [NeZero N] (D : Data k N n m)

def cache : FieldSlot N.size→ProbeNumbers :=
  let main := BitIntegerProbeCursor.numbers N n (D.P none).form (LateUniformProbeFamily.width N)
  let tail := memo (fun i : Fin N.size =>
    BitIntegerProbeCursor.numbers N m (D.P (some i)).form (LateUniformProbeFamily.width N))
  fun i => match i with
    | none => main
    | some j => tail j

private theorem cache_value (i : FieldSlot N.size) :
    cache D i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N) := by
  cases i with
  | none => exact BitIntegerProbeCursor.numbers_value (D.P none) _
  | some i =>
    simp only [cache,memo_value]
    exact BitIntegerProbeCursor.numbers_value (D.P (some i)) _

private theorem cache_bad (i : FieldSlot N.size) :
    (cache D i).bad=NativeProbeParameters.bad (D.P i) := by
  rw [cache_value]
  exact (numbers_exact (D.P i) _).1

theorem cache_count (i : FieldSlot N.size) :
    (cache D i).count=NativeProbeIdealField.count (D.P i) := by
  rw [cache_value]
  exact (numbers_exact (D.P i) _).2.2.2.2.1

def withMetadata {s : ℕ} (F : Family N s) (bad : FieldSlot s→ℤ)
    (count : FieldSlot s→ℕ) (same : count=F.probeCount) : Family N s :=
  { level := F.level
    proposal := F.proposal
    bad := bad
    probeCount := count
    probes := fun i j=>F.probes i (Fin.cast (congrFun same i) j) }

private theorem withMetadata_value {s : ℕ} (F : Family N s) (bad : FieldSlot s→ℤ)
    (count : FieldSlot s→ℕ) (same : count=F.probeCount) (eq : bad=F.bad) :
    withMetadata F bad count same=F := by
  subst bad
  subst count
  cases F
  rfl

abbrev draws := LateUniformOpenedProbes.auxiliaryDraws D.aux
abbrev auxSlot (i : Fin (draws D).length) : FieldSlot N.size :=
  some (LateOpenedAuxiliaryRows.index D.aux i)

private theorem actualSupport (i : Fin (draws D).length) :
    ((draws D).get i).1∈fieldPrimes (fieldHeight k N) ∧
      ((draws D).get i).2.1∈offsets (fieldHeight k N) := by
  rw [LateOpenedAuxiliaryRows.draw_at]
  exact Finset.mem_product.mp (Finset.mem_sigma.mp (D.aux (LateOpenedAuxiliaryRows.index D.aux i)).property).1

def readPublic (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    Input (ReachedPublicCursor.Public N N.size) :=
  let a := cache D
  let F := withMetadata (ReachedEveryProbeTable.family D out) (fun i=>(a i).bad) (fun i=>(a i).count)
    (funext (cache_count D))
  thenRead (execute rh grh k N (draws D) D.auxSeed.base.form (fun i=>(a (auxSlot D i)).bad)
    (LiteralLatePivotPhase.snapshot rows))
    (fun pivot => BitSparseDirectCursor.solve F (fun ws=>ws.map (LateOpenedAuxiliaryRows.liftRow D.aux))
      rows (Nat.clog 2 (8*LatePrivateColumnBudget.pages F k)) pivot)

theorem readPublic_value (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    (ReachedEveryProbeTable.publicReader D out rh grh rows).read = readPublic D out rh grh rows := by
  have bad : (fun i : Fin (draws D).length => (cache D (auxSlot D i)).bad) =
      LateOpenedAuxiliaryRows.bad D.aux D.auxSeed := funext (fun i=>cache_bad D (auxSlot D i))
  have family := withMetadata_value (ReachedEveryProbeTable.family D out)
    (fun i=>(cache D i).bad) (fun i=>(cache D i).count) (funext (cache_count D))
    (funext (cache_bad D))
  simp only [ReachedEveryProbeTable.publicReader,readPublic, family, bad, read_bind,
    execute_value rh grh k N (draws D) D.auxSeed.base.form
      (LateOpenedAuxiliaryRows.bad D.aux D.auxSeed) _ (actualSupport D)]
  apply congrArg (thenRead _)
  funext pivot input
  exact (BitSparseDirectCursor.solve_value _ _ rows _ pivot input).symm

def finish (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (shared : ℕ) (captured : ReachedPublicCursor.Private N) : Input (Option (Factor N)) :=
  match captured with
  | .factor d _ => ret (LiteralChronologicalBackend.verify (N:=N) d)
  | .exhausted _ => ret none
  | .returned _ kept result scalars =>
    match result with
    | .factor d => ret (some d)
    | .exhaustion _ | .invalidNorm => ret none
    | .rows =>
      match LiteralReachedArchive.readSlots (raw:=LatePrivateCutoffs.raw k N) kept with
      | none => ret none
      | some rows => transform (readPublic D out rh grh rows) fun publicResult =>
        match publicResult with
        | .factor d proof => some ⟨d,proof⟩
        | .failed => none
        | .row (F,pivots,bits) => LiteralCompletedBackend.continuePayload ⟨rows,pivots⟩ F shared scalars bits

theorem finish_value (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (shared : ℕ) (captured : ReachedPublicCursor.Private N) :
    (ReachedVerifiedFactorOutput.finish (ReachedEveryProbeTable.publicReader D out rh grh) shared captured).read =
      finish D out rh grh shared captured := by
  cases captured with
  | factor | exhausted => rfl
  | returned _ kept result scalars =>
    cases result with
    | factor | exhaustion | invalidNorm => rfl
    | rows =>
      cases h : LiteralReachedArchive.readSlots (raw:=LatePrivateCutoffs.raw k N) kept with
      | none => simp only [ReachedVerifiedFactorOutput.finish,finish,h] ; rfl
      | some rows =>
        simp only [ReachedVerifiedFactorOutput.finish,finish,h,read_bind,readPublic_value,transform,
          Reader.read,ret]
        apply congrArg (thenRead (readPublic D out rh grh rows))
        funext reply rest
        cases reply with
        | failed => rfl
        | factor d h => rfl
        | row found => obtain ⟨F,pivots,bits⟩ := found; rfl

end Actual
end BitPublicPivotCursor

set_option linter.hashCommand false in
#print axioms BitPublicPivotCursor.finish_value
