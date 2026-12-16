module

public import ReachedAuxiliarySource
public import LiteralLateFirstReturn
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! The actual retained queue opens the next field and prime only on reach. -/
noncomputable section
namespace ReachedAuxiliaryPivot

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open KalaiAdaptiveTranscript (Log)
open LateAuxiliaryOrderedPivot (Draw LocalTape supported)
open LateAuxiliaryRoutedPivot (Book)
open PrivateFactorSearchLoop (consReturned)
open scoped Classical
set_option maxHeartbeats 6200000
set_option maxRecDepth 27000
set_option synthInstance.maxHeartbeats 500000

private def splitFin {m : ℕ} (T : Fin (m+1) → Type) :
    (∀ i,T i) ≃ T 0 × (∀ i : Fin m,T i.succ) where
  toFun v := (v 0,fun i => v i.succ)
  invFun v := Fin.cases v.1 v.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun p => ?_) i <;> simp
  right_inv v := by
    apply Prod.ext
    · simp
    · funext i
      simp

def chooseFirst {N : ℕ} {A : Type} (onFail : Reader (Outcome N A)) :
    Outcome N A → Reader (Outcome N A)
  | .failed => onFail
  | o => .done o

private def selectFirst {N : ℕ} {A : Type} (onFail : Outcome N A) : Outcome N A → Outcome N A
  | .failed => onFail
  | o => o

def scan {N : ℕ} {A : Type} : (m : ℕ) → (Fin m → Reader (Outcome N A)) → Reader (Outcome N A)
  | 0,_ => .done .failed
  | m+1,f => (f 0).bind (fun o => chooseFirst (scan m (fun i => f i.succ)) o)

private def scanBook {N : ℕ} {A : Type} : (m : ℕ) → (Fin m → Outcome N A) → Outcome N A
  | 0,_ => .failed
  | m+1,f => selectFirst (scanBook m (fun i => f i.succ)) (f 0)

private theorem scan_mean {N : ℕ} {A : Type} (m : ℕ) (T : Fin m → Type)
    [∀ i,Fintype (T i)] [∀ i,Nonempty (T i)]
    (read : Fin m → Reader (Outcome N A)) (book : ∀ i,T i → Outcome N A)
    (law : ∀ i, ∀ g : Outcome N A → ℝ, (read i).mean g = avg (fun t => g (book i t)))
    (pay : Outcome N A → ℝ) :
    (scan m read).mean pay = avg (fun t : ∀ i,T i => pay (scanBook m (fun i => book i (t i)))) := by
  induction m generalizing pay with
  | zero => simp only [scan,scanBook,mean,avg_const]
  | succ m ih =>
    let prev (i : Fin m) := read i.succ
    let rest (t : ∀ i : Fin m,T i.succ) := scanBook m (fun i => book i.succ (t i))
    have h (o : Outcome N A) : (chooseFirst (scan m prev) o).mean pay =
        avg (fun t : ∀ i : Fin m,T i.succ => pay (selectFirst (rest t) o)) := by
      cases o with
      | failed => exact ih (fun i => T i.succ) prev (fun i => book i.succ) (fun i => law i.succ) pay
      | factor u ok => simp only [chooseFirst,selectFirst,mean,avg_const]
      | row a => simp only [chooseFirst,selectFirst,mean,avg_const]
    rw [scan,mean_bind,law 0]
    change avg (fun t : T 0 => (chooseFirst (scan m prev) (book 0 t)).mean pay) = _
    simp_rw [h]
    let g (p : T 0 × (∀ i : Fin m,T i.succ)) := pay (selectFirst (rest p.2) (book 0 p.1))
    calc
      _ = avg g := (avg_prod (fun t u => g (t,u))).symm
      _ = _ := (avg_equiv (splitFin T) g).symm

private def scanList {N : ℕ} {A I : Type} (step : I → Outcome N A) : List I → Outcome N A
  | [] => .failed
  | i::is => selectFirst (scanList step is) (step i)

private theorem scanList_map {N : ℕ} {A I J : Type} (step : J → Outcome N A)
    (f : I → J) (xs : List I) : scanList step (xs.map f) = scanList (fun i => step (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,scanList,ih]

private theorem scanBook_list {N : ℕ} {A : Type} (m : ℕ) (step : Fin m → Outcome N A) :
    scanBook m step = scanList step (List.finRange m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [scanBook,List.finRange_succ,scanList,scanList_map,ih]

def tag {N : ℕ} {I : Type} (i : I) : Outcome N Word → Outcome N (I×Word)
  | .failed => .failed
  | .factor d h => .factor d h
  | .row w => .row (i,w)

local instance localFinite (j N : ℕ) (xs : List Draw) (p : ℕ) (i : Fin xs.length) :
    Fintype (LocalTape j N xs.get p i) :=
  let z := xs.get i
  letI := LateAuxiliaryExecutedTree.familyFinite j N z.1 z.2.1 (LateAuxiliaryExecutedSchedule.rest j)
  inferInstanceAs (Fintype (LateAuxiliaryExecutedTree.SourceTape j N z.1 z.2.1 p))

abbrev Cell (j N : ℕ) (xs : List Draw) (p : ℕ) :=
  (i : Fin xs.length) → LocalTape j N xs.get p i

local instance bookFinite (j N : ℕ) (xs : List Draw) (ps : List ℕ) :
    Fintype (RetainedPivotTasks.Tape (LocalTape j N xs.get) ps) :=
  PrivateFactorSearchLoop.finiteCoins (Cell j N xs) (RetainedPivotTasks.tasks ps)

def trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (p : ℕ) (i : Fin xs.length) : Reader (Outcome N Word) :=
  let z := xs.get i
  match PhysicalFieldSetup.run (N:=N) z.1 z.2.1 (f z.1 z.2.1) z.2.2 with
  | .failed => .done .failed
  | .factor d h => .done (.factor d h)
  | .row F => ReachedAuxiliarySource.source rh grh j N z.1 z.2.1 p F (bad i)

theorem trial_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (p : ℕ) (i : Fin xs.length) (pay : Outcome N Word → ℝ) :
    (trial rh grh j N xs f bad p i).mean pay = avg (fun t : LocalTape j N xs.get p i =>
      pay (LateAuxiliaryFloorPool.trial (j:=j) (N:=N) xs.get f bad p i t)) := by
  let z := xs.get i
  cases h : PhysicalFieldSetup.run (N:=N) z.1 z.2.1 (f z.1 z.2.1) z.2.2 with
  | failed => simp only [trial,LateAuxiliaryFloorPool.trial,←show z=xs.get i from rfl,h,mean,avg_const]
  | factor d proper => simp only [trial,LateAuxiliaryFloorPool.trial,←show z=xs.get i from rfl,h,mean,avg_const]
  | row F =>
    simpa only [trial,LateAuxiliaryFloorPool.trial,←show z=xs.get i from rfl,h] using!
      ReachedAuxiliarySource.source_mean rh grh j N z.1 z.2.1 p F (bad i) pay

def field (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (p : ℕ) : Reader (Outcome N (Fin xs.length×Word)) :=
  scan xs.length (fun i => (trial rh grh j N xs f bad p i).bind (fun o => .done (tag i o)))

theorem field_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (p : ℕ) (pay : Outcome N (Fin xs.length×Word) → ℝ) :
    (field rh grh j N xs f bad p).mean pay = avg (fun t : Cell j N xs p =>
      pay (RetainedPivotExecution.firstWord (LocalTape j N xs.get)
        (LateAuxiliaryFloorPool.trial (j:=j) (N:=N) xs.get f bad) p t (List.finRange xs.length))) := by
  let read := fun i => (trial rh grh j N xs f bad p i).bind (fun o => .done (tag i o))
  let aux := LateAuxiliaryFloorPool.trial (j:=j) (N:=N) xs.get f bad
  have law (i : Fin xs.length) (g : Outcome N (Fin xs.length×Word) → ℝ) :
      (read i).mean g = avg (fun t : LocalTape j N xs.get p i => g (tag i (aux p i t))) := by
    simp only [read,mean_bind,mean]
    exact trial_mean rh grh j N xs f bad p i (fun o => g (tag i o))
  change (scan xs.length read).mean pay = _
  rw [scan_mean xs.length (LocalTape j N xs.get p) read (fun i t => tag i (aux p i t)) law]
  simp_rw [scanBook_list]
  apply congrArg avg
  funext t
  generalize (List.finRange xs.length) = indices
  have eq : scanList (fun i => tag i (aux p i (t i))) indices =
      RetainedPivotExecution.firstWord (LocalTape j N xs.get) aux p t indices := by
    induction indices with
    | nil => rfl
    | cons i is ih =>
      cases v : aux p i (t i) <;>
        simp only [scanList,RetainedPivotExecution.firstWord,v]
      all_goals first | exact ih | rfl
  exact congrArg pay eq

abbrev Returned (N m : ℕ) := Outcome N (List ((ℕ×ℕ)×(Fin m×Word)))

def queue (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) : List ℕ → Reader (Returned N xs.length)
  | [] => .done (.row [])
  | p::ps => (field rh grh j N xs f bad p).bind fun v => match v with
    | .failed => .done .failed
    | .factor d h => .done (.factor d h)
    | .row w => (queue rh grh j N xs f bad ps).bind (fun u => .done (consReturned (p,1) w u))

theorem queue_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) (demand : List ℕ) (pay : Returned N xs.length → ℝ) :
    (queue rh grh j N xs f bad demand).mean pay =
      avg (fun t : RetainedPivotTasks.Tape (LocalTape j N xs.get) demand =>
        pay (RetainedPivotTasks.run (LocalTape j N xs.get)
          (LateAuxiliaryFloorPool.trial (j:=j) (N:=N) xs.get f bad) (List.finRange xs.length) demand t)) := by
  let run := RetainedPivotTasks.run (LocalTape j N xs.get)
    (LateAuxiliaryFloorPool.trial (j:=j) (N:=N) xs.get f bad) (List.finRange xs.length)
  induction demand generalizing pay with
  | nil =>
    exact (avg_const (RetainedPivotTasks.Tape (LocalTape j N xs.get) []) (pay (.row []))).symm
  | cons p ps ih =>
    let C := RetainedPivotTasks.Tape (LocalTape j N xs.get) ps
    letI : Nonempty C := PrivateFactorSearchLoop.liveCoins _ _
    let head (t : Cell j N xs p) := RetainedPivotExecution.firstWord (LocalTape j N xs.get)
      (LateAuxiliaryFloorPool.trial (j:=j) (N:=N) xs.get f bad) p t (List.finRange xs.length)
    let tail := run ps
    let branch (o : Outcome N (Fin xs.length×Word)) : Reader (Returned N xs.length) := match o with
      | .failed => .done .failed
      | .factor d h => .done (.factor d h)
      | .row w => (queue rh grh j N xs f bad ps).bind fun v => .done (consReturned (p,1) w v)
    let onBook (o : Outcome N (Fin xs.length×Word)) (t : C) : Returned N xs.length := match o with
      | .failed => .failed
      | .factor d h => .factor d h
      | .row w => consReturned (p,1) w (tail t)
    have next (o : Outcome N (Fin xs.length×Word)) : (branch o).mean pay =
        avg (fun t : C => pay (onBook o t)) := by
      cases o with
      | failed => simp only [branch,onBook,mean,avg_const]
      | factor d h => simp only [branch,onBook,mean,avg_const]
      | row w =>
        simp only [branch,onBook,mean_bind,mean]
        exact ih (fun t => pay (consReturned (p,1) w t))
    rw [queue,mean_bind,field_mean]
    change avg (fun t : Cell j N xs p => (branch (head t)).mean pay) = _
    simp_rw [next]
    calc
      _ = avg (fun t : Cell j N xs p × C => pay (onBook (head t.1) t.2)) :=
        (avg_prod (fun t u => pay (onBook (head t) u))).symm
      _ = _ := by
        apply congrArg avg
        funext t
        rcases t with ⟨u,v⟩
        let search := fun (q : ℕ) (x : Cell j N xs q) =>
          RetainedPivotExecution.firstWord (LocalTape j N xs.get)
            (LateAuxiliaryFloorPool.trial (j:=j) (N:=N) xs.get f bad) q x (List.finRange xs.length)
        change pay (onBook (search p u) v) =
          pay (PrivateFactorSearchLoop.run (Cell j N xs) search ((p,1)::RetainedPivotTasks.tasks ps) (u,v))
        erw [PrivateFactorSearchLoop.run]
        cases search p u <;> rfl

def execute (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) {Obs Res : Type*} {l : ℕ} (L : Log Obs Records Res l) : Reader (Returned N xs.length) :=
  match OriginalPhysicalSetupPool.auxRun (OriginalPhysicalSetupPool.physical (N:=N) f) xs with
  | .failed => .done .failed
  | .factor d h => .done (.factor d h)
  | .row _ => queue rh grh j N xs f bad (LateAuxiliaryPivotQueue.demanded j N L)

theorem execute_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) {Obs Res : Type*} {l : ℕ} (L : Log Obs Records Res l)
    (pay : Returned N xs.length → ℝ) :
    (execute rh grh j N xs f bad L).mean pay = avg (fun t : Book (j:=j) (N:=N) xs.get L =>
      pay (LateAuxiliaryFloorPool.execute (j:=j) (N:=N) xs f bad L t)) := by
  letI : Nonempty (Book (j:=j) (N:=N) xs.get L) := PrivateFactorSearchLoop.liveCoins _ _
  cases h : OriginalPhysicalSetupPool.auxRun (OriginalPhysicalSetupPool.physical (N:=N) f) xs with
  | failed => simp only [execute,LateAuxiliaryFloorPool.execute,h,mean,avg_const]
  | factor d proper => simp only [execute,LateAuxiliaryFloorPool.execute,h,mean,avg_const]
  | row fs =>
    simp only [execute,LateAuxiliaryFloorPool.execute,LateAuxiliaryFloorPool.run,h]
    exact queue_mean rh grh j N xs f bad (LateAuxiliaryPivotQueue.demanded j N L) pay

theorem routed_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) [NeZero N] (xs : List Draw) {n : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Fin xs.length→ℤ) {Obs Res : Type*} {l : ℕ} (L : Log Obs Records Res l)
    (height : 16≤LateAuxiliarySchedule.fieldHeight j N) (support : ∀x∈xs,supported x j N n)
    (pay : Returned N xs.length → ℝ) :
    (execute rh grh j N xs f bad L).mean pay = avg (fun t : Book (j:=j) (N:=N) xs.get L =>
      pay (LateAuxiliaryRoutedPool.execute (j:=j) (N:=N) f xs bad L t)) := by
  rw [execute_mean]
  obtain ⟨perm,same⟩ := LateAuxiliaryFloorPool.actual (j:=j) (N:=N) xs f bad L height support
  simp_rw [same]
  exact avg_equiv perm (fun t => pay (LateAuxiliaryRoutedPool.execute (j:=j) (N:=N) f xs bad L t))

section Reached

variable {k N n m raw : ℕ} [NeZero N] (A : LateOpenedEpoch.Tuple k N n m)

def atRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned raw) :=
  execute rh grh k N (LateUniformOpenedProbes.auxiliaryDraws A.aux) A.auxSeed.base.form
    (LateOpenedAuxiliaryRows.bad A.aux A.auxSeed) (LiteralLatePivotPhase.snapshot rows)

def afterRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned raw) (bits : List Bool) :=
  ((atRows A rh grh rows).read bits).map fun z =>
    LiteralLateFirstReturn.afterPivot A.F A.pack rows (Nat.clog 2 (8*A.pages)) z.2 z.1

end Reached



end ReachedAuxiliaryPivot

set_option linter.hashCommand false in
#print axioms ReachedAuxiliaryPivot.field_mean
set_option linter.hashCommand false in
#print axioms ReachedAuxiliaryPivot.routed_mean
