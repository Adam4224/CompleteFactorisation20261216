module

public import LateAuxiliaryFloorTree
public import LateAuxiliaryRoutedPool
public import LatePrivateFloorBasis
import all LatePrivateFloorBasis

@[expose] public section

/-! Astra 6.2. Open each demanded pivot on the actual retained row log
and preserve the complete chronological pool outcome, including every
field index, every prime/exponent pair, and earlier factors. -/
noncomputable section
namespace LateAuxiliaryFloorPool
open Filter Finset FifthIncoming LateAuxiliarySchedule
open LateAuxiliaryOrderedPivot (Draw LocalTape supported)
open LateAuxiliaryRoutedPivot (Book)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open KalaiAdaptiveTranscript
open PrivateWordProduct (Records)
open OriginalPhysicalSetupPool (auxRun physical)
open private listMapped from LatePrivateFloorBasis
open scoped Classical
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 8192

variable {j N n l : ℕ} [NeZero N] {I : Type} [Fintype I] {Obs Res : Type*}
variable (fields : I→Draw) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : I→ℤ)

def trial (p : ℕ) (i : I) (bits : LocalTape j N fields p i) : Outcome N Word :=
  let z:=fields i
  match PhysicalFieldSetup.run (N:=N) z.1 z.2.1 (f z.1 z.2.1) z.2.2 with
  | .failed=>.failed
  | .factor d h=>.factor d h
  | .row F=>LateAuxiliaryFloorTree.source j N z.1 z.2.1 p F (bad i) bits

theorem trialEq (p : ℕ) (i : I) (support : supported (fields i) j N n) (height : 16≤fieldHeight j N) :
    ∃ e : Equiv.Perm (LocalTape j N fields p i),∀b,
      trial fields f bad p i b=LateAuxiliaryOrderedPivot.trial (j:=j) (N:=N) fields f bad p i (e b) := by
  let z:=fields i
  cases run : PhysicalFieldSetup.run (N:=N) z.1 z.2.1 (f z.1 z.2.1) z.2.2 with
  | failed => exact ⟨Equiv.refl _,fun _=>by simp only [trial,LateAuxiliaryOrderedPivot.trial,←show z=fields i from rfl,run]⟩
  | factor d h => exact ⟨Equiv.refl _,fun _=>by simp only [trial,LateAuxiliaryOrderedPivot.trial,←show z=fields i from rfl,run]⟩
  | row F =>
    obtain ⟨e,ok⟩:=LateAuxiliaryFloorTree.sourceLaw F (bad i) support.1 support.2.1 height p
    exact ⟨e,fun b=>by simpa only [trial,LateAuxiliaryOrderedPivot.trial,←show z=fields i from rfl,run] using ok b⟩

def run (indices : List I) (L : Log Obs Records Res l) (bits : Book (j:=j) (N:=N) fields L) :=
  RetainedPivotTasks.run (LocalTape j N fields) (trial (j:=j) (N:=N) fields f bad) indices (LateAuxiliaryPivotQueue.demanded j N L) bits

theorem queue (indices : List I) (L : Log Obs Records Res l) (height : 16≤fieldHeight j N)
    (support : ∀i,supported (fields i) j N n) :
    ∃ e : Equiv.Perm (Book (j:=j) (N:=N) fields L),∀b,run fields f bad indices L b=
      LateAuxiliaryRoutedPivot.run (j:=j) (N:=N) fields f bad indices L (e b) := by
  let T:=LocalTape j N fields
  let A:=trial (j:=j) (N:=N) fields f bad
  let B:=LateAuxiliaryOrderedPivot.trial (j:=j) (N:=N) fields f bad
  choose E same using fun p i=>trialEq fields f bad p i (support i) height
  have allp (p : ℕ) :
      ∃e : Equiv.Perm ((i:I)→T p i),∀x,
        RetainedPivotExecution.firstWord T A p x indices=RetainedPivotExecution.firstWord T B p (e x) indices := by
    refine ⟨Equiv.piCongrRight (E p),fun x=>?_⟩
    induction indices with
    | nil => rfl
    | cons i is ih =>
      have eq : A p i (x i)=B p i ((Equiv.piCongrRight (E p) x) i) := same p i (x i)
      simp only [RetainedPivotExecution.firstWord,eq,ih]
  exact listMapped (fun p=>(i:I)→T p i) (fun p w=>RetainedPivotExecution.firstWord T B p w indices)
    (fun p w=>RetainedPivotExecution.firstWord T A p w indices) _ (fun pe _=>allp pe.1)

def execute (xs : List Draw) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ)
    (L : Log Obs Records Res l) (bits : Book (j:=j) (N:=N) xs.get L) :
    Outcome N (List ((ℕ×ℕ)×(Fin xs.length×Word))) :=
  match auxRun (physical (N:=N) f) xs with
  | .failed=>.failed
  | .factor d h=>.factor d h
  | .row _=>run xs.get f bad (List.finRange xs.length) L bits

theorem actual (xs : List Draw) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Fin xs.length→ℤ)
    (L : Log Obs Records Res l) (height : 16≤fieldHeight j N) (support : ∀x∈xs,supported x j N n) :
    ∃ E : Equiv.Perm (Book (j:=j) (N:=N) xs.get L),∀b,execute xs f bad L b=
      LateAuxiliaryRoutedPool.execute (j:=j) (N:=N) f xs bad L (E b) := by
  obtain ⟨E,eq⟩:=queue xs.get f bad (List.finRange xs.length) L height (fun i=>support _ (List.get_mem xs i))
  refine ⟨E,fun b=>?_⟩
  cases h : auxRun (physical (N:=N) f) xs <;> simp only [execute,LateAuxiliaryRoutedPool.execute,h,eq]

end LateAuxiliaryFloorPool
set_option linter.hashCommand false in
#print axioms LateAuxiliaryFloorPool.actual
