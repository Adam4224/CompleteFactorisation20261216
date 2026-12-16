module

public import Batteries.Tactic.OpenPrivate
public import BitPublicPivotCursor
public import BitSparseResidentLayout
public import BitSparsePaidArchive
public import BitPrivateInitializedSlot
import all BitPublicPivotCursor

@[expose] public section

/-! Astra 6.2. Debit the concrete resident sparse reserve at the single
reached call, preserving the exact public outcome and unread suffix. -/
noncomputable section
namespace BitPublicSparseReserve

open MainInternalChildLoop (Outcome)
open NativeMixedLedger NativeObservedArchive
open SmallFactorStreamedTrials (Input thenRead)
open LateOpenedProbePayoff (Data)
open ReachedAuxiliaryPivot (Returned)
open BitPublicPivotCursor (cache draws auxSlot execute)
open RoughReachedSetupData (ProbeNumbers numbers_exact)
open private withMetadata_value cache_value from BitPublicPivotCursor
open BitPublicPivotCursor (withMetadata cache_count)

set_option maxHeartbeats 6800000
set_option maxRecDepth 23000

def solve {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j left : ℕ) (p : Outcome N W)
    (input : List Bool) : Option ((ReachedPublicCursor.Public N s×List Bool)×ℕ) :=
  match p with
  | .failed => some ((.failed,input),left)
  | .factor d cert => some ((.factor d cert,input),left)
  | .row p => BitSparsePaidArchive.archive F rows (pack p) j left input

def fits {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j left : ℕ) : Outcome N W→Prop
  | .row p => BitSparseResidentLayout.archiveBudget F rows (pack p) j≤left
  | _ => True

theorem solve_value {N raw s : ℕ} {W : Type} (F : Family N s) (pack : W→PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j left : ℕ) (p : Outcome N W)
    (input : List Bool) (h : fits F pack rows j left p) :
    (solve F pack rows j left p input).map Prod.fst=BitSparseDirectCursor.solve F pack rows j p input := by
  cases p with
  | failed => rfl
  | factor d cert => rfl
  | row p =>
    calc
      _ = BitSparseDirectCursor.solve F id rows j (.row (pack p)) input :=
        BitSparsePaidArchive.archive_value F rows (pack p) j left input h
      _ = _ := rfl

section Public
variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
variable (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N))

def preparedWith (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) :
    Family N N.size×Input (Returned N (draws D).length) :=
  let F := withMetadata (ReachedEveryProbeTable.family D out) (fun i=>(a i).bad) (fun i=>(a i).count)
    (funext (fun i => (congrArg ProbeNumbers.count (known i)).trans
      (numbers_exact (D.P i) _).2.2.2.2.1))
  (F,execute rh grh k N (draws D) D.auxSeed.base.form (fun i=>(a (auxSlot D i)).bad)
    (LiteralLatePivotPhase.snapshot rows))

theorem cache_correct (i : FieldSlot N.size) :
    cache D i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N) :=
  cache_value D i

def prepared : Family N N.size×Input (Returned N (draws D).length) :=
  preparedWith D out rh grh rows (cache D) (cache_correct D)

theorem preparedWith_value (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) :
    preparedWith D out rh grh rows a known=prepared D out rh grh rows := by
  have same : a=cache D := funext (fun i=>(known i).trans (cache_value D i).symm)
  subst a
  rfl

abbrev pack (ws : List ((ℕ×ℕ)×(Fin (draws D).length×MainInternalRequestLoop.Word))) : PivotRows N.size :=
  ws.map (LateOpenedAuxiliaryRows.liftRow D.aux)
abbrev markWidth (F : Family N N.size) := Nat.clog 2 (8*LatePrivateColumnBudget.pages F k)

def markWidthWith (k N n m : ℕ) (a : FieldSlot N.size→ProbeNumbers) : ℕ :=
  Nat.clog 2 (8*BitPrivateInitializedSlot.columns k N n m a)

theorem markWidthWith_value (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) :
    markWidthWith k N n m a=markWidth (k:=k) (preparedWith D out rh grh rows a known).1 := by
  have family : (preparedWith D out rh grh rows a known).1=ReachedEveryProbeTable.family D out := by
    have count : (fun i=>(a i).count)=(ReachedEveryProbeTable.family D out).probeCount :=
      funext (fun i=>(congrArg ProbeNumbers.count (known i)).trans (numbers_exact (D.P i) _).2.2.2.2.1)
    have bad : (fun i=>(a i).bad)=(ReachedEveryProbeTable.family D out).bad :=
      funext (fun i=>(congrArg ProbeNumbers.bad (known i)).trans (numbers_exact (D.P i) _).1)
    exact withMetadata_value (ReachedEveryProbeTable.family D out) _ _ count bad
  rw [markWidthWith,BitPrivateInitializedSlot.columns_eq (Nat.pos_of_ne_zero (NeZero.ne N)) D out a known,
    family]

def readCached (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) :
    Input (ReachedPublicCursor.Public N N.size) :=
  let step := preparedWith D out rh grh rows a known
  thenRead step.2 (BitSparseDirectCursor.solve step.1 (pack D) rows (markWidthWith k N n m a))

theorem readCached_value (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N)) :
    readCached D out rh grh rows a known=(ReachedEveryProbeTable.publicReader D out rh grh rows).read := by
  simp only [readCached,markWidthWith_value D out rh grh rows a known,preparedWith_value]
  exact (BitPublicPivotCursor.readPublic_value D out rh grh rows).symm

def reservedWith (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
    (left : ℕ) (input : List Bool) : Option ((ReachedPublicCursor.Public N N.size×List Bool)×ℕ) :=
  let step := preparedWith D out rh grh rows a known
  match step.2 input with
  | none => none
  | some (pivot,tail) => solve step.1 (pack D) rows (markWidthWith k N n m a) left pivot tail

def run (left : ℕ) (input : List Bool) : Option ((ReachedPublicCursor.Public N N.size×List Bool)×ℕ) :=
  let step := prepared D out rh grh rows
  match step.2 input with
  | none => none
  | some (pivot,tail) => solve step.1 (pack D) rows (markWidth (k:=k) step.1) left pivot tail

theorem run_value (left : ℕ) (input : List Bool)
    (h :
      let step := prepared D out rh grh rows
      ∀ pivot tail,step.2 input=some (pivot,tail) →
        fits step.1 (pack D) rows (markWidth (k:=k) step.1) left pivot) :
    (run D out rh grh rows left input).map Prod.fst=BitPublicPivotCursor.readPublic D out rh grh rows input := by
  let step := prepared D out rh grh rows
  change ∀ pivot tail,step.2 input=some (pivot,tail) →
      fits step.1 (pack D) rows (markWidth (k:=k) step.1) left pivot at h
  change ((match step.2 input with
    | none => none
    | some (pivot,tail)=>solve step.1 (pack D) rows (markWidth (k:=k) step.1) left pivot tail).map Prod.fst)=
    thenRead step.2 (BitSparseDirectCursor.solve step.1 (pack D) rows (markWidth (k:=k) step.1)) input
  unfold thenRead
  cases went : step.2 input with
  | none => rfl
  | some result =>
    obtain ⟨pivot,tail⟩ := result
    exact solve_value step.1 (pack D) rows (markWidth (k:=k) step.1) left pivot tail (h pivot tail went)

theorem reservedWith_value (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
    (left : ℕ) (input : List Bool)
    (h :
      let step := preparedWith D out rh grh rows a known
      ∀ pivot tail,step.2 input=some (pivot,tail) →
        fits step.1 (pack D) rows (markWidthWith k N n m a) left pivot) :
    (reservedWith D out rh grh rows a known left input).map Prod.fst=
      (ReachedEveryProbeTable.publicReader D out rh grh rows).read input := by
  simp only [reservedWith,markWidthWith_value D out rh grh rows a known,preparedWith_value] at h ⊢
  rw [BitPublicPivotCursor.readPublic_value]
  exact run_value D out rh grh rows left input h

end Public
end BitPublicSparseReserve

set_option linter.hashCommand false in
#print axioms BitPublicSparseReserve.run_value
set_option linter.hashCommand false in
#print axioms BitPublicSparseReserve.readCached_value
set_option linter.hashCommand false in
#print axioms BitPublicSparseReserve.reservedWith_value
