module

public import Batteries.Tactic.OpenPrivate
public import BitPublicPaidPivot
public import BitAuxiliaryQuotation
public import BitPublicSparseReserve
public import BitPublicDemandClock
import all BitPublicPivotCursor

@[expose] public section

/-! Astra 6.2. Charge the demand scan before entering the same-suffix
auxiliary reader. The field forms are the initialized resident coefficients. -/
namespace BitPublicPivotDebit

open BitAuxiliaryPaidDrive (Pay cursor)
open BitAuxiliaryNumberSchedule (Schedule mount)
open BitAuxiliaryPaidMounted (sourceAllowance)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open ReachedAuxiliaryPivot (Returned)
open NativeMixedLedger
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers)
open BitPublicPivotCursor (draws auxSlot memo demands)
open OriginalPhysicalSetupPool (physical auxRun)
open private actualSupport from BitPublicPivotCursor

set_option maxHeartbeats 9000000
set_option maxRecDepth 24500

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m)

abbrev SourceForm := Fin (draws D).length→FieldIncidences.Form (m+2)

/-- The numerical word representation can be passed directly from capture. -/
noncomputable def auxForm : SourceForm D := fun i=>(LateOpenedFamilyBudget.fromAux D.auxSeed D.positiveBits D.auxEnv
  (D.aux (LateOpenedAuxiliaryRows.index D.aux i))).form

theorem formed (ok : ∃Fs,D.auxResult=.row Fs) (i : Fin (draws D).length) :
    physical (N:=N) D.auxSeed.base.form ((draws D).get i)=.row (auxForm D i) := by
  obtain ⟨Fs,ready⟩ := ok
  let idx := LateOpenedAuxiliaryRows.index D.aux i
  let P := LateOpenedFamilyBudget.fromAux D.auxSeed D.positiveBits D.auxEnv (D.aux idx)
  obtain ⟨F,h⟩ := LateUniformOpenedProbes.auxAccepted D.auxSeed D.positiveBits D.auxEnv D.aux Fs ready idx
  change PhysicalFieldSetup.run (N:=N) P.Q P.r P.base P.tape=.row F at h
  have field := (PhysicalFieldSetup.returned P.Q P.r P.base P.tape F h).coefficients
  change F=P.form at field
  rw [LateOpenedAuxiliaryRows.draw_at]
  change PhysicalFieldSetup.run (N:=N) P.Q P.r P.base P.tape=.row P.form
  exact h.trans (congrArg Outcome.row field)

def localWidth (a : FieldSlot N.size→ProbeNumbers) (S : Schedule)
    (forms : SourceForm D) : ℕ :=
  let formsWidth := ((List.finRange (draws D).length).flatMap fun i =>
    ((List.ofFn fun j=>((forms i) j).natAbs.size) : List ℕ)++[(a (auxSlot D i)).bad.natAbs.size]).foldl max 1
  let width := ((S.first::S.tail).map fun R=>max R.width.size (max R.parent.size R.child.size)).foldl max 1
  N.size+(m+3)+formsWidth+width+S.height.size+S.base.size+S.inverse.size+S.tail.length+1

def unitFee (a : FieldSlot N.size→ProbeNumbers) (S : Schedule) (forms : SourceForm D) : ℕ :=
  1048576*(NativeLiteralPrimeTest.constant+1)*(8+NativeLiteralPrimeTest.constant.size)^2*
    (localWidth D a S forms+1)^16*(N.size+2)^(S.tail.length+3)

def needed (S : Schedule) (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) : List ℕ :=
  let labels := rows.flatMap (fun kr=>kr.2.flatMap (fun w=>w.2.flatMap (fun a=>a.rational.map Prod.fst)))
  (BitPublicDemandClock.order N.size S.base labels).value

theorem needed_value (S : Schedule) (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    needed (k:=k) (N:=N) S rows=demands S.base (LiteralLatePivotPhase.snapshot rows) :=
  (BitPublicDemandClock.order _ _ _).agrees

def pivotCost (fee : ℕ) (S : Schedule) (size : ℕ) : ℕ :=
  size*(fee+(draws D).length*(fee+sourceAllowance fee N S (BitAuxiliaryQuotation.quote fee N S)))

def pivot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee : ℕ) (S : Schedule)
    (a : FieldSlot N.size→ProbeNumbers) (form : SourceForm D) (ps : List ℕ) : Pay (Returned N (draws D).length) :=
  BitPublicPaidPivot.queue fee (BitPublicPaidPivot.fields rh grh fee fee N S (draws D) (memo form)
    (fun i=>(a (auxSlot D i)).bad)) ps

theorem pivot_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee : ℕ)
    (a : FieldSlot N.size→ProbeNumbers) (form : SourceForm D) (ps : List ℕ) (bits : List Bool) :
    (pivot D rh grh fee (mount k N) a form ps bits).1≤pivotCost D fee (mount k N) ps.length := by
  let S := mount k N
  have same : S.height=LateAuxiliarySchedule.fieldHeight k N := by
    rw [show S=BitAuxiliaryNumberSchedule.reference k N from
      BitAuxiliaryNumberSchedule.mount_value (Nat.pos_of_ne_zero (NeZero.ne N))]
    rfl
  have support (i : Fin (draws D).length) : ((draws D).get i).1∈FifthIncoming.fieldPrimes S.height ∧
      ((draws D).get i).2.1∈FifthIncoming.offsets S.height := by
    rw [same]
    exact actualSupport D i
  apply BitPublicPaidPivot.queue_bound
  intro p w
  exact BitPublicPaidPivot.fields_bound rh grh fee fee N S (draws D) (memo form) _ _ p support
    (fun i=>BitAuxiliaryQuotation.cover fee N S _ _ (support i).1 (support i).2 (S.first::S.tail)) w

theorem pivot_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee : ℕ)
    (a : FieldSlot N.size→ProbeNumbers) (form : SourceForm D) (sameForm : ∀i,form i=auxForm D i)
    (ok : ∃Fs,D.auxResult=.row Fs) (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    cursor (pivot D rh grh fee (mount k N) a form (needed (k:=k) (N:=N) (mount k N) rows)) =
      BitPublicPivotCursor.execute rh grh k N (draws D) D.auxSeed.base.form
        (fun i=>(a (auxSlot D i)).bad) (LiteralLatePivotPhase.snapshot rows) := by
  rw [needed_value]
  exact BitPublicPaidPivot.execute_value rh grh fee fee k N (draws D) D.auxSeed.base.form form _ _ ok
    (fun i=>(formed D ok i).trans (congrArg Outcome.row (sameForm i).symm))

/-- The deterministic preparation budget is supplied by the retained-log
caller. This debit covers the actual auxiliary cursor. -/
def reserve (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : FieldSlot N.size→ProbeNumbers) (form : SourceForm D)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) (left : ℕ) (bits : List Bool) :
    Option ((Returned N (draws D).length×List Bool)×ℕ) :=
  let S := mount k N
  let memoForm := memo form
  let fee := unitFee D a S memoForm
  let ps := needed (k:=k) (N:=N) S rows
  let pay := pivotCost D fee S ps.length
  if pay≤left then
    (pivot D rh grh fee S a memoForm ps bits).2.map fun hit=>(hit,left-pay)
  else none

def reserveQuote (a : FieldSlot N.size→ProbeNumbers) (form : SourceForm D)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) : ℕ :=
  let S := mount k N
  pivotCost D (unitFee D a S (memo form)) S (needed (k:=k) (N:=N) S rows).length

theorem reserve_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : FieldSlot N.size→ProbeNumbers) (form : SourceForm D) (sameForm : ∀i,form i=auxForm D i)
    (ok : ∃Fs,D.auxResult=.row Fs) (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N))
    (left : ℕ) (bits : List Bool) (fit : reserveQuote D a form rows≤left) :
    reserve D rh grh a form rows left bits =
      (BitPublicPivotCursor.execute rh grh k N (draws D) D.auxSeed.base.form
        (fun i=>(a (auxSlot D i)).bad) (LiteralLatePivotPhase.snapshot rows) bits).map
          (fun hit=>(hit,left-reserveQuote D a form rows)) := by
  unfold reserve
  change (if reserveQuote D a form rows≤left then
    (cursor (pivot D rh grh (unitFee D a (mount k N) (memo form)) (mount k N) a
      (memo form) (needed (k:=k) (N:=N) (mount k N) rows)) bits).map (fun hit=>(hit,left-reserveQuote D a form rows))
    else none)=_
  rw [if_pos fit,pivot_value D rh grh _ a _ (fun i=>by rw [BitPublicPivotCursor.memo_value,sameForm]) ok rows]

theorem reserve_remaining (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : FieldSlot N.size→ProbeNumbers) (form : SourceForm D)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N))
    (left : ℕ) (bits : List Bool) (hit : Returned N (draws D).length×List Bool) (rem : ℕ)
    (ran : reserve D rh grh a form rows left bits=some (hit,rem)) :
    rem=left-reserveQuote D a form rows := by
  unfold reserve at ran
  by_cases fit : reserveQuote D a form rows≤left
  · change (if reserveQuote D a form rows≤left then _ else none)=some (hit,rem) at ran
    rw [if_pos fit] at ran
    have drop (p : Option (Returned N (draws D).length×List Bool))
        (got : p.map (fun z=>(z,left-reserveQuote D a form rows))=some (hit,rem)) :
        rem=left-reserveQuote D a form rows := by
      cases p with
      | none => cases got
      | some z =>
        exact (congrArg Prod.snd (Option.some.inj got)).symm
    exact drop _ ran
  · change (if reserveQuote D a form rows≤left then _ else none)=some (hit,rem) at ran
    rw [if_neg fit] at ran
    cases ran

end BitPublicPivotDebit

set_option linter.hashCommand false in
#print axioms BitPublicPivotDebit.reserve_value
set_option linter.hashCommand false in
#print axioms BitPublicPivotDebit.pivot_bound
