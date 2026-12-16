module

public import ReachedAuxiliaryFrame
public import SmallFactorStreamedWalk
public import BitPrivatePointInput

@[expose] public section

/-! Astra 6.2. One reached auxiliary trial and its positional child loop
read only the prefix selected by the actual numerical gates. -/
noncomputable section
namespace BitAuxiliaryTrialCursor

open FairStoppedSuffix FairStoppedSuffix.Reader SmallFactorStreamedTrials
open FifthPrintedGateWiring (Report TreeResult reject)
open FifthRecursiveSourceTransaction (Result)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome ordered)
open scoped Classical

set_option maxHeartbeats 6200000
set_option maxRecDepth 20000

def rational (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N y a : ℕ) : Input Report :=
  if h : 0<a ∧ a≤N^3 then
    transform (SmallFactorStreamedWalk.execute rh grh y N.size (N^3) a h.1)
      (fun t => (⟨some t,none⟩ : TreeResult a).report y)
  else ret ((⟨none,none⟩ : TreeResult a).report y)

theorem rational_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N y a : ℕ) :
    (ReachedFloorTrialDraft.rational rh grh N y a).read=rational rh grh N y a := by
  by_cases h : 0<a ∧ a≤N^3
  · simp only [ReachedFloorTrialDraft.rational,rational,dif_pos h,read_bind,SmallFactorStreamedWalk.agrees]
    rfl
  · simp only [ReachedFloorTrialDraft.rational,rational,dif_neg h,ret]
    rfl

def children {N : ℕ} (child : ℕ→Input (Outcome N Word)) :
    ℕ → List ℕ → Input (Outcome N (List Word))
  | _, [] => ret (.row [])
  | 0, _::_ => ret .failed
  | m+1, q::qs => thenRead (child q) fun out => match out with
    | .failed => ret .failed
    | .factor d h => ret (.factor d h)
    | .row w => transform (children child m qs) (ReachedFloorTrialDraft.prependWord w)

theorem children_value {N : ℕ} (ref : ℕ→Reader (Outcome N Word))
    (child : ℕ→Input (Outcome N Word)) (same : ∀q,(ref q).read=child q) (m : ℕ) (qs : List ℕ) :
    (ReachedFloorTrialDraft.childrenReader ref m qs).read=children child m qs := by
  induction m generalizing qs with
  | zero => cases qs <;> rfl
  | succ m ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      simp only [ReachedFloorTrialDraft.childrenReader,children,read_bind,same]
      apply congrArg (thenRead (child q))
      funext out
      cases out with
      | failed => rfl
      | factor d h => rfl
      | row w =>
        simp only [read_bind,ih,transform]
        rfl

abbrev failed (N : ℕ) : Result N Unit := ⟨reject,(),.failed⟩

def point (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N p y Y a b : ℕ) (v : ℕ×ℕ)
    (kids : Report→Input (Outcome N (List Word))) : Input (Result N Unit) :=
  BitPrivatePointInput.run N p y Y a b v
    (rational rh grh N y a) (rational rh grh N Y b) kids

theorem point_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N p y Y a b : ℕ) (v : ℕ×ℕ)
    (ref : Report→Reader (Outcome N (List Word))) (kids : Report→Input (Outcome N (List Word)))
    (same : ∀r,(ref r).read=kids r) :
    (ReachedFloorTrialDraft.pointReader N p y Y a b v
      (ReachedFloorTrialDraft.rational rh grh N y a) (ReachedFloorTrialDraft.rational rh grh N Y b)
      ref).read=point rh grh N p y Y a b v kids := by
  have eq := BitPrivatePointInput.run_eq rh grh N p y Y a b v
    (ReachedFloorTrialDraft.rational rh grh N y a) (ReachedFloorTrialDraft.rational rh grh N Y b) ref
  simpa only [point,rational_value,same] using eq.symm

open FifthIncoming (fieldPrimes offsets)
open FifthChildRationalPopulation (rawBox)
open LateAuxiliarySchedule (Row baseCut childAt fieldHeight widthAt)
open LateAuxiliaryFloorRank (D residue)
open AuxiliaryExecutedFrame (Mode)

def population (q M V Q r slope : ℕ) : ℕ :=
  if PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V then
    ReachedStripDigit.population q M V Q r slope
  else 0

theorem population_value {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) :
    population q M V Q r s.val=(rawBox q M V Q r s).card := by
  by_cases h : PhysicalStripFibres.low M V≤PhysicalStripFibres.high M V
  · exact (if_pos h).trans (PhysicalStripRank.fullCount s qp hq hr h)
  · have empty : rawBox q M V Q r s=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have b := (Finset.mem_filter.mp hz).2
      dsimp only at b
      unfold PhysicalStripFibres.low PhysicalStripFibres.high at h
      omega
    simp only [population,if_neg h,empty,Finset.card_empty]

def atNumbers (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N M V y Y : ℕ) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (child : ∀q : ℕ,ZMod q → Input (Outcome N Word))
    (rank : ℕ) : Input (Result N Unit) :=
  match PhysicalStripRank.decode m.prime M V Q r (residue Q r m).val rank with
  | none => ret (failed N)
  | some v =>
    let a := AuxiliaryExecutedArguments.rational m.tag Q r v
    let b := AuxiliaryExecutedArguments.algebraic m.parent F v
    point rh grh N m.prime y Y a b v (fun report =>
      children (fun q=>child q (FifthSourceIncidence.pointSlope q v))
        (N.size+1) (ordered y bad report.factors))

abbrev atRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (child : ∀q : ℕ,ZMod q → Input (Outcome N Word)) :=
  atNumbers rh grh N (fieldHeight j N) (widthAt j R N) (baseCut j N) (childAt j R N)
    m Q r F bad child

theorem atRank_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (reference : ∀q : ℕ,ZMod q → Reader (Outcome N Word))
    (child : ∀q : ℕ,ZMod q → Input (Outcome N Word))
    (same : ∀q s,(reference q s).read=child q s) (rank : ReachedAuxiliaryFrame.Rank j N R m Q r) :
    (ReachedAuxiliaryFrame.atRank rh grh j N R m Q r F bad reference rank).read =
      atRank rh grh j N R m Q r F bad child rank.val := by
  unfold ReachedAuxiliaryFrame.atRank atRank atNumbers
  cases hit : PhysicalStripRank.decode m.prime (fieldHeight j N) (widthAt j R N)
      Q r (residue Q r m).val rank.val with
  | none => rfl
  | some v =>
    simp only [hit]
    apply point_value
    intro report
    unfold ReachedAuxiliaryFrame.childRead
    exact children_value _ _ (fun q=>same q _) _ _

def trialNumbers (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N M V y Y : ℕ) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (child : ∀q : ℕ,ZMod q → Input (Outcome N Word)) : Input (Result N Unit) :=
  let s := residue Q r m
  let qty := population m.prime M V Q r s.val
  thenRead (digitInput (qty-1).size)
    (fun rank => atNumbers rh grh N M V y Y m Q r F bad child rank.val)

abbrev trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (child : ∀q : ℕ,ZMod q → Input (Outcome N Word)) :=
  trialNumbers rh grh N (fieldHeight j N) (widthAt j R N) (baseCut j N) (childAt j R N)
    m Q r F bad child

theorem trial_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (reference : ∀q : ℕ,ZMod q → Reader (Outcome N Word))
    (child : ∀q : ℕ,ZMod q → Input (Outcome N Word))
    (same : ∀q s,(reference q s).read=child q s)
    (qp : 0<m.prime) (hq : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N)) :
    (ReachedAuxiliaryFrame.trial rh grh j N R m Q r F bad reference).read =
      trial rh grh j N R m Q r F bad child := by
  have qty : population m.prime (fieldHeight j N) (widthAt j R N) Q r (residue Q r m).val =
      (D j N R m Q r).card :=
    (population_value (residue Q r m) qp hq hr).trans
      (congrArg Finset.card (LateAuxiliaryFloorRank.domain m _ _ Q r).symm)
  erw [ReachedAuxiliaryFrame.trial,read_bind,ReachedStripDigit.exact_read,digit_agrees]
  unfold trial trialNumbers
  dsimp only
  rw [qty]
  apply congrArg (thenRead (digitInput ((D j N R m Q r).card-1).size))
  funext rank
  exact atRank_value rh grh j N R m Q r F bad reference child same rank

end BitAuxiliaryTrialCursor

set_option linter.hashCommand false in
#print axioms BitAuxiliaryTrialCursor.trial_value
