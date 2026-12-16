module

public import Batteries.Tactic.OpenPrivate
public import BitAuxiliarySourceCursor
public import BitAuxiliaryNumberSchedule

@[expose] public section

/-! Astra 6.2. The auxiliary cursor runs from the mounted integer
schedule rather than evaluating any real-valued selector. -/
noncomputable section
namespace BitAuxiliaryMountedSource

open SmallFactorStreamedTrials (Input ret transform)
open BitAuxiliaryNumberSchedule (Schedule Frame reference referenceFrame)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedCounters (Calls)
open AuxiliaryExecutedFrame (Mode restore)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open LateAuxiliaryExecutedTree (Key pointMode)
open LateAuxiliarySchedule (Row first baseCut parentAt childAt)
open LateAuxiliaryExecutedSchedule (rest)
open FifthIncoming (fieldPrimes offsets)
open ReachedAuxiliarySource (inPrimeInterval)
open ReachedAuxiliarySource (withChild)

set_option maxHeartbeats 5400000
set_option maxRecDepth 21500

def frameNumbers (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (S : Schedule) (R : Frame) (m : Mode) (Q r : ℕ) {n : ℕ}
    (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Input (Outcome N Word)) : Input (Calls×Outcome N Word) :=
  transform (BitAuxiliarySourceCursor.drive
    (BitAuxiliaryTrialCursor.trialNumbers rh grh N S.height R.width S.base R.child m Q r F bad child)
    (rawFromInverse S.inverse N) (algebraicCap N S.inverse) (candidateCap N))
    (fun z=>(z.1,restore m z.2))

theorem frame_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ}
    (F : FieldIncidences.Form n) (bad : ℤ)
    (child : ∀q : ℕ,ZMod q→Input (Outcome N Word)) :
    frameNumbers rh grh N (reference k N) (referenceFrame k N R) m Q r F bad child =
      BitAuxiliarySourceCursor.frame rh grh k N R m Q r F bad child := rfl

def withNumbers {N : ℕ} (S : Schedule) (use : ∀q : ℕ,ZMod q→Input (Outcome N Word))
    (q : ℕ) (s : ZMod q) : Input (Outcome N Word) :=
  if inPrimeInterval S.base S.first.child q=true then use q s else ret .failed

private theorem child_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N q : ℕ) (s : ZMod q)
    (use : ∀q : ℕ,ZMod q→Input (Outcome N Word)) (ref : Key k N→Input (Outcome N Word))
    (same : ∀key,use key.1.val key.2=ref key) :
    withNumbers (reference k N) use q s=withChild rh grh k N q s (ret .failed) ref := by
  by_cases h : inPrimeInterval (baseCut k N) (childAt k (first k) N) q=true
  · erw [withNumbers,if_pos h,withChild,dif_pos h]
    have ok := (ReachedAuxiliarySource.interval_iff rh grh _ _ _).mp h
    exact same ⟨⟨q,LateAuxiliaryExecutedTree.child_of_le ok.1 ok.2.1 ok.2.2⟩,s⟩
  · erw [withNumbers,if_neg h,withChild,dif_neg h]

def internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (S : Schedule) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    List Frame → (q : ℕ) → ZMod q → Input (Outcome N Word)
  | [],_,_ => ret .failed
  | R::rs,q,s =>
    if q≤R.parent then
      if q≤R.child then internal rh grh N S Q r F bad rs q s
      else transform (frameNumbers rh grh N S R (.internal q s) Q r F bad
          (withNumbers S (internal rh grh N S Q r F bad rs))) Prod.snd
    else ret .failed

theorem internal_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (rows : List Row) (key : Key k N) :
    internal rh grh N (reference k N) Q r F bad (rows.map (referenceFrame k N)) key.1.val key.2 =
      BitAuxiliarySourceCursor.internal rh grh k N Q r F bad rows key := by
  induction rows generalizing key with
  | nil => rfl
  | cons R rs ih =>
    have step (q : ℕ) (s : ZMod q) :
        withNumbers (reference k N) (internal rh grh N (reference k N) Q r F bad
          (rs.map (referenceFrame k N))) q s =
        withChild rh grh k N q s (ret .failed) (BitAuxiliarySourceCursor.internal rh grh k N Q r F bad rs) :=
      child_value rh grh k N q s _ _ ih
    have next : withNumbers (reference k N) (internal rh grh N (reference k N) Q r F bad
          (rs.map (referenceFrame k N))) =
        (fun q s => withChild rh grh k N q s (ret .failed)
          (BitAuxiliarySourceCursor.internal rh grh k N Q r F bad rs)) :=
      funext (fun q=>funext (step q))
    have projection : (⟨LateAuxiliarySchedule.widthAt k R N,parentAt k R N,
        childAt k R N⟩ : Frame)=referenceFrame k N R := rfl
    simp only [List.map_cons,internal,BitAuxiliarySourceCursor.internal,referenceFrame,
      pointMode,ih]
    rw [projection, frame_value, next]

def sourceWith (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (S : Schedule) (Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    Input (Outcome N Word) :=
  if inPrimeInterval S.base S.first.parent p=true then
    transform (frameNumbers rh grh N S S.first (.source p) Q r F bad
      (withNumbers S (internal rh grh N S Q r F bad S.tail))) Prod.snd
  else ret .failed

theorem mounted_value (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k N Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (pos : 0<N) :
    sourceWith rh grh N (BitAuxiliaryNumberSchedule.mount k N) Q r p F bad =
      BitAuxiliarySourceCursor.source rh grh k N Q r p F bad := by
  rw [BitAuxiliaryNumberSchedule.mount_value pos]
  have down (q : ℕ) (s : ZMod q) :
      withNumbers (reference k N) (internal rh grh N (reference k N) Q r F bad
        (rest k |>.map (referenceFrame k N))) q s=
      BitAuxiliarySourceCursor.down rh grh k N Q r F bad (rest k) q s :=
    child_value rh grh k N q s _ _ (internal_value rh grh k N Q r F bad (rest k))
  change (if inPrimeInterval (baseCut k N) (parentAt k (first k) N) p=true then
    transform (frameNumbers rh grh N (reference k N) (referenceFrame k N (first k)) (.source p) Q r F bad
      (withNumbers (reference k N) (internal rh grh N (reference k N) Q r F bad
        ((rest k).map (referenceFrame k N))))) Prod.snd else ret .failed)=_
  simp only [BitAuxiliarySourceCursor.source,frame_value]
  rw [show withNumbers (reference k N) (internal rh grh N (reference k N) Q r F bad
      ((rest k).map (referenceFrame k N)))=BitAuxiliarySourceCursor.down rh grh k N Q r F bad (rest k)
    from funext fun q=>funext (down q)]

end BitAuxiliaryMountedSource

set_option linter.hashCommand false in
#print axioms BitAuxiliaryMountedSource.mounted_value
