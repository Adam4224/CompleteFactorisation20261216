module

public import BitYSparseAuxSchedule
import all BitPublicPivotCursor

@[expose] public section

/-! Scan the ordered, reached list of auxiliary fields. The successful
field supplies a single tagged word. -/
namespace BitYSparse
open Filter
open LateOpenedProbePayoff (Data)
open BitPublicPivotDebit (SourceForm)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open BitAuxiliaryPaidDrive (Pay cursor map_value bind_value)
open BitAuxiliaryPaidPoint (extra_value)
open BitPublicPaidPivot (scan fields)
open BitPublicPivotCursor (draws memo auxSlot)
open BitAuxiliaryNumberSchedule (mount)
open MainInternalChildLoop (Outcome)
open ReachedAuxiliaryPivot (tag)
open private actualSupport from BitPublicPivotCursor
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

theorem scan_yields {N : ℕ} {X : Type} (tick m : ℕ) (f : Fin m→Pay (Outcome N X)) (P : X→Prop)
    (good : ∀ i,Yields (cursor (f i)) (Holds P)) :
    Yields (cursor (scan tick m f)) (Holds P) := by
  induction m with
  | zero => rw [scan]; exact Yields.pure trivial
  | succ m ih =>
    rw [scan,extra_value,bind_value]
    refine Yields.bind (good 0) ?_
    intro z h
    cases z with
    | failed => exact ih (fun i=>f i.succ) (fun i=>good i.succ)
    | factor => exact Yields.pure trivial
    | row => exact Yields.pure h

theorem auxiliary_price {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {n m : ℕ} (D : Data k N n m)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
    (form : SourceForm D), AuxiliaryBound D rh grh a form (auxWord k N) := by
  filter_upwards [mount_fits late] with N fits
  intro inst n m D rh grh a form p _ i x y word hit
  have big : 3*N.size<auxBits k N := by unfold auxBits; omega
  have all : Yields (cursor (fieldTrial D rh grh a form p))
      (Holds (fun z=>wordBits z.2≤auxWord k N)) := by
    unfold fieldTrial fields
    refine scan_yields _ _ _ _ ?_
    intro j
    have ok := actualSupport D j
    have localBound := aux_source rh grh 0 0 N (mount k N) ((draws D).get j).1 ((draws D).get j).2.1
      (memo form j) (a (auxSlot D j)).bad (auxBits k N) big (fits _ _ ok.1 ok.2) p
    rw [aux_length] at localBound
    rw [map_value]
    refine Yields.map localBound ?_
    intro z h
    cases z <;> exact h
  exact (show wordBits word ≤ auxWord k N from all (.row (i,word)) x y hit).trans (Nat.le_add_right _ _)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.auxiliary_price
