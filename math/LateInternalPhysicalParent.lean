module

public import LateInternalPhysicalDebit
public import LateInternalOrdinaryReference
public import LateInternalRealizedTail

@[expose] public section

/-! Astra 6.2. The native parent loss test uses its own completed finite
fibre mean, with the checked scarcity and half-tail tests as the direct
failures. -/
noncomputable section
namespace LateInternalPhysicalParent

open Filter Real Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open LateInternalCountError (observed)
open LateInternalReferenceBudget (K Kp)
open LateInternalOctaveNormalization (ownReference)
open LateInternalRealizedRare (scarcity)
open LateInternalRealizedTail (observedFailure)
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open FifthIncomingPublic LateInternalPhysicalDebit LateInternalPhysicalExchange
open LateInternalPhysicalIncidence
open FiniteExpectation
open scoped Classical Topology BigOperators

set_option maxHeartbeats 9500000
set_option maxRecDepth 22000

local instance {k N : ℕ} (q : Incoming k N) : Fact q.val.Prime := ⟨(incomingData q).1⟩
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def own {n q N : ℕ} [NeZero q] (k e Q r : ℕ) (large : 64≤N.size)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (xs : List (Option ℤ)) (intrinsic : Prop) : Prop :=
  intrinsic ∨ scarcity k N e q Q r s ∨ observedFailure k e .ordinary Q r large f s xs

def mean {n q N : ℕ} (k e Q r : ℕ) (large : 64≤N.size)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) : ℝ :=
  (NativeLateMainFibre.original k N Q r large f s).mean (observed k N e .ordinary f Q r s)

def constant : ℝ := lowerConstant/(8*K^3)

theorem constantPos : 0<constant :=
  div_pos lowerConstant_pos (mul_pos (by norm_num) (pow_pos Kp _))

theorem point {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
    ∀n,n+2=mainDegree N → ∀p : Incoming k N,p.val≤2^e →
    (∀q : ℕ,q.Prime → q≤y N → ¬q∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size) (bad : Bad k N),
    ∀ Q : ℕ,Q∈fieldPrimes (M N) → ∀r : ℕ,r∈offsets (M N) →
    ∀(s : ZMod p.val) (xs : List (Option ℤ)),xs.length=n+2 → ∀intrinsic : Prop,
    let f:=A.form Q r
    let O:=own k e Q r large f s xs intrinsic
    let μ:=mean k e Q r large f s
    (if failed e bad f Q r xs p.val s O μ then 1/(p.val:ℝ) else 0) ≤
      (if IsUnit (Q:ZMod N) ∧ marked Q r f s xs ∧ O then 1/(p.val:ℝ) else 0)+
      (4/constant)*(if IsUnit (Q:ZMod N) ∧ marked Q r f s xs then
        coefficient k N e p.val*debt e bad f Q r xs p.val s else 0) := by
  apply LateInternalProfile.uniform (LateInternalProfile.live late)
  intro e₀ fit
  filter_upwards [LateInternalRealizedFloor.selected rh grh late e₀ fit 1 zero_lt_one,
    LateInternalOrdinaryReference.comparable rh grh late,
    LateInternalReferenceBudget.selected rh grh late e₀ fit 1 zero_lt_one,fit]
    with N floors comparable scales good
  intro n dn p ph rough B₂ irr mon bd A large bad Q hQ r hr s xs len intrinsic f O μ
  let e:=e₀ N
  let o : Mode e (cut k N e) 1 zero_lt_one := .ordinary
  let v:=LateInternalReferenceBudget.scale k N e p.val o.ask
  let τ:=ownReference k N e p.val
  have pp := (incomingData p).1
  have pl := (incomingData p).2.1.le
  have comp : τ/K≤v ∧ v≤2*K*τ := comparable e good p.val pp pl ph
  have vp : 0<v := (scales p.val o pp pl ph).2.1
  have τp : 0<τ := by
    by_contra! h
    exact (not_le_of_gt vp) (comp.2.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) Kp.le) h))
  apply parent e bad f Q hQ r hr xs len s O μ constant constantPos τp
  intro uq mark goodOwn
  have notScarce : ¬scarcity k N e p.val Q r s := fun h=>goodOwn (Or.inr (Or.inl h))
  have enough : childReference p.val (y N) (M N) (width k N e)/2≤
      ((childBox p.val (y N) (M N) (width k N e) Q r s).card:ℝ) :=
    le_of_not_gt notScarce
  have low : lowerConstant*(v/(8*K^2))≤μ :=
    (floors n dn p ph o rough irr mon bd A large Q r hQ hr uq s mark.1).2.2.2 enough
  have tie : constant*τ=lowerConstant*((τ/K)/(8*K^2)) := by
    unfold constant
    rw [div_div,←mul_div_assoc,div_mul_eq_mul_div₀]
    congr 1
    ring
  refine ⟨?_,?_⟩
  · rw [tie]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right comp.1 (mul_nonneg (by norm_num) (sq_nonneg K)))
      lowerConstant_pos.le).trans low
  · have h : ¬FiniteRealizedTail.failure (1/2) μ (observed k N e .ordinary f Q r s xs) :=
      fun h=>goodOwn (Or.inr (Or.inr h))
    have b := (abs_le.mp (le_of_not_gt (fun hg=>h (Or.inr hg)) :
      |observed k N e .ordinary f Q r s xs-μ|≤(1/2:ℝ)*μ)).1
    linarith only [b]

end LateInternalPhysicalParent
