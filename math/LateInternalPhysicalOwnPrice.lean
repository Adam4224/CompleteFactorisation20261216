module

public import LateInternalPhysicalBandEvent
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. Only the intrinsic numerical predicate remains in the
direct parent loss after charging the physical scarcity and the
empty-inclusive half-tail about the actual parent fibre's mean. -/
noncomputable section
namespace LateInternalPhysicalOwnPrice

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainIncoming NativeLateMainSchedule NativeLateMainRootTape
open LateInternalGeometry LateInternalProfile
open FifthIncomingPublic MainSelectedBand
open LateInternalPhysicalParent LateInternalPhysicalBandEvent
open MainPrivateGenusLimit (Rough)
open FiniteExpectation OriginalFieldLaw
open scoped Classical BigOperators Topology
open private markedScale from FifthIncomingPublic

set_option maxHeartbeats 7500000
set_option maxRecDepth 22000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def directRate (N : ℕ) : ℝ :=
  3*(48*exp (-(969/1000:ℝ)*H N)+LateInternalRealizedTail.charge*(D N)^(-7*B N))

/-- The original unnormalized root measure of the literal own test. -/
theorem marked {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
    ∀[NeZero N],Odd N → Rough N →
    ∀p : Incoming k N,p.val≤2^e → ∀n,n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) →
    ∀intrinsic : Intrinsic,
    let u:=originalSampler k N large
    let ν:=markedMean (q:=p.val) u (M N) A.form
    ν (fun Q r s xs=>if ownFailure (k:=k) e large intrinsic A.form Q r s xs then 1 else 0)≤
      ν (fun Q r s xs=>if intrinsic p.val Q r s xs then 1 else 0)+directRate N := by
  filter_upwards [LateInternalRealizedTail.original late rh grh 1 zero_lt_one,
    LateInternalRealizedRare.normalized late rh grh,NativeLateMainMark.original late rh]
    with N half rare marks
  intro e ok nz odd rough p ph n dn b irr mon bd A large env intrinsic u ν
  let P := NativeLateMainJointLaw.law k N (M N) (n+2) large env
  let R := PhysicalRootedLaw.mark (q:=p.val) A.form
  let mass := PhysicalRootedLaw.count P R (fun _=>1)
  let o : OriginalMainCalibration.Mode e (cut k N e) 1 zero_lt_one := .ordinary
  obtain ⟨mp,hs⟩ := half e ok odd rough p ph o n dn irr mon bd A large env
  let J := PhysicalRootedLaw.rooted P R mp
  let T := fun z : NativeLateMainJointLaw.Tape×ZMod p.val =>
    LateInternalRealizedTail.observedFailure k e o.ask z.1.1.1 z.1.1.2 large
      (A.form z.1.1.1 z.1.1.2) z.2 z.1.2
  let E := fun z : NativeLateMainJointLaw.Tape×ZMod p.val =>
    LateInternalRealizedRare.rare k N e p.val z.1.1.1 z.1.1.2 z.2
  let I := fun z : NativeLateMainJointLaw.Tape×ZMod p.val =>
    intrinsic p.val z.1.1.1 z.1.1.2 z.2 z.1.2
  let G := fun z : NativeLateMainJointLaw.Tape×ZMod p.val =>
    ownFailure (k:=k) e large intrinsic A.form z.1.1.1 z.1.1.2 z.2 z.1.2
  have hT : J.prob T≤LateInternalRealizedTail.charge*(D N)^(-7*B N) := (hs mp).1
  have hE : J.prob E≤48*exp (-(969/1000:ℝ)*H N) :=
    ((rare e ok odd rough p ph n dn A large env).2 mp).2.1
  have point (z : NativeLateMainJointLaw.Tape×ZMod p.val) : G z → I z ∨ E z ∨ T z := by
    rintro ⟨_,h|h|h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  have eventBound : J.prob G≤J.prob I+(J.prob E+J.prob T) := by
    unfold FiniteExpectation.Law.prob
    simp only [←J.mean_add]
    apply J.mono
    intro z _
    change (if G z then (1:ℝ) else 0)≤
      (if I z then 1 else 0)+((if E z then 1 else 0)+(if T z then 1 else 0))
    by_cases g : G z
    · rw [if_pos g]
      rcases point z g with a|a|a
      · rw [if_pos a]
        split <;> split <;> norm_num
      · rw [if_pos a]
        split <;> split <;> norm_num
      · rw [if_pos a]
        split <;> split <;> norm_num
    · rw [if_neg g]
      split <;> split <;> split <;> norm_num
  have massEq : mass=ν (fun _ _ _ _=>1) :=
    NativeLateMainJointLaw.original (k:=k) (q:=p.val) large env A.form (fun _ _ _ _=>1)
  have massBound : mass≤3:=massEq.le.trans (marks n dn p large A.form).2.1
  have project (F : MarkFunction p.val ℝ) : J.mean (NativeLateMainJointLaw.lift F)*mass=ν F := by
    change (PhysicalRootedLaw.rooted P R mp).mean (NativeLateMainJointLaw.lift F)*mass=_
    rw [PhysicalRootedLaw.mean]
    change PhysicalRootedLaw.count P R (NativeLateMainJointLaw.lift F)/mass*mass=_
    rw [div_mul_cancel₀ _ mp.ne']
    exact NativeLateMainJointLaw.original (k:=k) large env A.form F
  have gEq : J.prob G*mass=ν (fun Q r s xs=>if ownFailure (k:=k) e large intrinsic A.form Q r s xs then 1 else 0) :=
    project (fun Q r s xs=>if ownFailure (k:=k) e large intrinsic A.form Q r s xs then 1 else 0)
  have iEq : J.prob I*mass=ν (fun Q r s xs=>if intrinsic p.val Q r s xs then 1 else 0) :=
    project (fun Q r s xs=>if intrinsic p.val Q r s xs then 1 else 0)
  have rates0 : 0≤48*exp (-(969/1000:ℝ)*H N)+LateInternalRealizedTail.charge*(D N)^(-7*B N) :=
    (add_nonneg (SameFieldMeasure.probNonneg J E) (SameFieldMeasure.probNonneg J T)).trans (add_le_add hE hT)
  rw [←gEq,←iEq]
  calc
    _≤(J.prob I+(48*exp (-(969/1000:ℝ)*H N)+LateInternalRealizedTail.charge*(D N)^(-7*B N)))*mass :=
      mul_le_mul_of_nonneg_right (eventBound.trans (add_le_add_right (add_le_add hE hT) _)) mp.le
    _=J.prob I*mass+(48*exp (-(969/1000:ℝ)*H N)+LateInternalRealizedTail.charge*(D N)^(-7*B N))*mass := by ring
    _≤_ := add_le_add_right ((mul_le_mul_of_nonneg_left massBound rates0).trans_eq (by unfold directRate;ring)) _


/-- In the native recursion the intrinsic test is the actual numerical
recognition predicate for the marked prime. -/
theorem numerical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
    ∀[NeZero N],Odd N → Rough N →
    ∀p : Incoming k N,p.val≤2^e → ∀n,n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(A : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) →
    let u:=originalSampler k N large
    let ν:=markedMean (q:=p.val) u (M N) A.form
    ν (fun Q r s xs=>if ownFailure (k:=k) e large
      (fun q _ _ _ _=>NumericalPrimeBands.bad q) A.form Q r s xs then (1:ℝ)/p.val else 0)≤
      ((1:ℝ)/p.val)*((if NumericalPrimeBands.bad p.val then 3 else 0)+directRate N) := by
  filter_upwards [LateInternalPhysicalOwnPrice.marked late rh grh,NativeLateMainMark.original late rh] with N price total
  intro e ok nz odd rough p ph n dn b irr mon bd A large env u ν
  let I : Intrinsic := fun q _ _ _ _=>NumericalPrimeBands.bad q
  have d := price e ok odd rough p ph n dn irr mon bd A large env I
  have intrinsic : ν (fun Q r s xs=>if I p.val Q r s xs then 1 else 0)≤
      if NumericalPrimeBands.bad p.val then 3 else 0 := by
    by_cases bad : NumericalPrimeBands.bad p.val
    · simpa only [I,bad,if_true] using (total n dn p large A.form).2.1
    · simp [I,bad,ν,markedMean,vectorConst,originalMean]
  have raw := d.trans (add_le_add_left intrinsic (directRate N))
  have scale := markedScale (q:=p.val) u (M N) A.form (1/(p.val:ℝ))
    (fun Q r s xs=>if ownFailure (k:=k) e large I A.form Q r s xs then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at scale
  exact scale.le.trans (mul_le_mul_of_nonneg_left raw (div_nonneg zero_le_one (Nat.cast_nonneg _)))
end LateInternalPhysicalOwnPrice
