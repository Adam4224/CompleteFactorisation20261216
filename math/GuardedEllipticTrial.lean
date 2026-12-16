module

public import GuardedEllipticStages
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! Astra 6.2. Connect the original elliptic coefficient triple to the
factor-producing prefix of the checked, exact scalar program. -/

namespace GuardedEllipticTrial
open GenusTwoCompositeDraw GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStages WeierstrassCurve.Affine

structure Draw (R : Type*) where
  A : R
  x : R
  y : R

def Draw.map (f : R → S) (t : Draw R) : Draw S := ⟨f t.A,f t.x,f t.y⟩

def Draw.B [Ring R] (t : Draw R) : R := t.y^2-t.x^3-t.A*t.x

def Draw.curve [Ring R] (t : Draw R) : WeierstrassCurve R := model t.A t.B

def Draw.raw (t : Draw R) : RawPoint R := .affine t.x t.y

theorem mapB {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (t : Draw R) :
    (t.map f).B=f t.B := by simp [Draw.map,Draw.B]

theorem mapCurve {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Draw R) :
    (t.map f).curve = t.curve.map f := by
  ext <;> simp [Draw.curve, model, WeierstrassCurve.map, Draw.map, mapB]
  simp [Draw.B]

theorem mapDiscriminant {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Draw R) :
    (t.map f).curve.Δ=f t.curve.Δ := by rw [mapCurve, WeierstrassCurve.map_Δ]

theorem onCurve {R : Type*} [CommRing R] (t : Draw R) : t.curve.toAffine.Equation t.x t.y := by
  rw [equation_iff]
  simp [Draw.curve, model, WeierstrassCurve.toAffine, Draw.B]

def Draw.point {R : Type*} [Field R] (t : Draw R) (good : t.curve.Δ≠0) : t.curve.toAffine.Point :=
  .some t.x t.y ((t.curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero good).mp (onCurve t))

theorem pointNonzero {R : Type*} [Field R] (t : Draw R) (good : t.curve.Δ≠0) :
    t.point good≠0 := by
  exact Point.some_ne_zero _

def pointCode {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → Option (R×R)
  | .zero => none
  | .some (x := x) (y := y) _ => some (x,y)

theorem pointCodeInjective {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R) :
    Function.Injective (pointCode (W := W)) := by
  intro P Q same
  cases P <;> cases Q <;> cases same <;> rfl

instance finitePoint {R : Type*} [CommRing R] [Finite R] (W : WeierstrassCurve.Affine R) :
    Finite W.Point := by
  letI := Fintype.ofFinite R
  exact Finite.of_injective pointCode (pointCodeInjective W)

def Draw.reduced {n p : ℕ} (hp : p∣n) (t : Draw (ZMod n)) : Draw (ZMod p) :=
  t.map (red hp)

def pointAt {R : Type*} [Field R] (t : Draw R) (b : R)
    (eq : t.B=b) (good : t.curve.Δ≠0) : (model t.A b).toAffine.Point :=
  .some t.x t.y (((model t.A b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (by simpa only [Draw.curve, eq] using good)).mp
    (by simpa only [Draw.curve, eq] using onCurve t))

def localPoint {n p : ℕ} [Fact p.Prime] (hp : p∣n) (t : Draw (ZMod n))
    (good : (t.reduced hp).curve.Δ≠0) :
    (model (red hp t.A) (red hp t.B)).toAffine.Point :=
  pointAt (t.reduced hp) (red hp t.B) (mapB (red hp) t) good

theorem localCoordinates {n p : ℕ} [Fact p.Prime] (hp : p∣n) (t : Draw (ZMod n))
    (good : (t.reduced hp).curve.Δ≠0) :
    t.raw.map (red hp)=coordinates (localPoint hp t good) := rfl

theorem localPointNonzero {n p : ℕ} [Fact p.Prime] (hp : p∣n) (t : Draw (ZMod n))
    (good : (t.reduced hp).curve.Δ≠0) : localPoint hp t good≠0 := by
  exact Point.some_ne_zero _

def trial {n : ℕ} (y w : ℕ) (t : Draw (ZMod n)) : Result (RawPoint (ZMod n)) :=
  match test t.curve.Δ with
  | .zero => .invalid
  | .factor d => .factor d
  | .unit => stages t.A (printedStages y w) t.raw

structure Transition {G : Type*} [AddMonoid G] (P : G) (ks : List ℕ) where
  pre : List ℕ
  r : ℕ
  post : List ℕ
  split : ks=pre++r::post
  before : pre.prod • P≠0
  after : (pre++[r]).prod • P=0

private def moveTransition {R : Type*} [Field R] [DecidableEq R] (t : Draw R) (b : R) (eq : t.B=b)
    (good : t.curve.Δ≠0) {ks : List ℕ} (tr : Transition (t.point good) ks) :
    Transition (pointAt t b eq good) ks := by
  subst b
  exact tr

private theorem moveTransitionStage {R : Type*} [Field R] [DecidableEq R] (t : Draw R) (b : R) (eq : t.B=b)
    (good : t.curve.Δ≠0) {ks : List ℕ} (tr : Transition (t.point good) ks) :
    (moveTransition t b eq good tr).r=tr.r := by
  subst b
  rfl

/-- A selected good-prime transition depends only on that field's
original raw triple. Its choice is used in the probability proof. -/
noncomputable def targetTransition {R : Type*} [Field R] [DecidableEq R] [Finite R]
    (t : Draw R) (good : t.curve.Δ≠0) (y w : ℕ)
    (bound : Nat.card t.curve.toAffine.Point≤upper y)
    (smooth : ∀ r∈(Nat.card t.curve.toAffine.Point).primeFactors,r≤w) :
    Transition (t.point good) (printedStages y w) := by
  have all : Nat.card t.curve.toAffine.Point ∣ (printedStages y w).prod :=
    printedDivisible y w _ Nat.card_pos.ne' bound smooth
  have orderDivides : addOrderOf (t.point good) ∣ (printedStages y w).prod :=
    (addOrderOf_dvd_natCard (t.point good)).trans all
  have finish := addOrderOf_dvd_iff_nsmul_eq_zero.mp orderDivides
  have nonempty : Nonempty (Transition (t.point good) (printedStages y w)) := by
    obtain ⟨pre,r,post,split,before,after⟩ :=
      transition _ _ (pointNonzero t good) finish
    exact ⟨⟨pre,r,post,split,before,after⟩⟩
  exact Classical.choice nonempty

/-- The prescribed full program finds a proper divisor for a target
transition and a good second curve with group order coprime to that stage.
The hypothesis is on the actual second field group. -/
theorem trialFactor {n p q : ℕ} [NeZero n] [Fact p.Prime] [Fact q.Prime]
    (hp : p∣n) (hq : q∣n) (t : Draw (ZMod n)) (y w : ℕ)
    (gp : (t.reduced hp).curve.Δ≠0) (gq : (t.reduced hq).curve.Δ≠0)
    (tr : Transition (localPoint hp t gp) (printedStages y w))
    (cop : (Nat.card (model (red hq t.A) (red hq t.B)).toAffine.Point).Coprime tr.r) :
    ∃ d, proper n d ∧ trial y w t=.factor d := by
  have nonzero : t.curve.Δ≠0 := by
    intro zero
    apply gp
    rw [Draw.reduced, mapDiscriminant, zero, map_zero]
  unfold trial
  generalize guard : test t.curve.Δ=out
  have testOk := testSound t.curve.Δ
  rw [guard] at testOk
  cases out with
  | zero => exact (nonzero testOk).elim
  | factor d => exact ⟨d,testOk,rfl⟩
  | unit =>
    let Q := localPoint hq t gq
    have fixed := fixedFlag Q tr.pre tr.r cop
    have pcoords := localCoordinates hp t gp
    have qcoords := localCoordinates hq t gq
    by_cases qpre : tr.pre.prod • Q=0
    · rw [tr.split]
      apply factorAtPrefix hp hq t.A t.B t.raw _ Q pcoords qcoords
      intro eq
      exact tr.before (eq.mpr qpre)
    · have qpost := mt fixed.mp qpre
      rw [tr.split, show tr.pre++tr.r::tr.post=(tr.pre++[tr.r])++tr.post by simp]
      apply factorAtPrefix hp hq t.A t.B t.raw _ Q pcoords qcoords
      intro eq
      exact qpost (eq.mp tr.after)

/-- The selected transition and the second-curve condition may be
formed on the reduced raw triples themselves. -/
theorem trialFactorReduced {n p q : ℕ} [NeZero n] [Fact p.Prime] [Fact q.Prime]
    (hp : p∣n) (hq : q∣n) (t : Draw (ZMod n)) (y w : ℕ)
    (gp : (t.reduced hp).curve.Δ≠0) (gq : (t.reduced hq).curve.Δ≠0)
    (tr : Transition ((t.reduced hp).point gp) (printedStages y w))
    (cop : (Nat.card (t.reduced hq).curve.toAffine.Point).Coprime tr.r) :
    ∃ d, proper n d ∧ trial y w t=.factor d := by
  have mapBp : (t.reduced hp).B = red hp t.B := mapB (red hp) t
  apply trialFactor hp hq t y w gp gq (moveTransition (t.reduced hp) _ mapBp gp tr)
  rw [moveTransitionStage (t.reduced hp) _ mapBp gp tr]
  have curve : (t.reduced hq).curve=(model (red hq t.A) (red hq t.B)) := by
    change model (red hq t.A) ((t.map (red hq)).B)=_
    rw [mapB]
  rw [←curve]
  exact cop

end GuardedEllipticTrial
