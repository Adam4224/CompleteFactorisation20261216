module

public import PhysicalLateAuxiliaryErrors
public import PhysicalLateAuxiliaryOwnProxy
public import LateAuxiliaryOwnResidual
public import LateAuxiliaryCountDecomposition

@[expose] public section

/-! Astra 6.2. The complete observed auxiliary count on the actual unmarked field and coefficient law. -/
noncomputable section
namespace PhysicalLateOwnCount
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryProjectionReference (weightedReference)
open OriginalMainCalibration (Mode)
open OriginalMainProxyConcentration (error)
open LateAuxiliaryPhysicalCentre (siteSum)
open PhysicalLateAuxiliaryProxyFluctuation (observable)
open PhysicalLateAuxiliaryProxyTail (fail)
open LateAuxiliaryCountDecomposition (hits)
open LateAuxiliaryWeightedProjection (bias biasCap)
open PhysicalLateCountArithmetic (exceeds)
open AuxiliaryCleanTape (tapeMean)
open AuxiliaryCompletedLaw (observed)
open PhysicalAuxiliaryObservedMix (observation)
open scoped Classical Topology BigOperators
set_option maxRecDepth 21000
set_option maxHeartbeats 7000000

theorem completedSquare {d : ℕ} (g : (Fin d→ℤ)→ℝ) (xs : List (Option ℤ)) :
    (observed g (observation d xs))^2=DyadicSearchLaw.completed (fun z=>(g z)^2) xs:=by
  unfold observation DyadicSearchLaw.completed
  split <;> simp [observed]

theorem originalPriced (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=fieldDegree j N → 0<p → N.Coprime p →
    requests j R N 1 p → (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (env : 0<envSize (fieldHeight j N))
    (o : Mode (parentExp j R N) (exponent j R N) ω ω0),
    let M:=fieldHeight j N
    let d:=weightedReference 1 p o.ask
    let ν:=tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2)
    let Z:=fun Q a xs=>observed (hits p Q a (0:ZMod 1) (base.form Q a) o.ask) (observation (n+2) xs)
    0<d ∧ ν (fun Q a xs=>exceeds (d/20) (Z Q a xs-d*bias M Q))≤65540*(D N)^(-7*B N) ∧
    ν (fun Q a xs=>(Z Q a xs/d-bias M Q)^2)≤
      3*(624*(error N)^2+(D N)^(-7*B N)+16*η^2+(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N):=by
  filter_upwards [PhysicalLateAuxiliaryOwnProxy.original rh grh late row ω ω0,
    LateAuxiliaryOwnResidual.original rh grh late row ω ω0,
    LateAuxiliaryPhysicalCentre.prospective rh grh late row ω ω0,
    LateAuxiliaryPhysicalCentreL2.prospective rh grh late row ω ω0 η ep,
    (AuxiliaryFieldGeometry.heightTop (du j) (scalePos late R).2.1).eventually_ge_atTop 32,
    PhysicalLateAuxiliaryErrors.rationalPrice j] with N proxy signed rat ratL2 M32 rq
  intro n p deg pp tag req rough B₂ irr mon bd base large env o M d ν Z
  let u:=AuxiliaryActualRootLaw.sampler N large
  let f:=base.form
  let S:=fun Q a=>siteSum 1 p Q a (0:ZMod 1) o.ask
  let U:=fun Q a xs=>observable p Q a (0:ZMod 1) (f Q a) o.ask (observation (n+2) xs)
  let T:=fun Q a xs=>observed (LateAuxiliaryResidualSquare.guardedCount p Q a (0:ZMod 1) (f Q a) o.ask) (observation (n+2) xs)
  let L:=fun Q a (_xs : List (Option ℤ))=>LateAuxiliaryPhysicalCentre.test 1 p Q a (0:ZMod 1) o.ask
  let Bp:=fun Q a xs=>fail (S Q a) (U Q a xs)
  let W:=fun Q a xs=>(T Q a xs/d)^2
  let F:=fun Q a xs=>(U Q a xs/d-S Q a/d)^2
  let G:=fun Q a (_xs : List (Option ℤ))=>LateAuxiliaryPhysicalCentreL2.gapSq 1 p Q a (0:ZMod 1) o.ask
  obtain ⟨dp,pt,pe⟩:=proxy n p deg pp req B₂ base large env o
  have sg:=signed n p deg pp tag req rough B₂ irr mon bd base o
  have st:=rat 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req o
  have sl:=ratL2 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req o
  let h:=(D N)^(-7*B N)
  have rs : ν L≤h:=by
    change tapeMean u M (n+2) _≤_
    rw [AuxiliaryCleanTape.constantOnField]
    rw [PhysicalLateAuxiliaryOwnProxy.average (fun Q a s=>LateAuxiliaryPhysicalCentre.test 1 p Q a s o.ask)] at st
    exact st.trans rq
  have re : ν G≤16*η^2+(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N:=by
    change tapeMean u M (n+2) _≤_
    rw [AuxiliaryCleanTape.constantOnField]
    rw [PhysicalLateAuxiliaryOwnProxy.average (fun Q a s=>LateAuxiliaryPhysicalCentreL2.gapSq 1 p Q a s o.ask)] at sl
    exact sl
  have eqW : W=fun Q a xs=>(1/d^2)*(T Q a xs)^2:=by funext Q a xs;dsimp only [W];ring
  have ws : ν W≤h:=by
    rw [eqW,show ν (fun Q a xs=>(1/d^2)*(T Q a xs)^2)=_ from AuxiliaryCleanTape.scale u M (n+2) (1/d^2) (fun Q a xs=>(T Q a xs)^2)]
    change (1/d^2)*tapeMean u M (n+2) _≤_
    rw [AuxiliaryCleanTape.tapeEq]
    simp only [T,completedSquare]
    rwa [one_div,mul_comm,←div_eq_mul_inv]
  have eq (Q a : ℕ) (xs : List (Option ℤ)) : Z Q a xs=U Q a xs+T Q a xs:=
    LateAuxiliaryCountDecomposition.completed p Q a (0:ZMod 1) (f Q a) o.ask (observation (n+2) xs)
  refine ⟨dp,?_,?_⟩
  · have v:=AuxiliaryCleanTape.mono u M (n+2) (f:=fun Q a xs=>exceeds (d/20) (Z Q a xs-d*bias M Q))
      (g:=fun Q a xs=>L Q a xs+Bp Q a xs+65536*W Q a xs)
      (fun Q hQ a _ xs _=>PhysicalLateCountArithmetic.threshold dp (biasCap M32 hQ).2 (eq Q a xs))
    rw [AuxiliaryCleanTape.add,AuxiliaryCleanTape.add,AuxiliaryCleanTape.scale] at v
    change _≤ν L+ν Bp+65536*ν W at v
    have t : ν Bp≤3*h:=pt
    exact v.trans (show ν L+ν Bp+65536*ν W≤65540*h by linarith only [rs,t,ws])
  · have v:=AuxiliaryCleanTape.mono u M (n+2) (f:=fun Q a xs=>(Z Q a xs/d-bias M Q)^2)
      (g:=fun Q a xs=>3*(F Q a xs+W Q a xs+G Q a xs))
      (fun Q _ a _ xs _=>PhysicalLateCountArithmetic.energy (b:=bias M Q) (m:=d) (eq Q a xs))
    rw [AuxiliaryCleanTape.scale,AuxiliaryCleanTape.add,AuxiliaryCleanTape.add] at v
    change _≤3*(ν F+ν W+ν G) at v
    have fe : ν F≤624*(error N)^2:=pe
    exact v.trans (by linarith only [fe,ws,re])

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=fieldDegree j N → 0<p → N.Coprime p →
    requests j R N 1 p → (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size) (env : 0<envSize (fieldHeight j N))
    (o : Mode (parentExp j R N) (exponent j R N) ω ω0),
    let M:=fieldHeight j N
    let d:=weightedReference 1 p o.ask
    let ν:=tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2)
    let Z:=fun Q a xs=>observed (hits p Q a (0:ZMod 1) (base.form Q a) o.ask) (observation (n+2) xs)
    0<d ∧ ν (fun Q a xs=>exceeds (d/20) (Z Q a xs-d*bias M Q))≤(D N)^(-6*B N) ∧
    ν (fun Q a xs=>(Z Q a xs/d-bias M Q)^2)≤
      3*(624*(error N)^2+(D N)^(-7*B N)+16*η^2+(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N):=by
  filter_upwards [originalPriced rh grh late row ω ω0 η ep,PhysicalLateCountArithmetic.price] with N paid price
  intro n p deg pp tag req rough F irr mon bd base large env o M d ν Z
  obtain ⟨dp,t,e⟩:=paid n p deg pp tag req rough F irr mon bd base large env o
  exact ⟨dp,t.trans price,e⟩
end PhysicalLateOwnCount
#print axioms PhysicalLateOwnCount.original
