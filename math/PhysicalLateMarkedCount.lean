module

public import PhysicalLateCountArithmetic
public import PhysicalLateAuxiliaryJointProxy
public import LateAuxiliaryOriginalResidual
public import LateAuxiliaryCountDecomposition

@[expose] public section

/-! Astra 6.2. The complete observed auxiliary count at the exact scale under the original finite root mark. -/
noncomputable section
namespace PhysicalLateMarkedCount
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
open scoped Classical Topology BigOperators
set_option maxRecDepth 21000
set_option maxHeartbeats 7000000

theorem originalPriced (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N → 0<p → p.Coprime q → N.Coprime p →
    baseCut j N≤q → requests j R N q p → (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size)
    (o : Mode (parentExp j R N) (exponent j R N) ω ω0),
    let M:=fieldHeight j N
    let d:=weightedReference q p o.ask
    let ν:=markedMean (AuxiliaryActualRootLaw.sampler N large) M base.form (q:=q)
    let mass:=ν (fun _ _ _ _=>1)
    let Z:=fun Q a (s : ZMod q) xs=>hits p Q a s (base.form Q a) o.ask (PhysicalFiniteSampler.decode (n+2) xs)
    0<d ∧ 1/8≤mass ∧ mass≤3 ∧
    ν (fun Q a s xs=>exceeds (d/20) (Z Q a s xs-d*bias M Q))/mass≤65540*(D N)^(-7*B N) ∧
    ν (fun Q a s xs=>(Z Q a s xs/d-bias M Q)^2)/mass≤
      3*(14976*(error N)^2+(D N)^(-7*B N)+384*η^2+24*(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N):=by
  filter_upwards [PhysicalLateAuxiliaryJointProxy.marked rh grh late row ω ω0,
    LateAuxiliaryOriginalResidual.marked rh grh late row ω ω0,
    LateAuxiliaryPhysicalCentre.marked rh grh late row ω ω0,
    LateAuxiliaryPhysicalCentreL2.marked rh grh late row ω ω0 η ep,
    (AuxiliaryFieldGeometry.heightTop (du j) (scalePos late R).2.1).eventually_ge_atTop 32] with N proxy signed rat ratL2 M32
  intro n q p inst deg pp pc tag yq req rough B₂ irr mon bd base large o M d ν mass Z
  let u:=AuxiliaryActualRootLaw.sampler N large
  let f:=base.form
  let S:=fun Q a (s : ZMod q)=>siteSum q p Q a s o.ask
  let U:=fun Q a (s : ZMod q) xs=>observable p Q a s (f Q a) o.ask (some (PhysicalFiniteSampler.decode (n+2) xs))
  let T:=fun Q a (s : ZMod q) xs=>LateAuxiliaryResidualSquare.guardedCount p Q a s (f Q a) o.ask (PhysicalFiniteSampler.decode (n+2) xs)
  let L:=fun Q a (s : ZMod q) (_xs : List (Option ℤ))=>LateAuxiliaryPhysicalCentre.test q p Q a s o.ask
  let Bp:=fun Q a (s : ZMod q) xs=>fail (S Q a s) (U Q a s xs)
  let W:=fun Q a (s : ZMod q) xs=>(T Q a s xs/d)^2
  let F:=fun Q a (s : ZMod q) xs=>(U Q a s xs/d-S Q a s/d)^2
  let G:=fun Q a (s : ZMod q) (_xs : List (Option ℤ))=>LateAuxiliaryPhysicalCentreL2.gapSq q p Q a s o.ask
  obtain ⟨dp,mp,pT,pE⟩:=proxy n q p deg pp pc yq req B₂ base large o
  obtain ⟨ml,mu,sg⟩:=signed n q p deg pp pc tag yq req rough B₂ irr mon bd base large o
  have st:= (rat n q p deg pp pc yq req large f o).2.2
  have sl:= (ratL2 n q p deg pp pc yq req large f o).2.2
  let h:=(D N)^(-7*B N)
  have ps : ν Bp/mass≤3*h:=pT
  have pe : ν F/mass≤14976*(error N)^2:=pE
  have rs : ν L/mass≤h:=st
  have re : ν G/mass≤384*η^2+24*(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N:=sl
  have eqW : W=fun Q a s xs=>(1/d^2)*(T Q a s xs)^2:=by funext Q a s xs;dsimp only [W];ring
  have ws : ν W/mass≤h:=by
    rw [eqW,show ν (fun Q a s xs=>(1/d^2)*(T Q a s xs)^2)=_ from scaleOnMarks u M f (1/d^2) (fun Q a s xs=>(T Q a s xs)^2)]
    change (1/d^2)*_ /mass≤h
    convert sg using 1
    ring
  have eq (Q a : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : Z Q a s xs=U Q a s xs+T Q a s xs:=
    LateAuxiliaryCountDecomposition.word p Q a s (f Q a) o.ask xs
  refine ⟨dp,ml,mu,?_,?_⟩
  · have v:=orderedOnMarks u M f (fun Q a s xs=>exceeds (d/20) (Z Q a s xs-d*bias M Q))
      (fun Q a s xs=>L Q a s xs+Bp Q a s xs+65536*W Q a s xs)
      (fun Q hQ a _ s xs _=>PhysicalLateCountArithmetic.threshold dp (biasCap M32 hQ).2 (eq Q a s xs))
    rw [addOnMarks,addOnMarks,scaleOnMarks] at v
    have b:=div_le_div_of_nonneg_right v mp.le
    change _ ≤ (ν L+ν Bp+65536*ν W)/mass at b
    rw [add_div,add_div,mul_div_assoc] at b
    apply b.trans (show ν L/mass+ν Bp/mass+65536*(ν W/mass)≤65540*h by linarith only [rs,ps,ws])
  · have v:=orderedOnMarks u M f (fun Q a s xs=>(Z Q a s xs/d-bias M Q)^2)
      (fun Q a s xs=>3*(F Q a s xs+W Q a s xs+G Q a s xs))
      (fun Q _ a _ s xs _=>PhysicalLateCountArithmetic.energy (b:=bias M Q) (m:=d) (eq Q a s xs))
    rw [scaleOnMarks,addOnMarks,addOnMarks] at v
    have b:=div_le_div_of_nonneg_right v mp.le
    change _≤3*(ν F+ν W+ν G)/mass at b
    rw [mul_div_assoc,add_div,add_div] at b
    exact b.trans (by linarith only [pe,ws,re])

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N → 0<p → p.Coprime q → N.Coprime p →
    baseCut j N≤q → requests j R N q p → (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (large : 64≤N.size)
    (o : Mode (parentExp j R N) (exponent j R N) ω ω0),
    let M:=fieldHeight j N
    let d:=weightedReference q p o.ask
    let ν:=markedMean (AuxiliaryActualRootLaw.sampler N large) M base.form (q:=q)
    let mass:=ν (fun _ _ _ _=>1)
    let Z:=fun Q a (s : ZMod q) xs=>hits p Q a s (base.form Q a) o.ask (PhysicalFiniteSampler.decode (n+2) xs)
    0<d ∧ 1/8≤mass ∧ mass≤3 ∧
    ν (fun Q a s xs=>exceeds (d/20) (Z Q a s xs-d*bias M Q))/mass≤(D N)^(-6*B N) ∧
    ν (fun Q a s xs=>(Z Q a s xs/d-bias M Q)^2)/mass≤
      3*(14976*(error N)^2+(D N)^(-7*B N)+384*η^2+24*(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N):=by
  filter_upwards [originalPriced rh grh late row ω ω0 η ep,PhysicalLateCountArithmetic.price] with N paid price
  intro n q p inst deg pp cop tag yq req rough F irr mon bd base large o M d ν mass Z
  obtain ⟨dp,ml,mu,t,e⟩:=paid n q p deg pp cop tag yq req rough F irr mon bd base large o
  exact ⟨dp,ml,mu,t.trans price,e⟩
end PhysicalLateMarkedCount
#print axioms PhysicalLateMarkedCount.original
