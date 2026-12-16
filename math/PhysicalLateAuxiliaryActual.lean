module

public import PhysicalLateMarkedCount
public import PhysicalLateOwnCount

@[expose] public section

/-! Astra 6.2. The printed one-twentieth tail and vanishing original-law quadratic error at every fixed late auxiliary index. -/
noncomputable section
namespace PhysicalLateAuxiliaryActual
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

private theorem scales (j : ℕ) (ε : ℝ) (ep : 0<ε) : ∃η : ℝ,0<η ∧ ∀ᶠ N : ℕ in atTop,
    3*(14976*(error N)^2+(D N)^(-7*B N)+384*η^2+24*(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N)≤ε ∧
    3*(624*(error N)^2+(D N)^(-7*B N)+16*η^2+(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N)≤ε:=by
  let η:=min 1 (ε/9216)
  have hp : 0<η:=lt_min zero_lt_one (by positivity)
  have s : η^2≤η:=by rw [sq];exact mul_le_of_le_one_right hp.le (min_le_left _ _)
  have sm : 3*(384*η^2)<ε:=by linarith only [s,min_le_right 1 (ε/9216),ep]
  obtain ⟨a,b,c⟩:=PhysicalLateAuxiliaryErrors.decay j
  have top:=(((a.const_mul 14976).add b).add_const (384*η^2)).add (c.const_mul (24*(2+4*η^2)))
  have large:=top.const_mul 3
  simp only [mul_zero,zero_add,add_zero] at large
  refine ⟨η,hp,?_⟩
  filter_upwards [large.eventually (gt_mem_nhds sm)] with N pass
  have z : 0≤LateAuxiliaryPhysicalCentreL2.rationalError j N:=by unfold LateAuxiliaryPhysicalCentreL2.rationalError;positivity
  change 3*(14976*(error N)^2+(D N)^(-7*B N)+384*η^2+24*(2+4*η^2)*LateAuxiliaryPhysicalCentreL2.rationalError j N)<ε at pass
  refine ⟨pass.le,?_⟩
  linarith only [pass,sq_nonneg (error N),sq_nonneg η,mul_nonneg (show 0≤2+4*η^2 by positivity) z]

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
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
    ν (fun Q a s xs=>(Z Q a s xs/d-bias M Q)^2)/mass≤ε:=by
  obtain ⟨η,hη,sc⟩:=scales j ε ep
  filter_upwards [sc,PhysicalLateMarkedCount.original rh grh late row ω ω0 η hη] with N b orig
  intro n q p inst deg pp pq tag yq req rough B₂ irr mon fd base large o M d ν mass Z
  obtain ⟨dp,ml,mu,t,e⟩:=orig n q p deg pp pq tag yq req rough B₂ irr mon fd base large o
  exact ⟨dp,ml,mu,t,e.trans b.1⟩

theorem own (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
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
    ν (fun Q a xs=>(Z Q a xs/d-bias M Q)^2)≤ε:=by
  obtain ⟨η,hη,sc⟩:=scales j ε ep
  filter_upwards [sc,PhysicalLateOwnCount.original rh grh late row ω ω0 η hη] with N b orig
  intro n p deg pp tag req rough B₂ irr mon fd base large env o M d ν Z
  obtain ⟨dp,t,e⟩:=orig n p deg pp tag req rough B₂ irr mon fd base large env o
  exact ⟨dp,t,e.trans b.2⟩

end PhysicalLateAuxiliaryActual
#print axioms PhysicalLateAuxiliaryActual.marked
#print axioms PhysicalLateAuxiliaryActual.own
