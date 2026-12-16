module

public import PhysicalLateMainAssembly
public import PhysicalLateMainPrices
public import PhysicalLateMainResidual

@[expose] public section

/-! Astra 6.2. Complete guarded incoming octaves on the five main sources of each late schedule. -/
noncomputable section
namespace PhysicalLateMainComplete
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape NativeLateMainProjection
open FifthIncomingPublic (markedMean BaseFamily)
open NativeWeightedPooledCentre (primeBias)
open PhysicalLateMainObservation (observed remainder)
open PhysicalLateMainAssembly (Word nonunit)
open PhysicalLateCountArithmetic (exceeds)
open NativeLateMainProxyAll (proxySum)
open OriginalMainProxyConcentration (error)
open MainPrivateGenusLimit (Rough)
open PhysicalAcceptedMoments (accept)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Rough N → ∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let c:=scale k N i s q.val
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N i s Q r t (base.form Q r) xs
      let ν:=markedMean (originalSampler k N large) (M N) base.form (q:=q.val)
      let mass:=ν (fun _ _ _ _=>1)
      0<c ∧ (1:ℝ)/8≤mass ∧
      ν (fun Q r t xs=>(Z Q r t xs-c*primeBias (M N) Q)^2)/(mass*c^2)≤ε ∧
      ν (fun Q r t xs=>exceeds (c/20) (Z Q r t xs-c*primeBias (M N) Q))≤
        PhysicalLateMainPrices.tailPrice*(D N)^(-7*B N) := by
  have signed:=(eventually_all_finset (univ : Finset (Fin 5))).mpr
    (fun i _=>PhysicalLateMainResidual.original late rh grh i)
  filter_upwards [signed,NativeLateMainProspective.normalizedEnergy late rh grh (ε/6) (div_pos ep (by norm_num)),
    NativeLateMainProxyAll.original late rh grh,PhysicalLateMainDensityTail.original late rh grh,
    PhysicalLateMainAssembly.denominator late rh,PhysicalLateMainAssembly.tagRange late,
    scaleBound late rh grh,actualGuards late,PhysicalLateMainPrices.budget ε ep,geometry] with
      N signed dens proxy exactTail badQ tagBound scaleBound guard fee geo
  intro rough i s hs q qc n deg B₂ irr mon bd base large c Z ν mass
  letI : Fact q.val.Prime:=⟨(incomingData q).1⟩
  let η:=(D N)^(-7*B N)
  let V:=sourceWidth k N i
  let P:=lowEdge s
  let b:=NativeLateMainDenominator.cap k N i q.val
  let m:=sourceReference q.val (y N) (M N) V P
  let S : Word q.val:=fun Q r t _=>densitySum k N i s q.val Q r t
  let U : Word q.val:=fun Q r t xs=>proxySum k N i s q.val Q r t (base.form Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let T : Word q.val:=fun Q r t xs=>remainder k N i s Q r t (base.form Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  obtain ⟨m0,b0,c0,lower⟩:=scaleBound i s hs q qc
  have nonneg : 0≤η:=rpow_nonneg (zero_le_one.trans geo.1) _
  have rawT : ν (fun Q r t xs=>(T Q r t xs)^2)≤PhysicalLateMainPrices.C*η*(m*b)^2:=
    signed i (mem_univ i) s n hs deg (fun p hp le=>rough p hp (le.trans (tagBound i s hs))) q qc irr mon bd base large
  have shrunk:=PhysicalLateMainPrices.factorResidual (mul_nonneg m0.le b0.le) lower nonneg rawT
  have ⟨cp,ml,sd⟩:=dens i s hs q qc n deg large base.form
  have proxyData:=proxy i s hs n deg q qc base large
  have mark:=PhysicalLateMainAssembly.bookkeeping (N:=N) (originalSampler k N large) base.form c c0
    (primeBias (M N)) (fun Q hQ=>by
      obtain ⟨lo,hi⟩:=NativeJointRoutedBound.bias (guard i s hs).fieldLarge hQ
      exact ⟨zero_le_one.trans lo,hi⟩) Z U S T (by
      intro Q hQ r hr t xs len hit
      by_cases qu : IsUnit (Q:ZMod N)
      · change (if IsUnit (Q:ZMod N) then PhysicalLateMainObservation.potential k N i s Q r t (base.form Q r) xs else 0)=_
        rw [if_pos qu,if_pos qu]
        exact PhysicalLateMainObservation.decomposition i s (base.form Q r) t xs len hit (guard i s hs).tagAboveSmooth hQ hr
      · simp only [Z,observed,if_neg qu])
  refine ⟨cp,ml,?_⟩
  exact PhysicalLateMainPrices.costs cp ml ep mark.1 (badQ n deg q large base.form)
    proxyData.2 shrunk sd fee.1 mark.2 (exactTail i s hs q qc n deg large base.form) proxyData.1

theorem bothTails {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let c:=scale k N i s q.val
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N i s Q r t (base.form Q r) xs
      let ν:=markedMean (originalSampler k N large) (M N) base.form (q:=q.val)
      let A:=fun Q r xs=>accept (N:=N) Q r (base.form Q r) xs
      let mass:=ν (fun _ _ _ _=>1)
      let saved:=ν (fun Q r _ xs=>if A Q r xs then 1 else 0)
      let fail:=fun Q r t xs=>exceeds (c/20) (Z Q r t xs-c*primeBias (M N) Q)
      0<c ∧ ν fail/mass≤(D N)^(-6*B N) ∧
        ν (fun Q r t xs=>if A Q r xs then fail Q r t xs else 0)/saved≤(D N)^(-6*B N) := by
  filter_upwards [original late rh grh 1 zero_lt_one,NativeLateMainAccepted.restrict late rh,
    PhysicalLateMainPrices.budget 1 zero_lt_one,geometry] with N core acceptBound price geo
  intro nz odd rough i s band q qc n deg B₂ irr mon bd base large c Z ν A mass saved fail
  obtain ⟨cp,ml,_,f⟩:=core rough i s band q qc n deg irr mon bd base large
  have tail : ν fail≤PhysicalLateMainPrices.tailPrice*(D N)^(-7*B N):=f
  have pos := (by norm_num : (0:ℝ)<1/8).trans_le ml
  have pay : 16*ν fail≤(D N)^(-6*B N):= (mul_le_mul_of_nonneg_left tail (by norm_num : (0:ℝ)≤16)).trans
    ((by ring : 16*(PhysicalLateMainPrices.tailPrice*(D N)^(-7*B N))=(16*PhysicalLateMainPrices.tailPrice)*(D N)^(-7*B N)).le.trans price.2)
  have pos6:=rpow_nonneg (zero_le_one.trans geo.1) (-6*B N)
  have retained:= (acceptBound odd rough n q deg base large).2.2 fail
    (fun _ _ _ _=>by dsimp only [fail,exceeds];split <;> norm_num)
  refine ⟨cp,(div_le_iff₀ pos).mpr ?_,retained.trans pay⟩
  have a:=mul_le_mul_of_nonneg_left ml pos6
  linarith only [pay,a,pos6]
end PhysicalLateMainComplete
#print axioms PhysicalLateMainComplete.original
#print axioms PhysicalLateMainComplete.bothTails
