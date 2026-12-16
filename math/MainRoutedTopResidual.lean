module

public import MainRoutedTopRootRead
public import MainRoutedTopOwn
public import FifthChildFieldCount

@[expose] public section

/-! Astra 6.2. Conditional signed square for the two upper source
windows, on the same completed coefficient tape as the incidence. -/
noncomputable section
namespace MainRoutedTopResidual
open Real Filter Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation MainRoutedSchedule MainRoutedRational FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData)
open MainRoutedEarlyResidual (ordinaryValue)
open FifthChildPairAtSearch (radius)
open FifthChildPointCase (value)
open OriginalSignedRootTape OriginalUniformBandMix
open scoped BigOperators Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def residual {n : ℕ} (N q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) :=
  FifthRetainedPair.residual N (FifthSourceUnit.step Q r v).natAbs (radius N q Q r v) 1 (value q Q r f v x)

def nearPrice (N : ℕ) : ℝ := 4*(12*(N.size:ℝ)^30760+1)+(2*(D N)^(193:ℝ))^2

private theorem productBound {y z v w a : ℝ} (ap : 0≤a)
    (h : 0≤y ∧ 0≤y-v ∧ y-v≤a) (k : 0≤z ∧ 0≤z-w ∧ z-w≤a) :
    v*w≤y*z+a^2 := by
  have m:=mul_le_mul h.2.2 k.2.2 k.2.1 ap
  nlinarith only [m,mul_nonneg h.1 k.2.1,mul_nonneg k.1 h.2.1]

private theorem closeMean {d j σ : ℕ} (R : Set (Fin d→ℤ)) (jp : 0<j) (sp : 0<σ)
    (ep : 0<finiteMass j σ R) (Y Z F G : (Fin d→ℤ)→ℝ) (a b : ℝ) (ap : 0≤a)
    (left : ∀x,0≤Y x ∧ 0≤Y x-F x ∧ Y x-F x≤a)
    (right : ∀x,0≤Z x ∧ 0≤Z x-G x ∧ Z x-G x≤a)
    (prior : finiteMean j σ R (fun x=>Y x*Z x)≤b) :
    finiteMean j σ R (fun x=>F x*G x)≤b+a^2 := by
  have z:=rootMeanMono sp jp R ep.le (f:=fun x=>F x*G x)
    (g:=fun x=>Y x*Z x+a^2) (fun x=>productBound ap (left x) (right x))
  rw [OriginalMainProxyMoment.rootMeanAdd,rootMeanConst R ep] at z
  exact z.trans (add_le_add_left prior _)

private theorem closePrice (K a c : ℝ) : 4*(K*c^2)+(a*c)^2=(4*K+a^2)*c^2 := by ring

set_option maxHeartbeats 22000000 in
theorem conditional (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (b n : ℕ), route j=0 → Bands N j b → n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀qv : Incoming N,∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
        (Q : ℕ),Q∈fieldPrimes (M N) → ∀r∈offsets (M N),∀s : ZMod qv.val,admissible qv.val Q r s →
      let S := sourcePoints qv.val (y N) (M N) (V N) (lowEdge b) Q r s
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (base.form Q r) s
      let F := residual N qv.val Q r (base.form Q r)
      let σ := ShortScorePhysicalWidth.sigma N
      let c := incomingDensity N qv.val
      0<finiteMass N.size σ R ∧ (qv.val:ℝ)*finiteMass N.size σ R≤3 ∧
      finiteMean N.size σ R (fun x=>(∑v∈S,F v x)^2)≤
        (S.card:ℝ)+nearPrice N*c^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+
        exp (-(76*ShortDescent.rate N))*c^2*(S.card:ℝ)^2 := by
  filter_upwards [MainRoutedTopEnergy.markedPair rh grh, MainRoutedTopMarked.actual rh grh 1 zero_lt_one,
    MainRoutedTopProxy.physical rh,MainRoutedMarked.actualRootLikelihood,MainRoutedTopOwn.topGeometry,
    MainRoutedTopNormalization.actual rh,MainRoutedRational.actualGuards,MainRoutedSchedule.actualBands,
    FifthIncomingAllPrimes.incomingRootGuard,FifthSourcePositiveRows.sourcePointDensityNear rh 1 zero_lt_one,
    IntegerInputScales.geometry] with N pair signed proxy root tops norm guards windows primes density geom
  intro j b n top band deg rough qv G mon irr gd base large sp Q hQ r hr s hs S R F σ c
  let q:=qv.val
  letI : Fact q.Prime := ⟨(incomingData qv).1⟩
  let P:=lowEdge b
  let f:=base.form Q r
  let Y:=ordinaryValue N j q Q r f
  let a:=2*(D N)^(193:ℝ)
  let K:=12*(N.size:ℝ)^30760+1
  have ap : 0≤a:=mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have kp : 0≤K:=by dsimp only [K];positivity
  have g:=guards j b band
  obtain ⟨Veq,yeq⟩:=tops j top
  have qY:= (incomingData qv).2.2
  have qp:= (incomingData qv).1.pos
  have q2:= (primes qv).1
  have ⟨_,yp,_,qV,_,_,cp,_⟩:=norm j b q top band qp qY
  have mass:=root j n q Q r deg q2 (yeq.symm ▸ qY) f s hs
  have ep : 0<finiteMass N.size σ R := (one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le mass.1
  have jp : 0<N.size:=by omega
  have c0 : 0≤c:=cp.le
  have vx : q≤V N:=qV.trans (Nat.div_le_self _ _)
  have ydef (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) :
      Y v x=FifthRetainedPair.ordinary N (value q Q r f v x) := by
    change ScalarPopulations.ordinary (childCeiling N j) _=ScalarPopulations.ordinary (childY N) _
    rw [yeq]
  have bounded (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
      0≤Y v x ∧ 0≤Y v x-F v x ∧ Y v x-F v x≤a*c := by
    rw [ydef]
    exact ⟨((PhysicalSignedPhase.Test.ordinary (y:=childY N)).unit _).1,
      proxy q P Q r (y N) s qp vx yp hQ hr v hv (value q Q r f v x)⟩
  have diag (v : ℕ×ℕ) (_hv : v∈S) : finiteMean N.size σ R (fun x=>F v x*F v x)≤1 := by
    apply (rootMeanMono sp jp R ep.le (g:=fun _=>1) (fun x=>?_)).trans_eq (rootMeanConst R ep 1)
    rw [←pow_two,←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (FifthRetainedPair.rangeUnit _ _ _ _ _) 2).trans_eq (one_pow 2)
  have near (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (angle : FifthChildSlopeGrid.close (mesh N) v w) :
      finiteMean N.size σ R (fun x=>F v x*F w x)≤nearPrice N*c^2 := by
    have prior:=pair j b n top band deg rough qv G mon irr gd base large sp Q hQ r hr s hs v hv w hw angle.1
    have step:=MainRoutedTopRootRead.conditionalPair j f s v w yp hQ hr hs hv hw large sp
      (K*c^2) (mul_nonneg kp (sq_nonneg _)) mass.1 (by rw [yeq];exact prior)
    have price:=closeMean R jp sp ep (Y v) (Y w) (F v) (F w) (a*c) (4*(K*c^2))
      (mul_nonneg ap c0) (bounded v hv) (bounded w hw) step
    exact price.trans_eq (closePrice K a c)
  have vm : V N≤3*M N/4:=by rw [show V N=sourceWidth N j from Veq.symm];exact g.widthPrime
  have win:=windows j b band
  have b1 : 1≤b:=by
    by_contra! h
    have z:b=0:=by omega
    have lower:=win.routeLow
    rw [z] at lower
    simp only [Nat.zero_sub,pow_zero] at lower
    exact (not_lt.mpr (Nat.succ_le_of_lt (Nat.pow_pos (by decide) : 0<childCeiling N j))) lower
  have cap : 2*P≤2^topBits N:=by
    change 2*2^(b-1)≤_
    rw [mul_comm,←pow_succ,Nat.sub_add_cancel b1]
    simpa only [sourceCeiling,top,levelBits] using win.routeUpper
  have offered:=base.valid Q hQ r hr
  obtain ⟨anchor,digits,bits,ev,binary⟩:=offered
  change baseForm 2 f=G at binary
  have far (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w)
      (angle : 1/(mesh N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      finiteMean N.size σ R (fun x=>F v x*F w x)≤exp (-(76*ShortDescent.rate N))*c^2 := by
    have result:=signed n q P (y N) Q r (base.c Q r) (base.e Q r) deg q2 qY vm yp hQ hr
      (fun l hl h=>rough l hl (h.trans cap)) (by rw [←deg];exact anchor) (by rw [←deg];exact digits)
      bits ev (binary.symm ▸ irr) (binary.symm ▸ mon) (binary.symm ▸ gd) s hs v w hv hw ne angle
    let H:=fun x=>F v x*F w x
    have same : FifthChildRootLaw.conditionalMean N n Q r q f s H=finiteMean N.size σ R H :=
      FifthChildFieldCount.expectationEq _ _ _
    change |FifthChildRootLaw.conditionalMean N n Q r q f s H|≤_ at result
    rw [same] at result
    have vl:=density q P Q r (y N) s qp vx hQ hr v hv
    have wl:=density q P Q r (y N) s qp vx hQ hr w hw
    have m:=mul_le_mul vl.2.2 wl.2.2 ((mul_nonneg (exp_pos _).le wl.1.le).trans wl.2.1) c0
    change _≤c*c at m
    exact (le_abs_self _).trans (result.trans ((mul_le_mul_of_nonneg_right m (exp_pos _).le).trans_eq
      (show c*c*exp (-(76*ShortDescent.rate N))=exp (-(76*ShortDescent.rate N))*c^2 by ring)))
  have sum:=OriginalMainWeightedAggregate.conditionalSquare N.size σ (mesh N) R S F 1
    (nearPrice N*c^2) (exp (-(76*ShortDescent.rate N))*c^2) (mul_nonneg (exp_pos _).le (sq_nonneg _)) diag near far
  exact ⟨ep,mass.2,by simpa only [one_mul] using sum⟩
end MainRoutedTopResidual
#print axioms MainRoutedTopResidual.conditional
