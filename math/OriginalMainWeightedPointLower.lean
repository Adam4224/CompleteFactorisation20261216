module

public import OriginalMainWeightedScalarLower
public import CompleteBandScalarInjection

@[expose] public section

/-! Astra 6.2. The complete original finite weighted scalar marginal. -/
noncomputable section
namespace OriginalMainWeightedPointLower
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainOrdinaryWindows OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open OriginalMainLocalCount OriginalSignedRootTape FifthChildAlgebra OriginalMainScalarObservation
open GaussianContent ScalarConditioned GaussianFibres
open scoped Topology Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem finiteOfCore (δ : ℝ) (δp : 0<δ) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    ∀Q (hQ : Q∈fieldPrimes (M N)) r (hr : r∈offsets (M N)),∀s : ZMod q,∀hs : admissible q Q r s,
    ∀(f : FieldIncidences.Form (n+2)),∀v : ℕ×ℕ,
    ∀hv : v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    let vd : FifthChildAlgebra.PointData q (y N) (M N) (internalWidth N e) Q r s v := by
      with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) (internalWidth N e) Q r s hQ hr v hv
    letI : Fact q.Prime := ⟨pr⟩
    ∀q2 : 2<q,
    let R := FifthChildAnyModulus.scalarRoot f q2 hs vd
    let σ := ShortScorePhysicalWidth.sigma N
    let S := FifthSourceIdealPair.scalarWidth n v σ
    let T := FifthSourceIdealPair.dividedWidth R S
    let h := (R.h.natAbs:ℝ)
    let c := FifthSourceIdealPair.center R
    ∀(d : ℝ) (F : ℕ→ℝ), exp (-H N)≤d → (∀i,0≤F i ∧ F i≤1) →
    let J := GaussianSlice.window T h R.x₀ c 4
    δ*d*(T/h)≤∑i∈J,F (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs →
    scalarConstant δ*d≤finiteMean N.size σ (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun x => F (FifthChildPointCase.value q Q r f v x)) := by
  let α := scalarConstant δ
  have αp : 0<α := div_pos (mul_pos (exp_pos _) δp) (by norm_num)
  filter_upwards [OriginalMainNearTape.transfer,
    FifthChildRootLaw.width,FifthChildAlgebra.actualRanges,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (max 1 (-log α))] with
    N tape wide ranges coeff big late
  intro n e q deg elo ehi pr _qL qU Q hQ r hr s hs f v hv vd q2 R σ S T h c d F dL range J count
  letI : Fact q.Prime := ⟨pr⟩
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vd.below
  have Vb : v.2≤parentV N :=
    (denominatorLe vd.denominator).trans ((widthRange elo ehi).2.trans ranges.widthHigh)
  have t0 : 0≤(v.1:ℝ) := Nat.cast_nonneg _
  have tt : (v.1:ℝ)≤v.2 := Nat.cast_le.mpr vd.below.le
  have vb' : 0<(v.2:ℝ) := Nat.cast_pos.mpr vb
  have jr : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  have nSmall : n+2≤N.size := by
    rw [deg]
    exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have sp : (1:ℝ)≤σ := Nat.one_le_cast.mpr coeff.2.2.1
  have fit := FifthOwnProxyLaw.kernelFactor jr nSmall t0 tt vb' (FifthOwnProxyLaw.sigmaBound Vb jr)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have Sσ : (σ:ℝ)≤S := le_mul_of_one_le_right (zero_le_one.trans sp)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := _) (Nat.one_le_cast.mpr vb))
      (FifthHighEndpoint.rowLower (by omega) _))
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have hp : 0<h := Nat.cast_pos.mpr (Int.natAbs_pos.mpr R.hn)
  have sh : T/h=S/(q:ℝ) := by
    have qR : R.q=(q:ℤ) := rfl
    change (S*(R.h.natAbs:ℝ)/(R.q:ℝ))/h=S/q
    rw [qR,Int.cast_natCast]
    change S*h/(q:ℝ)/h=S/q
    field_simp [hp.ne',qp.ne'] <;> ring
  have large : 2≤T/h := by
    rw [sh]
    exact (wide q pr.pos qY).1.trans (div_le_div_of_nonneg_right Sσ qp.le)
  have flat : thetaError (T/h)≤1/2 :=
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) large).trans GaussianContent.flatTwo
  have ideal := OriginalMainScalarObservation.idealAt sp f q2 hs vd fit.1 fit.2 F range J flat
    (fun i hi => (GaussianSlice.windowIff hp _).mp hi)
  let G := fun x => F (FifthChildPointCase.value q Q r f v x)
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let I := FibreWeights.conditioned (CoefficientLaw.raw σ) id E G
  have Th : 0<T/h := (by norm_num : (0:ℝ)<2).trans_le large
  have rate : 2*α*d≤I := by
    have z0 := (exp_pos (-(16*Real.pi))).le
    have n0 : 0≤4*(T/h) := mul_nonneg (by norm_num) Th.le
    have p := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left count z0) n0
    have eq : (exp (-(16*Real.pi))*(δ*d*(T/h)))/(4*(T/h))=2*α*d := by
      dsimp only [α,scalarConstant]
      have Tp : 0<T := by have z := (lt_div_iff₀ hp).mp Th; simpa only [zero_mul] using z
      field_simp [Tp.ne',hp.ne']
      ring
    rw [eq] at p
    have pIdeal : exp (-(16*Real.pi))*(∑i∈J,F (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs)/(4*(T/h))≤I := by
      with_reducible exact ideal
    exact p.trans pIdeal
  have debt : (exp (-H N))^2≤α*exp (-H N) := by
    rw [pow_two,←exp_add,←exp_log αp,←exp_add,exp_le_exp]
    linarith only [(le_max_left _ _).trans late,(le_max_right _ _).trans late]
  have transfer := tape n q Q r deg q2 qY f s hs G (fun x => by
    have z := range (FifthChildPointCase.value q Q r f v x)
    exact (abs_of_nonneg z.1).le.trans z.2)
  have bound := (abs_le.mp transfer.2.2).1
  change -((exp (-H N))^2)≤finiteMean N.size σ E G-I at bound
  have pay := debt.trans (mul_le_mul_of_nonneg_left dL αp.le)
  change α*d≤finiteMean N.size σ E G
  linarith only [bound,rate,pay]

theorem originalAt (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := OriginalMainRootedResidual.printedTheta N e
    ∀o : OriginalMainCalibration.Mode e (next N e θ) ω ω0,∀A : BaseFamily N n, ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    ∀v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    let f := fieldForm A Q r
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X := ShortScorePhysicalWidth.outer N q h v.2 ((v.1:ℝ)/v.2)
    let d := PhysicalPointTest.ref o.ask ⌊X⌋₊ h
    let σ := ShortScorePhysicalWidth.sigma N
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    OriginalMainScalarObservation.scalarConstant (1/512)*d≤
      finiteMean N.size σ E
        (fun x => (PhysicalPointTest.test o.ask).read (FifthChildPointCase.value q Q r f v x)) := by
  filter_upwards [OriginalMainWeightedScalarLower.dividedRows rh grh,finiteOfCore (1/512) (by norm_num),
    OriginalMainRootedResidual.printedStep,OriginalMainRootedResidual.widthHeight,
    OriginalMainRootedResidual.actualCenter,OriginalMainCalibration.outerReference rh grh ω ω0,
    OriginalMainPhysicalVolume.integerSize,timeTop.eventually_ge_atTop 1,
    MainInternalRational.baseTop.eventually_ge_atTop 3,InputDegreeScale.sizeTop.eventually_ge_atTop 2]
    with N rows lower step heights centers density hN geometry base3 size
  intro n e q deg elo ehi pr qL qE rough θ o A Q hQ r hr s hs v hv f h X d σ E
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let t := (v.1:ℝ)/v.2
  let B := A Q hQ r hr
  let T := X/(8*(N.size:ℝ)^11)
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qL)
  have vd : PointData q (y N) (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
  let R := FifthChildAnyModulus.scalarRoot f q2 hs vd
  let c := FifthSourceIdealPair.center R
  let G := (PhysicalPointTest.test o.ask).read
  have ⟨rq,rh,rf,_,_⟩ := OriginalMainScalarObservation.actual f q2 hs vd
  change R.q=(q:ℤ) at rq
  change R.h.natAbs=h at rh
  change R.F=FieldIncidences.evaluation f v at rf
  have s0 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr ((by decide : 1≤2).trans size)
  have Tc : FifthSourceIdealPair.dividedWidth R (FifthSourceIdealPair.scalarWidth n v σ)=T := by
    dsimp only [FifthSourceIdealPair.dividedWidth,FifthSourceIdealPair.scalarWidth,T]
    rw [rq,rh,Int.cast_natCast]
    dsimp only [X,ShortScorePhysicalWidth.outer]
    rw [←deg,show n+2-1=n+1 by omega]
    field_simp [(zero_lt_one.trans_le s0).ne',(Nat.cast_pos.mpr pr.pos : (0:ℝ)<q).ne']
    ring
  have fB : f=B.form := fieldForm_at A hQ hr
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vd).ne'
  have roughF : IsCoprime R.F R.h := by
    change IsCoprime (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v)
    have fb : baseForm 2 f=baseForm 2 B.form := congrArg (baseForm 2) fB
    have parity := FifthSourceUnit.binaryParity f v vd.primitive (by omega) (fb.symm ▸ B.binary)
      (fb.symm ▸ B.monic) (fb.symm ▸ B.degree)
    exact FifthChildPointCase.roughUnit (heights e elo ehi) hQ s vd f rough
      (by rw [fB];exact B.evaluation) parity
  have rtUnit := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit R roughF)
  change R.x₀.natAbs.gcd R.h.natAbs=1 at rtUnit
  rw [rh,Nat.gcd_comm] at rtUnit
  have cent : |c|≤X/2 := by
    change |(R.F:ℝ)/(R.q:ℝ)|≤X/2
    rw [rq,rf,Int.cast_natCast,fB]
    exact centers n q (y N) Q r V B.c B.b s v deg pr.pos hQ hr vd B.anchor B.digits B.bits
  obtain ⟨θp,θU,ne,_⟩ := step e elo ehi
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
  have bU := denominatorLe vd.denominator
  have t1' : t≤1 := t1.trans (by norm_num)
  have hV := stepBound vd
  have dL : exp (-H N)≤d := by
    have h0 : 0≤H N := zero_le_one.trans geometry
    exact (exp_le_exp.mpr (by linarith only [h0])).trans (density e q h v.2 θ t o elo ehi θp θU ne pr.pos qE hp hV
      (hN e h 1 θ elo ehi θp θU ne hp hV (by decide) (by change 1≤2*V^2; have vpos : 0<V := ((Nat.zero_le _).trans_lt vd.below).trans_le bU; have p : 0<V^2 := Nat.pow_pos vpos; omega)).1 bL bU t0 t1').2.1
  have core : (1/512:ℝ)*d*(T/h)≤∑i∈GaussianSlice.window T h R.x₀ c 4,
      G (PhysicalCentralRows.physical R.x₀ h i).natAbs := by
    have row (p : ℕ) (pp : 0<p) (pU : p≤2^e) (w : ℤ) (unit : IsCoprime w (h:ℤ)) :
        (1/512:ℝ)*FixedContentBand.dens (next N e θ) ⌊X⌋₊ p*((T/(p:ℝ))/h)≤
          ∑i∈GaussianSlice.window (T/(p:ℝ)) h w (c/p) 4,
          ScalarPopulations.ordinary (2^next N e θ) (PhysicalCentralRows.physical w h i).natAbs := by
      let cp := c/(p:ℝ)
      let ap := PhysicalCentralRows.residue (reflect cp*w) h
      have reflectS : reflect cp=1 ∨ reflect cp= -1 := by unfold reflect;split;exact Or.inl rfl;exact Or.inr rfl
      have cop : h.Coprime w.natAbs := by
        have a := Int.isCoprime_iff_gcd_eq_one.mp unit
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm] at a
        exact a
      have apUnit : ap.Coprime h := by
        have k := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0) cop rfl (reflect cp) reflectS
        exact (by simpa only [mul_zero,sub_zero,Nat.mul_one,ap] using k : h.Coprime ap).symm
      have pp' : 0<(p:ℝ) := Nat.cast_pos.mpr pp
      have center : |cp|≤(X/(p:ℝ))/2 := by
        dsimp only [cp];rw [abs_div,abs_of_pos pp']
        exact (div_le_div_of_nonneg_right cent pp'.le).trans_eq (by ring)
      have z := rows e q h v.2 p θ t cp ap elo ehi θp θU ne pr.pos qE hp hV apUnit bL bU t0 t1' pp pU center
      let u := log ((⌊X⌋₊:ℝ)/p)/logCut N e θ
      let k := ⌈u⌉₊
      let Tc := (X/(p:ℝ))/(8*(N.size:ℝ)^11)
      let len := PhysicalCentralRows.length ((N.size:ℝ)*(smallWidth N.size k*Tc))
      have Teq : Tc=T/(p:ℝ) := by dsimp only [Tc,T];ring
      let dp := FixedContentBand.dens (next N e θ) ⌊X⌋₊ p
      have d0 : 0≤dp := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [←Teq]
      exact lowerFromRows w h k len hp cp Tc dp _ (fun m =>
        (PhysicalSignedPhase.Test.unit (.ordinary (y:=2^next N e θ)) m).1)
        z.1 d0 z.2.2.1 z.2.1 z.2.2.2
    have unitR : IsCoprime R.x₀ (h:ℤ) := by
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      change R.x₀.natAbs.gcd h=1
      exact (Nat.gcd_comm _ _).trans rtUnit
    cases o with
    | ordinary =>
      simpa [G,d,OriginalMainCalibration.Mode.ask,PhysicalPointTest.ref,PhysicalPointTest.test,PhysicalSignedPhase.Test.read]
        using row 1 (by decide) (Nat.pow_pos (by decide)) R.x₀ unitR
    | octave P wt lo hi wp =>
      have prime (p : ℕ) (pj : p∈CompleteBandMoment.band P) : p.Prime := (mem_filter.mp pj).2
      have nonneg (p : ℕ) (pj : p∈CompleteBandMoment.band P) : 0≤wt p := ω0.le.trans (wp p pj).1
      have cnt := CompleteBandScalarInjection.completeCore wt nonneg h (2^next N e θ) R.x₀ T c (1/512)
        (FixedContentBand.dens (next N e θ) ⌊X⌋₊) prime hp (by
          intro p pj w a hold
          have b := (mem_filter.mp pj).1
          obtain ⟨l,m,one⟩ := unitR
          have unit : IsCoprime w (h:ℤ) := ⟨l*p,m-l*a,by linear_combination one+l*hold⟩
          exact row p (prime p b).pos ((mem_Ioc.mp (mem_filter.mp b).1).2.trans hi) w unit)
      exact (show (1/512:ℝ)*_*(T/h)≤_ by rw [mul_right_comm];exact cnt)
  have scalar := lower n e q deg elo ehi pr qL qE Q hQ r hr s hs f v hv q2 d G dL
    (fun m => PhysicalSignedPhase.Test.unit _ m)
  apply scalar
  change _≤∑i∈GaussianSlice.window _ _ R.x₀ c 4,G (PhysicalCentralRows.physical R.x₀ _ i).natAbs
  rw [Tc,rh]
  exact core

end OriginalMainWeightedPointLower
#print axioms OriginalMainWeightedPointLower.originalAt
