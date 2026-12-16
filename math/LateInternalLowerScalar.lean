module

public import LateInternalLowerWindows
public import PhysicalLateMainSourceBounds
public import NativeLateMainScalarBad
public import AuxiliaryPrintedNativeMoments
public import NativeLateMainProjection
import all AuxiliaryPrintedNativeMoments
import all NativeLateMainScalarBad

@[expose] public section

/-! Astra 6.2. The raw finite one-point lower mean at actual late
main internal widths, on both ordinary and complete-band algebraic requests. -/
noncomputable section
namespace LateInternalLowerScalar
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase FifthChildAlgebra
open OriginalMainCalibration OriginalUniformSignedScales OriginalUniformCellGeometry ActualFieldDegree
open PhysicalPointTest SignedPhysicalScore PhysicalGeometricCells FixedContentBand
open FifthOwnRationalPopulation (fieldHeight rootScale workScale scaleTop timeTop)
open NativeLateMainSchedule NativeLateMainIncoming
open LateInternalGeometry LateInternalProfile
open NativeLateMainDenominator (pointRadius outer)
open PhysicalLateMainLaw (Kind ideal finite)

open GaussianContent ScalarConditioned GaussianFibres
open OriginalMainOrdinaryWindows
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open private scalarObservation from NativeLateMainScalarBad
open private scalarCoreLower stripPrices from AuxiliaryPrintedNativeMoments
open scoped Classical BigOperators Topology
set_option maxRecDepth 24000
set_option maxHeartbeats 13000000
set_option linter.hashCommand false

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ} (late : 15≤ idx)
    (e₀ : ℕ→ℕ) (eligibleAt : ∀ᶠ N in atTop,eligible idx N (e₀ N))
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q y Q r : ℕ),n+2=mainDegree N → Kind idx N q → q≤2^(e₀ N) →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) → Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) B₂)
      (o : Mode (e₀ N) (cut idx N (e₀ N)) ω ω0),
    ∀s : ZMod q,(q=1 ∨ admissible q Q r s) → ∀v : ℕ×ℕ,PointData q y (fieldHeight N) (width idx N (e₀ N)) Q r s v →
    let δ := ref o.ask ⌊pointRadius idx N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs
    exp (-(966/1000:ℝ)*H N)≤δ ∧ lowerConstant*δ≤finite (Q:=Q) (a:=r) N (sigma idx N) (base.form Q r) s
      (fun x=>(test o.ask).read (FifthChildPointCase.value q Q r (base.form Q r) v x)) := by
  filter_upwards [LateInternalLowerWindows.rows rh grh late,PhysicalLateMainSourceBounds.center late,
    (LateInternalCalibration.actual rh grh late e₀ eligibleAt).bandFloor 0 ω le_rfl ω0,
    stripPrices,LateInternalSpectrum.margin late,LateInternalProfile.actual late,
    LateInternalProfile.integers late,PhysicalLateMainGaussian.smoothing late,NativeLateMainRootTape.legalRoot late,
    eligibleAt,reserveReady late,PhysicalLateMainLaw.original late,FifthOwnSeparated.coefficientPrices,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    timeTop.eventually_ge_atTop (max 1 (-log lowerConstant)),geometry] with
    N rows centers density price spec scales ints smooth roots eligibleAt recent transfer coeff big Hbig geo
  intro n q y Q r deg kind qY rough hQ hr B₂ mon irr bd base o s adm v vv δ
  have own := scales (e₀ N) eligibleAt
  let f := base.form Q r
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := pointRadius idx N q Q r v
  have H0 : 0≤H N := zero_le_one.trans ((le_max_left _ _).trans Hbig)
  let M := fieldHeight N
  let V := width idx N (e₀ N)
  let σ := sigma idx N
  let τ := (v.1:ℝ)/v.2
  let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let T := X/(8*(N.size:ℝ)^11)
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have hL : (M:ℝ)*(V:ℝ)/8≤h := AuxiliaryOriginalPair.stepLower vv
  have hV : h≤M*V := stepBound vv
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have t1' : τ≤1 := t1.trans (by norm_num)
  have bU := denominatorLe vv.denominator
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vv.below
  have qKind := PhysicalLateMainLaw.primeOrOne kind (fun p=>(roots p).1)
  have qp : 0<q := qKind.elim (fun e=>e ▸ Nat.one_pos) (fun z=>z.1.pos)
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have P1 : 1≤(2:ℕ)^(e₀ N) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have K1 : (1:ℝ)≤8*(V:ℝ)^2 := by
    have z : (1:ℝ)≤(V:ℝ)^2 := one_le_pow₀ (n := _) (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)))
    linarith only [z]
  have hN : h≤N := (ints (e₀ N) eligibleAt h 1 1 hp hV (by decide)
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))) (by decide) P1).1
  have spectral := spec (e₀ N) q h v.2 1 τ 1 eligibleAt.1 eligibleAt.2 own.1 qp qY hp hV bL bU t0 t1' (by decide) P1 zero_lt_one K1
  rw [←LateInternalProfile.yEq] at spectral
  change (workScale N+rootScale N*levelY (cut idx N (e₀ N)))/10≤
    15*log X-33*log ((h:ℝ)*1)-15*log ((1:ℕ):ℝ) at spectral
  simp only [Nat.cast_one,log_one,mul_zero,sub_zero,mul_one] at spectral
  have Y0 : 0≤levelY (cut idx N (e₀ N)) := (mul_nonneg (by norm_num) H0).trans own.2.2.1
  have ay : 0≤rootScale N*levelY (cut idx N (e₀ N)) :=
    mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) Y0
  have lh := log_nonneg (Nat.one_le_cast.mpr hp)
  have spread : workScale N/150≤log X-log (h:ℝ) := by linarith only [spectral,ay,lh]
  have j0 : 0<N.size := (by decide : 0<2000).trans_le big
  have jr : 0<(N.size:ℝ) := Nat.cast_pos.mpr j0
  have sp : 1≤(σ:ℝ) := (smooth 4).1
  have Sr : 0<S := by
    dsimp only [S,FifthSourceIdealPair.scalarWidth]
    exact mul_pos (zero_lt_one.trans_le sp) (mul_pos (pow_pos (Nat.cast_pos.mpr vb) _)
      (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have Xeq : X=8*(N.size:ℝ)^11*(S*(h:ℝ)/q) := by
    dsimp only [X,pointRadius,outer,S,FifthSourceIdealPair.scalarWidth,σ]
    rw [←deg,show n+2-1=n+1 by omega]
    ring
  have Xp : 0<X := Xeq ▸ mul_pos (mul_pos (by norm_num) (pow_pos jr _))
    (div_pos (mul_pos Sr (Nat.cast_pos.mpr hp)) qr)
  have Teq : T=S*(h:ℝ)/q := by
    dsimp only [T]
    rw [Xeq]
    field_simp [jr.ne'] <;> ring
  obtain ⟨Tp,Th,_,_⟩ := price h X hp hN Xp spread
  have nSmall : n+2≤N.size := by
    rw [deg]
    exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have noiseRoom : ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2≤(σ:ℝ) := by
    have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have wtop : (V:ℝ)≤(sourceWidth idx N (4:Fin 5):ℝ) := Nat.cast_le.mpr
      (widthMonotone idx N (eligibleAt.2.trans recent.2.2.2.2.1))
    have wd := div_le_div_of_nonneg_left (Nat.cast_nonneg (sigma idx N) : (0:ℝ)≤sigma idx N)
      (mul_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<6)) (sq_pos_of_pos v0))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0.le wtop 2) (sqrt_nonneg 6))
    have d := (le_div_iff₀ (mul_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<6)) (sq_pos_of_pos v0))).mp ((smooth 4).2.1.trans wd)
    linarith only [d,show ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2=(N.size:ℝ)*(sqrt 6*(V:ℝ)^2) by ring]
  have bnoise : (v.2:ℝ)≤(σ:ℝ)/(2*N.size) := by
    have Vp : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have hroot : (2:ℝ)≤sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have vbound : (v.2:ℝ)≤(V:ℝ)^2 := (Nat.cast_le.mpr bU).trans (le_self_pow₀ Vp (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jr)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right vbound (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot jr.le) (by positivity)
      _ ≤ _ := noiseRoom
  have fit := FifthOwnProxyLaw.kernelFactor (show 2000≤(N.size:ℝ) by exact_mod_cast big)
    nSmall (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) (Nat.cast_pos.mpr vb) bnoise
  have flat := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) Th).trans GaussianContent.flatTwo
  obtain ⟨R₀,rq,rh₀,rf,equality⟩ := scalarObservation (σ:ℝ) f s vv qKind adm
  have rH : R₀.h.natAbs=h := by
    change _=(FifthSourceUnit.step Q r v).natAbs
    rw [rh₀,FifthSourceUnit.step,Int.natAbs_neg]
  have divWidth : FifthSourceIdealPair.dividedWidth R₀ S=T := by
    unfold FifthSourceIdealPair.dividedWidth
    rw [rH,rq,Int.cast_natCast,Teq]
  let c := FifthSourceIdealPair.center R₀
  let G := (test o.ask).read
  have range (m : ℕ) : 0≤G m ∧ G m≤1 := (test o.ask).unit m
  obtain ⟨anchor,digits,bits,eval,poly⟩ := base.valid Q hQ r hr
  change FifthWindowCase.baseForm 2 f=B₂ at poly
  have roughF : IsCoprime R₀.F R₀.h := by
    rw [rf,rh₀]
    exact (FifthChildPointCase.roughUnit own.2.2.2.2.2.2.2 hQ s vv f rough eval
      (FifthSourceUnit.binaryParity f v vv.primitive (by omega)
        (by rw [poly];exact irr) (by rw [poly];exact mon) (by rw [poly];exact bd)))
  have unitR : IsCoprime R₀.x₀ (h:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    have z := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit R₀ roughF)
    change R₀.x₀.natAbs.gcd R₀.h.natAbs=1 at z
    change R₀.x₀.natAbs.gcd h=1
    exact rH ▸ z
  have cent : |c|≤X/2 := by
    change |(R₀.F:ℝ)/(R₀.q:ℝ)|≤X/2
    rw [rq,rf,Int.cast_natCast]
    change |(FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) v:ℝ)/q|≤X/2
    exact centers n q y Q r V (base.c Q r) (base.e Q r) s v deg qp hQ hr vv (deg ▸ anchor) (deg ▸ digits) bits
  have dL : exp (-(966/1000:ℝ)*H N)≤δ :=
    (density q h v.2 τ X o qp qY hp hL hV bL bU t0 t1'
      (by simpa only [rpow_zero,mul_one] using! (div_le_self Xp.le (by norm_num : (1:ℝ)≤2))) le_rfl).2
  have core : (1/512:ℝ)*δ*(T/h)≤∑i∈GaussianSlice.window T h R₀.x₀ c 4,
      G (PhysicalCentralRows.physical R₀.x₀ h i).natAbs := by
    have rowAt (P : ℕ) (Pp : 0<P) (PU : P≤2^(e₀ N)) (w : ℤ) (unit : IsCoprime w (h:ℤ)) :
        (1/512:ℝ)*FixedContentBand.dens (cut idx N (e₀ N)) ⌊X⌋₊ P*((T/(P:ℝ))/h)≤
          ∑i∈GaussianSlice.window (T/(P:ℝ)) h w (c/P) 4,
          ScalarPopulations.ordinary (2^cut idx N (e₀ N)) (PhysicalCentralRows.physical w h i).natAbs := by
      let cp := c/(P:ℝ)
      let ap := PhysicalCentralRows.residue (reflect cp*w) h
      have reflectS : reflect cp=1 ∨ reflect cp= -1 := by unfold reflect;split;exact Or.inl rfl;exact Or.inr rfl
      have cop : h.Coprime w.natAbs := by
        have z := Int.isCoprime_iff_gcd_eq_one.mp unit
        simpa [Nat.Coprime,Nat.gcd_comm] using! z
      have apUnit : ap.Coprime h := by
        have z := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0) cop rfl (reflect cp) reflectS
        exact (by simpa only [mul_zero,sub_zero,Nat.mul_one,ap] using z : h.Coprime ap).symm
      have Pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
      have center : |cp|≤(X/(P:ℝ))/2 := by
        dsimp only [cp];rw [abs_div,abs_of_pos Pr]
        exact (div_le_div_of_nonneg_right cent Pr.le).trans_eq (by ring)
      have z := rows (e₀ N) q h v.2 P τ eligibleAt qp qY hp hV bL bU t0 t1' Pp PU cp ap apUnit center
      let u := log ((⌊X⌋₊:ℝ)/P)/levelY (cut idx N (e₀ N))
      let k := ⌈u⌉₊
      let Tc := (X/(P:ℝ))/(8*(N.size:ℝ)^11)
      let len := PhysicalCentralRows.length ((N.size:ℝ)*(smallWidth N.size k*Tc))
      have Teq' : Tc=T/(P:ℝ) := by dsimp only [Tc,T];ring
      let dp := FixedContentBand.dens (cut idx N (e₀ N)) ⌊X⌋₊ P
      have d0 : 0≤dp := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [←Teq']
      exact lowerFromRows w h k len hp cp Tc dp _ (fun m =>
        (PhysicalSignedPhase.Test.unit (.ordinary (y:=2^cut idx N (e₀ N))) m).1)
        z.1 d0 z.2.2.1 z.2.1 z.2.2.2
    cases o with
    | ordinary =>
      simpa [G,δ,Mode.ask,PhysicalPointTest.ref,PhysicalPointTest.test,PhysicalSignedPhase.Test.read]
        using rowAt 1 (by decide) (Nat.pow_pos (by decide)) R₀.x₀ unitR
    | octave P wt lo hi wp =>
      have prime (j : ℕ) (hj : j∈CompleteBandMoment.band P) : j.Prime := (mem_filter.mp hj).2
      have nonneg (j : ℕ) (hj : j∈CompleteBandMoment.band P) : 0≤wt j := ω0.le.trans (wp j hj).1
      have cnt := CompleteBandScalarInjection.completeCore wt nonneg h (2^cut idx N (e₀ N)) R₀.x₀ T c (1/512)
        (FixedContentBand.dens (cut idx N (e₀ N)) ⌊X⌋₊) prime hp (by
          intro j hj w a hold
          have b := (mem_filter.mp hj).1
          obtain ⟨l,m,one⟩ := unitR
          have unit : IsCoprime w (h:ℤ) := ⟨l*j,m-l*a,by linear_combination one+l*hold⟩
          exact rowAt j (prime j b).pos ((mem_Ioc.mp (mem_filter.mp b).1).2.trans hi) w unit)
      exact (show (1/512:ℝ) * _ * (T/h)≤_ by rw [mul_right_comm];exact cnt)
  let J := GaussianSlice.window T h R₀.x₀ c 4
  have raw := scalarCoreLower R₀ sp vb vv.primitive fit.1 fit.2 G range
  dsimp only at raw
  rw [divWidth,rH] at raw
  have idealLower : exp (-(16*Real.pi))*(∑i∈J,G (PhysicalCentralRows.physical R₀.x₀ h i).natAbs)/(4*(T/h))≤
      ideal (Q:=Q) (a:=r) (σ:ℝ) f s (fun x=>G (FifthChildPointCase.value q Q r f v x)) := by
    rw [equality G]
    exact raw Tp flat
  have rate : 2*lowerConstant*δ≤ ideal (Q:=Q) (a:=r) (σ:ℝ) f s (fun x=>G (FifthChildPointCase.value q Q r f v x)) := by
    have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left core (exp_pos (-(16*Real.pi))).le)
      (mul_nonneg (by norm_num : (0:ℝ)≤4) (div_nonneg Tp.le (Nat.cast_nonneg h)))
    have eq : exp (-(16*Real.pi))*((1/512:ℝ)*δ*(T/h))/(4*(T/h))=2*lowerConstant*δ := by
      unfold lowerConstant OriginalMainScalarObservation.scalarConstant
      have t0 : 0<T := Tp
      field_simp [t0.ne',(Nat.cast_pos.mpr hp : (0:ℝ)<h).ne'] <;> ring
    rw [eq] at z
    exact z.trans idealLower
  have tape := transfer n q Q r deg kind f s adm (fun x=>G (FifthChildPointCase.value q Q r f v x))
    (fun _=>by rw [abs_of_nonneg (range _).1];exact (range _).2)
  have B0 : 0≤IntegerInputScales.B N := pow_nonneg (by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)]) 3
  have pow1 := rpow_le_one_of_one_le_of_nonpos geo.1 (show -8*IntegerInputScales.B N≤0 by linarith only [B0])
  have err := mul_le_of_le_one_right (sq_nonneg (exp (-H N))) pow1
  have debt : (exp (-H N))^2≤lowerConstant*exp (-H N) := by
    rw [pow_two,←exp_add,←exp_log lowerConstant_pos,←exp_add,exp_le_exp]
    linarith only [(le_max_right _ _).trans Hbig]
  have dH := (exp_le_exp.mpr (by linarith only [H0] : -H N≤ -(966/1000:ℝ)*H N)).trans dL
  have pay := debt.trans (mul_le_mul_of_nonneg_left dH lowerConstant_pos.le)
  have fin := (abs_le.mp (tape.trans err)).1
  refine ⟨dL,?_⟩
  change lowerConstant*δ≤_
  linarith only [rate,fin,pay]

end LateInternalLowerScalar
set_option linter.hashCommand false in
#print axioms LateInternalLowerScalar.actual
