module

public import NativeMainTopProxyAccuracy
public import NativeMainTopIncomingProxy
public import NativeRoutedMomentTools

@[expose] public section

/-! Astra 6.2. The original upper-window proxy second moment, including
all coefficient tapes carrying the admissible root. -/
noncomputable section
namespace NativeMainTopProxyEnergy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational OriginalSignedRootTape
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeMainTopIncomingProxy (points siteSum proxySum)
open NativeMainTopProxySites (pointProxy pointBad K)
open NativeMainTopDenominator (pointDensity cap)
open OriginalMainProxyMoment (rootMeanScale rootMeanAdd)
open OriginalUniformBandMix (rootMeanSum rootMeanMono rootMeanConst)
open FifthIncomingPublic (originalSampler markedMean)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

private theorem aggregate {ι : Type*} {j σ d : ℕ} (E : Set (Fin d→ℤ)) (jp : 0<j) (sp : 0<σ)
    (ep : 0<finiteMass j σ E) (S : Finset ι) (D : ι→ℝ) (U B : ι→(Fin d→ℤ)→ℝ)
    (K ε exc : ℝ) (dens : ∀i∈S,0≤D i)
    (err : ∀i∈S,finiteMean j σ E (B i)≤exc) (bad : ∀i∈S,∀x,0≤B i x ∧ B i x≤1)
    (point : ∀i∈S,∀x,|U i x-D i|≤ε*D i+K*D i*B i x) :
    finiteMean j σ E (fun x=>((∑i∈S,U i x)-(∑i∈S,D i))^2)≤2*(ε^2+K^2*exc)*(∑i∈S,D i)^2 := by
  let a := ∑i∈S,D i
  let G := fun x=>∑i∈S,D i*B i x
  have a0 : 0≤a := sum_nonneg dens
  have Glo (x : Fin d→ℤ) : 0≤G x := sum_nonneg (fun i hi=>mul_nonneg (dens i hi) (bad i hi x).1)
  have Ghi (x : Fin d→ℤ) : G x≤a := sum_le_sum (fun i hi=>by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (bad i hi x).2 (dens i hi))
  have tri (x : Fin d→ℤ) : |(∑i∈S,U i x)-a|≤ε*a+K*G x := by
    dsimp only [a,G]
    rw [←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi=>by rw [←mul_assoc];exact point i hi x))
  have per (x : Fin d→ℤ) : ((∑i∈S,U i x)-a)^2≤2*ε^2*a^2+(2*K^2*a)*G x := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) (tri x) 2
    rw [sq_abs] at sq
    have z := mul_le_mul_of_nonneg_left (Ghi x) (Glo x)
    have p : (ε*a+K*G x)^2≤2*(ε*a)^2+2*(K*G x)^2 := by nlinarith only [sq_nonneg (ε*a-K*G x)]
    have q : 2*(ε*a)^2+2*(K*G x)^2≤2*ε^2*a^2+(2*K^2*a)*G x := by
      have t := mul_le_mul_of_nonneg_left z (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg K))
      nlinarith only [t]
    exact sq.trans (p.trans q)
  have h := rootMeanMono sp jp E ep.le per
  rw [rootMeanAdd,rootMeanConst E ep,rootMeanScale] at h
  have u : finiteMean j σ E G≤a*exc := by
    dsimp only [G,a]
    rw [rootMeanSum,sum_mul]
    exact sum_le_sum (fun i hi=>by rw [rootMeanScale];exact mul_le_mul_of_nonneg_left (err i hi) (dens i hi))
  exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left u
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) a0)) _).trans_eq (by ring))

private theorem price : ∀ᶠ N : ℕ in atTop,
    (K N+2)^2*exp (-(70*ShortDescent.rate N))≤(D N)^(-7*B N) := by
  filter_upwards [NativeMainTopIncomingProxy.stretched 16 (by norm_num),
    Dtop.eventually (TiltedLimits.logBudget 386 (by norm_num : (0:ℝ)<13/100)),geometry]
    with N stretch budget geo
  let d := D N
  have d0 := zero_lt_one.trans_le geo.1
  have a : (1:ℝ)≤d^(193:ℝ) := one_le_rpow geo.1 (by norm_num)
  have p : K N+2≤4*d^(193:ℝ) := by change 2*d^(193:ℝ)+2≤_;linarith only [a]
  have q := pow_le_pow_left₀ (by unfold K;positivity : 0≤K N+2) p 2
  rw [mul_pow,←rpow_mul_natCast d0.le] at q
  norm_num only [Nat.cast_ofNat,show (193:ℝ)*2=386 by norm_num,show (4:ℝ)^2=16 by norm_num] at q
  have rate : d^(386:ℝ)≤exp (ShortDescent.rate N) := by
    rw [rpow_def_of_pos d0,exp_le_exp]
    change 386*log d≤ShortDescent.rate N at budget
    linarith only [budget]
  have m := q.trans (mul_le_mul_of_nonneg_left rate (by norm_num : (0:ℝ)≤16))
  exact (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans (by
    rw [mul_assoc,←exp_add,show ShortDescent.rate N+ -(70*ShortDescent.rate N)= -(69*ShortDescent.rate N) by ring]
    exact stretch)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,∀G : Polynomial (ZMod 2),∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let P := lowEdge s
    let m := sourceReference q.val (y N) (M N) (V N) P
    let b := cap N q.val
    @markedMean (originalSampler N large sp) (n+2) q.val ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩ (M N) A.form
      (fun Q r (t : ZMod q.val) xs=>(proxySum N q.val P Q r t (A.form Q r) (PhysicalFiniteSampler.decode (n+2) xs)-
        siteSum N q.val P Q r t)^2)≤312*(ε^2+(D N)^(-7*B N))*(m*b)^2 := by
  filter_upwards [NativeMainTopProxyAccuracy.physical rh ε εp,NativeMainTopProxySites.physical rh,
    MainRoutedEarlyPopulation.rationalMomentsAll rh grh,FifthSourcePositiveRows.sourcePointDensityNear rh 1 zero_lt_one,
    MainRoutedTopOwn.topGeometry,firstOctaveUnderParent,IntegerInputScales.geometry,price]
    with N scalar rare moments cmp routes qWidth geo pay
  intro j s n top band deg q G A large sp P m b
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let f := A.form
  let F := fun Q r (t : ZMod q.val) (x : Fin (n+2)→ℤ)=>
    (proxySum N q.val P Q r t (f Q r) x-siteSum N q.val P Q r t)^2
  let count := fun Q r (t : ZMod q.val)=>(sourceCount q.val (y N) (M N) (V N) P Q r t:ℝ)
  let C := 2*(ε^2+(D N)^(-7*B N))*b^2
  have C0 : 0≤C := mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (rpow_nonneg (zero_le_one.trans geo.1) _))) (sq_nonneg _)
  have qp := (incomingData q).1.pos
  obtain ⟨width,cut⟩ := routes j top
  have qY : q.val≤childCeiling N j := cut.symm ▸ (incomingData q).2.2
  have qV : q.val≤V N := (incomingData q).2.2.trans (qWidth.trans (Nat.div_le_self _ _))
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have fit := NativeRoutedMomentTools.conditionalOnMarks large sp f F (fun Q r t=>C*(count Q r t)^2)
    (fun _ _ _=>mul_nonneg C0 (sq_nonneg _)) (fun Q hQ r hr t ht=>by
      obtain ⟨ep,mark,sites⟩ := rare j s n top band deg q G A Q hQ r hr t ht
      refine ⟨ep,mark,?_⟩
      let S := points N q.val P Q r t
      let d := pointDensity N q.val Q r
      let U := pointProxy N q.val Q r (f Q r)
      let bad := pointBad N q.val Q r (f Q r)
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
      have ast (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
          0<d v ∧ 0≤bad v x ∧ bad v x≤1 ∧ |U v x-d v|≤ε*d v+(K N+2)*d v*bad v x :=
        scalar j s n top band q Q hQ r hr t v hv (f Q r) x
      have dv (v : ℕ×ℕ) (hv : v∈S) : 0≤d v := (sites v hv).1.le
      have err (v : ℕ×ℕ) (hv : v∈S) : finiteMean N.size (ShortScorePhysicalWidth.sigma N) E (bad v)≤
          exp (-(70*ShortDescent.rate N)) := (sites v hv).2.1
      have ep' : 0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) E := ep
      have e := aggregate E jp sp ep' S d U bad (K N+2) ε (exp (-(70*ShortDescent.rate N))) dv err
        (fun v hv x=>⟨(ast v hv x).2.1,(ast v hv x).2.2.1⟩) (fun v hv x=>(ast v hv x).2.2.2)
      have lo : 0≤siteSum N q.val P Q r t := sum_nonneg dv
      have hi : siteSum N q.val P Q r t≤b*count Q r t := by
        have lePt (v : ℕ×ℕ) (hv : v∈S) : d v≤b := (cmp q.val P Q r (y N) t qp qV hQ hr v hv).2.2
        have H : (∑v∈S,d v)≤∑_v∈S,b := sum_le_sum lePt
        rw [sum_const,nsmul_eq_mul,mul_comm] at H
        exact H
      have first := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right pay (ε^2)) (by norm_num : (0:ℝ)≤2)) (sq_nonneg (siteSum N q.val P Q r t))
      have η0 : 0≤(D N)^(-7*B N) := rpow_nonneg (zero_le_one.trans geo.1) _
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo hi 2)
        (mul_nonneg (by norm_num : (0:ℝ)≤2) (add_nonneg (sq_nonneg ε) η0))
      exact e.trans (first.trans (z.trans_eq (by simp only [mul_pow,C];ring))))
  rw [FifthChildRationalGrid.markedScale] at fit
  have bnd := (moments j s band q qY).2.1
  rw [width] at bnd
  exact fit.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bnd C0) (by norm_num)).trans_eq
    (by dsimp only [C];ring))

end NativeMainTopProxyEnergy
