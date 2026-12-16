module

public import NativeMainTopIncomingTail
public import NativeMainTopProxyEnergy
public import NativeMainTopShiftAccurate
public import NativeRoutedDenominatorEnergy
public import NativeRoutedRelativeEnergy
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The original relative second moment of the physical count
on the top two printed main incoming windows. -/
noncomputable section
namespace NativeMainTopIncomingEnergy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational NativeMainTopIncomingCount
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRoutedTail (center discrepancy)
open NativeMainTopDenominator (weight cap lowerWeight weightPos)
open NativeMainTopIncomingProxy (points siteSum proxySum)
open FifthOwnRationalPopulation (mesh)
open FifthIncomingPublic (markedMean originalSampler)
open private markedAdd markedScale from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxHeartbeats 18000000
set_option maxRecDepth 22000

local instance {N : ℕ} (q : Incoming N) : NeZero q.val :=
  ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩

def energyPrice (N : ℕ) (ε : ℝ) : ℝ := 4*((D N)^(-7*B N)+312*(ε^2+(D N)^(-7*B N))+
  156*ε^2+12/(mesh N:ℝ)^2)

theorem energy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀q : Incoming N,∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let m := sourceReference q.val (y N) (M N) (V N) (lowEdge s)
      let b := cap N q.val
      let c := scale N q.val (lowEdge s)
      markedMean (originalSampler N large sp) (M N) A.form
        (fun Q r (t : ZMod q.val) xs=>
          (NativeMainEarlyIncomingCount.count N j s q.val Q r t (A.form Q r) xs-c*primeBias (M N) Q)^2)≤
      energyPrice N ε*(m*b)^2 := by
  filter_upwards [NativeMainTopShiftAccurate.original rh ε εp,NativeRoutedDenominatorEnergy.original rh grh,
    NativeMainTopDenominator.calibrate rh,NativeMainTopProxyEnergy.original rh grh ε εp,
    MainRoutedTopOriginalSquare.integrated rh grh,MainRoutedTopOriginalPrice.prices rh,
    NativeMainTopIncomingProxy.stretched 1 zero_lt_one,NativeRoutedMomentTools.rationalEnergy rh grh,
    MainRoutedTopOwn.topGeometry,actualGuards,IntegerInputScales.geometry]
    with N gshape gp weights prox signed price stretch rat routes guard geo
  intro j s n top band deg rough incoming G mon irr dg A large sp m b c
  let q := incoming.val
  letI : Fact q.Prime := ⟨(incomingData incoming).1⟩
  let F := lowEdge s
  let f := A.form
  let u := originalSampler N large sp
  let w := weight N q
  let R := fun Q r (t : ZMod q) xs=>signedSum N q F Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let P := fun Q r (t : ZMod q) xs=>proxySum N q F Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)-siteSum N q F Q r t
  let H := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>siteSum N q F Q r t-rationalSum N q F Q r t
  let W := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>rationalSum N q F Q r t-c*primeBias (M N) Q
  let total := fun Q r (t : ZMod q) xs=>NativeMainEarlyIncomingCount.count N j s q Q r t (f Q r) xs-c*primeBias (M N) Q
  let η := (D N)^(-7*B N)
  let J := (mesh N:ℝ)
  have gg := guard j s band
  have b0 : 0<b := (weights incoming).1
  obtain ⟨width,cut⟩ := routes j top
  have qY : q≤childCeiling N j := cut.symm ▸ (incomingData incoming).2.2
  have sw (z : ℕ) (hz : z∈childDenominators (sourceWidth N j)) : lowerWeight≤w z ∧ |w z|≤1 := by
    rw [width] at hz
    exact ((weights incoming).2 z hz).2.2
  have geom : markedMean u (M N) f (fun Q r t xs=>(H Q r t xs)^2)≤156*ε^2*(m*b)^2 := by
    have a := gp j s n band deg incoming qY w
      (fun z hz=>⟨weightPos.le.trans (sw z hz).1,(le_abs_self _).trans (sw z hz).2⟩)
      b ε b0.le εp.le (siteSum N q F) (fun Q hQ r hr t=>by
        change |siteSum N q F Q r t-b*NativeWeightedRationalPoints.weighted
          (sourcePoints q (y N) (M N) (sourceWidth N j) F Q r t) w|≤ε*(b*NativeWeightedRationalPoints.weighted
            (sourcePoints q (y N) (M N) (sourceWidth N j) F Q r t) w)
        rw [width]
        exact gshape incoming F Q r t hQ hr) f large sp
    rw [width] at a
    exact a
  have proxy : markedMean u (M N) f (fun Q r t xs=>(P Q r t xs)^2)≤312*(ε^2+η)*(m*b)^2 :=
    prox j s n top band deg incoming G A large sp
  have residual : markedMean u (M N) f (fun Q r t xs=>(R Q r t xs)^2)≤η*(m*b)^2 := by
    have h := (signed j s n top band deg rough incoming G mon irr dg A large sp).trans (price j s top band incoming)
    have z : exp (-(69*ShortDescent.rate N))≤η := by simpa only [one_mul] using stretch
    have r0 : 0≤ShortDescent.rate N := rpow_nonneg (zero_le_one.trans geo.1) _
    have zz : exp (-(70*ShortDescent.rate N))≤exp (-(69*ShortDescent.rate N)) :=
      exp_le_exp.mpr (by linarith only [r0])
    exact h.trans (mul_le_mul_of_nonneg_right (zz.trans z) (sq_nonneg (m*b)))
  have grid : markedMean u (M N) f (fun Q r t xs=>(W Q r t xs)^2)≤(12/J^2)*(m*b)^2 := by
    let d := discrepancy q (y N) (M N) (V N) F w
    have eq : (fun Q r t xs=>(W Q r t xs)^2)=(fun Q r t (_ : List (Option ℤ))=>b^2*(d Q r t)^2) := by
      funext Q r t _xs
      change (b*NativeWeightedRationalPoints.weighted (points N q F Q r t) w-
        (b*center q (y N) (M N) (V N) F w)*primeBias (M N) Q)^2=
        b^2*(NativeWeightedRationalPoints.weighted (points N q F Q r t) w-
          center q (y N) (M N) (V N) F w*primeBias (M N) Q)^2
      ring
    rw [eq,markedScale]
    have r := rat j s n band deg incoming qY w (fun z hz=>(sw z hz).2) f large sp
    rw [width] at r
    exact (mul_le_mul_of_nonneg_left r (sq_nonneg b)).trans_eq (by ring)
  have split := MainRoutedEarlyExcess.orderedCompleteLength u (M N) f
      (fun Q r t xs=>(total Q r t xs)^2)
      (fun Q r t xs=>4*((R Q r t xs)^2+(P Q r t xs)^2+(H Q r t xs)^2+(W Q r t xs)^2))
    (fun Q hQ r hr t xs len hit=>by
      have eq : total Q r t xs=R Q r t xs+P Q r t xs+H Q r t xs+W Q r t xs := by
        dsimp only [total,R,P,H,W]
        rw [countOnMark j s t (f Q r) xs len hit gg.tagAboveSmooth hQ hr width cut]
        ring
      change (total Q r t xs)^2≤4*((R Q r t xs)^2+(P Q r t xs)^2+(H Q r t xs)^2+(W Q r t xs)^2)
      rw [eq]
      exact NativeRoutedMomentTools.squares4 _ _ _ _)
  rw [markedScale,markedAdd,markedAdd,markedAdd] at split
  exact split.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add residual proxy) geom) grid) (by norm_num)).trans_eq
      (by dsimp only [energyPrice,η,J];ring))

theorem normalized (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀q : Incoming N,∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let f := A.form
      let u := originalSampler N large sp
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      let c := scale N q.val (lowEdge s)
      0<c ∧ (1:ℝ)/8≤mass ∧
      markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>
        (NativeMainEarlyIncomingCount.count N j s q.val Q r t (f Q r) xs-c*primeBias (M N) Q)^2)/(mass*c^2)≤ε := by
  let k := ε*lowerWeight^2
  have kp : 0<k := mul_pos εp (sq_pos_of_pos weightPos)
  let δ := min 1 (k/60000)
  have δp : 0<δ := lt_min one_pos (div_pos kp (by norm_num))
  have pp : 1872*δ^2≤k/16 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (k/60000)) δp.le
    have z := min_le_right (1:ℝ) (k/60000)
    change δ≤k/60000 at z
    change δ*δ≤1*δ at h
    nlinarith only [h,z,kp]
  filter_upwards [energy rh grh δ δp,NativeMainTopIncomingCount.positivity rh,NativeRoutedMarkMass.lower rh grh,
    NativeRoutedRelativeEnergy.common,NativeRoutedRelativeEnergy.small 1300 (k/16) (div_pos kp (by norm_num)),IntegerInputScales.geometry]
    with N energy lower massBound common small geo
  intro j s n top band deg rough q G mon irr gd A large sp f u mass c
  have massLo : 1/8≤mass := massBound n deg q f large sp
  obtain ⟨m0,ref⟩ := lower j s top band q
  have c0 : 0<c := (mul_pos weightPos m0).trans_le ref
  let z := (D N)^(-(1/2:ℝ))
  have reserve : energyPrice N δ≤k/8 := by
    have z0 : 0≤z := rpow_nonneg (zero_le_one.trans geo.1) _
    have v : 12/(mesh N:ℝ)^2≤12*z :=
      (show 12/(mesh N:ℝ)^2=12*(1/(mesh N:ℝ)^2) by ring).le.trans
        (mul_le_mul_of_nonneg_left common.2 (by norm_num))
    dsimp only [energyPrice]
    linarith only [common.1,pp,small,v,z0]
  have e := (energy j s n top band deg rough q G mon irr gd A large sp).trans
    (mul_le_mul_of_nonneg_right reserve (sq_nonneg _))
  exact ⟨c0,massLo,NativeRoutedRelativeEnergy.certified m0 weightPos c0 εp.le massLo ref e⟩

end NativeMainTopIncomingEnergy
