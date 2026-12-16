module

public import LateInternalProfile
public import LateInternalSpectrum
public import PhysicalLateMainPair

@[expose] public section

/-! Astra 6.2. The actual simultaneous affine root, native coefficients,
unit scalars and physical pair margins for any varying internal box. -/
noncomputable section
namespace LateInternalGaussian
open Filter Real IntegerInputScales FifthWindowCase NativeLateMainSchedule LateInternalProfile
open LateInternalGeometry
open scoped Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem smoothing {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
      1≤(sigma k N:ℝ) ∧ (N.size:ℝ)≤(sigma k N:ℝ)/(sqrt 6*(width k N e:ℝ)^2) ∧
      GaussianFibres.thetaError ((sigma k N:ℝ)/(sqrt 6*(width k N e:ℝ)^2))<1 := by
  filter_upwards [PhysicalLateMainGaussian.smoothing late,reserveReady late] with N flat ready
  intro e fit
  have le : width k N e≤sourceWidth k N (4:Fin 5) :=
    widthMonotone k N (fit.2.trans ready.2.2.2.2.1)
  have vl : (width k N e:ℝ)≤(sourceWidth k N (4:Fin 5):ℝ) := Nat.cast_le.mpr le
  have vp : 0<(width k N e:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le vl 2) (sqrt_nonneg (6:ℝ))
  have small : 0<(sigma k N:ℝ)/(sqrt 6*(sourceWidth k N (4:Fin 5):ℝ)^2) :=
    div_pos (zero_lt_one.trans_le (flat 4).1)
      (mul_pos (sqrt_pos.mpr (by norm_num)) (pow_pos (vp.trans_le vl) 2))
  have h := div_le_div_of_nonneg_left (zero_le_one.trans (flat 4).1)
    (mul_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<6)) (pow_pos vp 2)) sq
  exact ⟨(flat 4).1,(flat 4).2.1.trans h,((GaussianFibres.thetaErrorAntitone small h).trans_lt (flat 4).2.2)⟩
end LateInternalGaussian

namespace LateInternalPair
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation (rootScale workScale fieldHeight)
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile
open NativeLateMainDenominator (outer pointRadius)
open FifthHighBoxes (E)
open FifthChildAlgebra BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open OriginalUniformSignedScales (levelY)
open FifthChildPairAtSearch (strip)
open FifthIncomingPublic (BaseFamily)
open scoped Classical Topology BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

structure Site (k N n q Q r e : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (T : GaussianMarginals.Axis) (K : ℝ) (h : ℤ) (x : ℤ) (a b : ℤ) : Prop where
  cop : h.natAbs.Coprime x.natAbs
  bLow : (width k N e:ℝ)/2≤(b:ℝ)
  hLow : (fieldHeight N:ℝ)*(width k N e:ℝ)/8≤h.natAbs
  hHigh : h.natAbs≤fieldHeight N*width k N e
  left : 0≤(a:ℝ)/b
  right : (a:ℝ)/b≤11/12
  radius : 8*(N.size:ℝ)^11*T.width=pointRadius k N q Q r v
  center : |T.center|≤8*(N.size:ℝ)^11*T.width/2
  charge : ∀P : ℕ,0<P → P≤2^e →
    (workScale N+rootScale N*levelY (cut k N e))/10≤
    15*log (8*(N.size:ℝ)^11*T.width)-33*log ((h.natAbs:ℝ)*K)-15*log (P:ℝ)

theorem ready {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(e n q y Q r : ℕ), n+2=mainDegree N →
    eligible k N e → PhysicalLateMainLaw.Kind k N q → q≤2^e →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight N) B₂) (s : ZMod q),(q=1 ∨ admissible q Q r s) →
    ∀v w : ℕ×ℕ,PointData q y (fieldHeight N) (width k N e) Q r s v →
    PointData q y (fieldHeight N) (width k N e) Q r s w → v≠w →
    let f:=base.form Q r
    ∃(g : Geometry) (root : Root g n) (A : Input g n root),
      let j:=PhysicalPairOmission.zeroTag g n root
      let K:=MainInternalSpectralPair.price g n root
      (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
      g.σ=(sigma k N:ℝ) ∧ g.width=(width k N e:ℝ) ∧ root.q=(q:ℤ) ∧
      A.F=FieldIncidences.evaluation f v ∧ A.F'=FieldIncidences.evaluation f w ∧
      A.h=FifthSourceUnit.step Q r v ∧ A.h'=FifthSourceUnit.step Q r w ∧
      Site k N n q Q r e f v (X g n root A j) K A.h A.x g.a g.b ∧
      Site k N n q Q r e f w (Y g n root A j) K A.h' A.y g.A g.B:=by
  filter_upwards [PhysicalLateMainSourceBounds.center late,LateInternalSpectrum.margin late,
    LateInternalGaussian.smoothing late,NativeLateMainRootTape.legalRoot late,LateInternalProfile.actual late] with N center paid flat roots guards
  intro e n q y Q r deg eligible kind qc hQ hr rough B₂ irr mon bd base s adm v w pv pw ne f
  let V:=width k N e
  let M:=fieldHeight N
  have domain:=PhysicalLateMainLaw.primeOrOne kind (fun p=>(roots p).1)
  have qp : 0<q:=domain.elim (fun h=>h ▸ (by decide)) (fun z=>z.1.pos)
  obtain ⟨g,root,A,l,l',draw,wide,rq,ev,ew,hv,hw,_,kp,ku⟩:=
    PhysicalPointPair.simultaneous s f pv pw ne domain adm (flat e eligible).1 (flat e eligible).2.2
  let j:=PhysicalPairOmission.zeroTag g n root
  let K:=MainInternalSpectralPair.price g n root
  have av : g.a=(v.1:ℤ) :=congrArg Prod.fst l
  have bv : g.b=(v.2:ℤ) :=congrArg Prod.snd l
  have aw : g.A=(w.1:ℤ) :=congrArg Prod.fst l'
  have bw : g.B=(w.2:ℤ) :=congrArg Prod.snd l'
  have qP : levelY (cut k N e)=E (cut k N e) := yEq _
  have qq : root.q.natAbs=q:=by rw [rq];rfl
  have xR : 8*(N.size:ℝ)^11*(X g n root A j).width=pointRadius k N q Q r v:=by
    have h:=(PhysicalPairedVolume.leftAxisRadius (profile k (fun _=>e)) N n g root A j deg draw).1.symm
    simpa only [pointRadius,outer,PhysicalPairedVolume.extent,profile,qq,hv,bv,av,Int.cast_natCast,Int.natAbs_natCast] using! h
  have yR : 8*(N.size:ℝ)^11*(Y g n root A j).width=pointRadius k N q Q r w:=by
    have h:=(PhysicalPairedVolume.rightAxisRadius (profile k (fun _=>e)) N n g root A j deg draw).1.symm
    simpa only [pointRadius,outer,PhysicalPairedVolume.extent,profile,qq,hw,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using! h
  have bnd := guards e eligible
  obtain ⟨anchor,digits,bits,fa,binary⟩:=base.valid Q hQ r hr
  have raw (z : ℕ×ℕ) (hz : PointData q y M V Q r s z) :
      IsCoprime (FieldIncidences.evaluation f z) (FifthSourceIdealPair.multiplier Q r z):=
    FifthChildPointCase.roughUnit bnd.2.2.2.2.2.2.2 hQ s hz f rough fa (FifthSourceUnit.binaryParity f z hz.primitive (by omega)
      (binary ▸ irr) (binary ▸ mon) (binary ▸ bd))
  have ux:=FifthSourceUnit.dividedUnit A.base₁ (show IsCoprime A.F A.h by rw [ev,hv];exact (raw v pv).neg_right)
  have uy:=FifthSourceUnit.dividedUnit A.base₂ (show IsCoprime A.F' A.h' by rw [ew,hw];exact (raw w pw).neg_right)
  have axis (z : ℕ×ℕ) (hz : PointData q y M V Q r s z) :=
    center n q y Q r V (base.c Q r) (base.e Q r) s z deg qp hQ hr hz (deg ▸ anchor) (deg ▸ digits) bits
  have cost (z : ℕ×ℕ) (hz : PointData q y M V Q r s z) (P : ℕ) (pp : 0<P) (pu : P≤2^e) :=
    paid e q (FifthSourceUnit.step Q r z).natAbs z.2 P ((z.1:ℝ)/z.2) K eligible.1 eligible.2 bnd.1 qp qc
      (Int.natAbs_pos.mpr (stepPositive hz).ne') (stepBound hz) (strip hz).1 (denominatorLe hz.denominator)
      (strip hz).2.1 ((strip hz).2.2.trans (by norm_num)) pp pu kp ku
  refine ⟨g,root,A,l,l',draw,wide,rq,ev,ew,hv,hw,?_,?_⟩
  · refine ⟨ux,?_,hv ▸ AuxiliaryOriginalPair.stepLower pv,hv ▸ stepBound pv,?_,?_,xR,?_,?_⟩
    · simpa only [bv,Int.cast_natCast] using (strip pv).1
    · simpa only [av,bv,Int.cast_natCast] using (strip pv).2.1
    · simpa only [av,bv,Int.cast_natCast] using (strip pv).2.2
    · rw [xR];change |(A.F:ℝ)/root.q|≤_;rw [rq,ev,Int.cast_natCast];exact axis v pv
    · intro P pp pu;rw [xR,hv,qP];exact cost v pv P pp pu
  · refine ⟨uy,?_,hw ▸ AuxiliaryOriginalPair.stepLower pw,hw ▸ stepBound pw,?_,?_,yR,?_,?_⟩
    · simpa only [bw,Int.cast_natCast] using (strip pw).1
    · simpa only [aw,bw,Int.cast_natCast] using (strip pw).2.1
    · simpa only [aw,bw,Int.cast_natCast] using (strip pw).2.2
    · rw [yR];change |(A.F':ℝ)/root.q|≤_;rw [rq,ew,Int.cast_natCast];exact axis w pw
    · intro P pp pu;rw [yR,hw,qP];exact cost w pw P pp pu

end LateInternalPair
#print axioms LateInternalPair.ready
