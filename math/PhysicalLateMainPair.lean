module

public import PhysicalLateMainMargins
public import PhysicalLateMainLaw
public import AuxiliaryOriginalPair

@[expose] public section

/-! Astra 6.2. Both actual sites at the moving main scale, with their shared affine root and the hypotheses for all angular regimes. -/
noncomputable section
namespace PhysicalLateMainPair
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation (rootScale workScale fieldHeight)
open PhysicalLateMainSourceBounds (profile)
open NativeLateMainSchedule
open NativeLateMainGeometry (childExponent sourceExponent)
open NativeLateMainDenominator (outer pointRadius)
open FifthChildAlgebra BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open OriginalUniformSignedScales (levelY)
open FifthChildPairAtSearch (strip)
open FifthIncomingPublic (BaseFamily)
open MainRoutedSchedule (Bands centre)
open scoped Classical Topology BigOperators
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

structure Site (k N n q Q r : ℕ) (i : Fin 5) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (T : GaussianMarginals.Axis) (K : ℝ) (h : ℤ) (x : ℤ) (a b : ℤ) : Prop where
  cop : h.natAbs.Coprime x.natAbs
  bLow : (sourceWidth k N i:ℝ)/2≤(b:ℝ)
  hLow : (fieldHeight N:ℝ)*(sourceWidth k N i:ℝ)/8≤h.natAbs
  hHigh : h.natAbs≤fieldHeight N*sourceWidth k N i
  left : 0≤(a:ℝ)/b
  right : (a:ℝ)/b≤11/12
  radius : 8*(N.size:ℝ)^11*T.width=pointRadius k N q Q r v
  center : |T.center|≤8*(N.size:ℝ)^11*T.width/2
  charge : ∀P : ℕ,0<P → P≤sourceCeiling k N i →
    (workScale N+rootScale N*levelY (childExponent k N i))/10≤
    15*log (8*(N.size:ℝ)^11*T.width)-33*log ((h.natAbs:ℝ)*K)-15*log (P:ℝ)

theorem ready {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (n q y Q r : ℕ), n+2=mainDegree N →
    PhysicalLateMainLaw.Kind k N q → q≤childCeiling k N i →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight N) B₂) (s : ZMod q),(q=1 ∨ admissible q Q r s) →
    ∀v w : ℕ×ℕ,PointData q y (fieldHeight N) (sourceWidth k N i) Q r s v →
    PointData q y (fieldHeight N) (sourceWidth k N i) Q r s w → v≠w →
    let f:=base.form Q r
    ∃(g : Geometry) (root : Root g n) (A : Input g n root),
      let j:=PhysicalPairOmission.zeroTag g n root
      let K:=MainInternalSpectralPair.price g n root
      (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
      g.σ=(sigma k N:ℝ) ∧ g.width=(sourceWidth k N i:ℝ) ∧ root.q=(q:ℤ) ∧
      A.F=FieldIncidences.evaluation f v ∧ A.F'=FieldIncidences.evaluation f w ∧
      A.h=FifthSourceUnit.step Q r v ∧ A.h'=FifthSourceUnit.step Q r w ∧
      Site k N n q Q r i f v (X g n root A j) K A.h A.x g.a g.b ∧
      Site k N n q Q r i f w (Y g n root A j) K A.h' A.y g.A g.B:=by
  filter_upwards [PhysicalLateMainSourceBounds.center late,PhysicalLateMainMargins.spectrum late,
    PhysicalLateMainGaussian.smoothing late,NativeLateMainRootTape.legalRoot late,actualGuards late] with N center paid flat roots guards
  intro i n q y Q r deg kind qc hQ hr rough B₂ irr mon bd base s adm v w pv pw ne f
  let V:=sourceWidth k N i
  let M:=fieldHeight N
  have domain:=PhysicalLateMainLaw.primeOrOne kind (fun p=>(roots p).1)
  have qp : 0<q:=domain.elim (fun h=>h ▸ (by decide)) (fun z=>z.1.pos)
  obtain ⟨g,root,A,l,l',draw,wide,rq,ev,ew,hv,hw,_,kp,ku⟩:=
    PhysicalPointPair.simultaneous s f pv pw ne domain adm (flat i).1 (flat i).2.2
  let j:=PhysicalPairOmission.zeroTag g n root
  let K:=MainInternalSpectralPair.price g n root
  have av : g.a=(v.1:ℤ) :=congrArg Prod.fst l
  have bv : g.b=(v.2:ℤ) :=congrArg Prod.snd l
  have aw : g.A=(w.1:ℤ) :=congrArg Prod.fst l'
  have bw : g.B=(w.2:ℤ) :=congrArg Prod.snd l'
  have qq : root.q.natAbs=q:=by rw [rq];rfl
  have xR : 8*(N.size:ℝ)^11*(X g n root A j).width=pointRadius k N q Q r v:=by
    have h:=(PhysicalPairedVolume.leftAxisRadius (profile k i) N n g root A j deg draw).1.symm
    simpa only [pointRadius,outer,PhysicalPairedVolume.extent,profile,qq,hv,bv,av,Int.cast_natCast,Int.natAbs_natCast] using! h
  have yR : 8*(N.size:ℝ)^11*(Y g n root A j).width=pointRadius k N q Q r w:=by
    have h:=(PhysicalPairedVolume.rightAxisRadius (profile k i) N n g root A j deg draw).1.symm
    simpa only [pointRadius,outer,PhysicalPairedVolume.extent,profile,qq,hw,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using! h
  have bnd:=guards i (centre N i) (mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩)
  obtain ⟨anchor,digits,bits,fa,binary⟩:=base.valid Q hQ r hr
  have raw (z : ℕ×ℕ) (hz : PointData q y M V Q r s z) :
      IsCoprime (FieldIncidences.evaluation f z) (FifthSourceIdealPair.multiplier Q r z):=
    FifthChildPointCase.roughUnit bnd.widthPrime hQ s hz f rough fa (FifthSourceUnit.binaryParity f z hz.primitive (by omega)
      (binary ▸ irr) (binary ▸ mon) (binary ▸ bd))
  have ux:=FifthSourceUnit.dividedUnit A.base₁ (show IsCoprime A.F A.h by rw [ev,hv];exact (raw v pv).neg_right)
  have uy:=FifthSourceUnit.dividedUnit A.base₂ (show IsCoprime A.F' A.h' by rw [ew,hw];exact (raw w pw).neg_right)
  have axis (z : ℕ×ℕ) (hz : PointData q y M V Q r s z) :=
    center n q y Q r V (base.c Q r) (base.e Q r) s z deg qp hQ hr hz (deg ▸ anchor) (deg ▸ digits) bits
  have cost (z : ℕ×ℕ) (hz : PointData q y M V Q r s z) (P : ℕ) (pp : 0<P) (pu : P≤sourceCeiling k N i) :=
    paid i q (FifthSourceUnit.step Q r z).natAbs z.2 P ((z.1:ℝ)/z.2) K qp qc
      (Int.natAbs_pos.mpr (stepPositive hz).ne') (stepBound hz) (strip hz).1 (denominatorLe hz.denominator)
      (strip hz).2.1 ((strip hz).2.2.trans (by norm_num)) pp pu kp ku
  refine ⟨g,root,A,l,l',draw,wide,rq,ev,ew,hv,hw,?_,?_⟩
  · refine ⟨ux,?_,hv ▸ AuxiliaryOriginalPair.stepLower pv,hv ▸ stepBound pv,?_,?_,xR,?_,?_⟩
    · simpa only [bv,Int.cast_natCast] using (strip pv).1
    · simpa only [av,bv,Int.cast_natCast] using (strip pv).2.1
    · simpa only [av,bv,Int.cast_natCast] using (strip pv).2.2
    · rw [xR];change |(A.F:ℝ)/root.q|≤_;rw [rq,ev,Int.cast_natCast];exact axis v pv
    · intro P pp pu;rw [xR,hv];exact cost v pv P pp pu
  · refine ⟨uy,?_,hw ▸ AuxiliaryOriginalPair.stepLower pw,hw ▸ stepBound pw,?_,?_,yR,?_,?_⟩
    · simpa only [bw,Int.cast_natCast] using (strip pw).1
    · simpa only [aw,bw,Int.cast_natCast] using (strip pw).2.1
    · simpa only [aw,bw,Int.cast_natCast] using (strip pw).2.2
    · rw [yR];change |(A.F':ℝ)/root.q|≤_;rw [rq,ew,Int.cast_natCast];exact axis w pw
    · intro P pp pu;rw [yR,hw];exact cost w pw P pp pu
end PhysicalLateMainPair
#print axioms PhysicalLateMainPair.ready
