module

public import OriginalMainNearGeometry
public import Mathlib.Data.Nat.Size
public import OriginalMainRootedResidual

@[expose] public section

/-! Astra 6.2. One common finite-tape charge for a positive pair or
one of its projections on the original affine root. -/
noncomputable section
namespace OriginalMainNearTape

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalMainRootedResidual
open FifthChildAlgebra PhysicalPointTest BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open FifthChildPairAtSearch (radius strip)
open FifthChildPointCase (value roughUnit)
open FifthSourcePairCase (fixed)
open scoped Topology Classical
set_option maxRecDepth 12500
set_option maxHeartbeats 3100000

theorem transfer : ∀ᶠ N : ℕ in atTop,∀(n q Q r : ℕ) [Fact q.Prime],n+2=mainDegree N →
    2<q → q≤childY N → ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),admissible q Q r s →
    ∀(T : (Fin (n+2)→ℤ)→ℝ), (∀x,|T x|≤1) →
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let σ := ShortScorePhysicalWidth.sigma N
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    let raw := FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id R T
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |OriginalSignedRootTape.finiteMean N.size σ R T-raw|≤(exp (-H N))^2 := by
  filter_upwards [FifthChildRootLaw.width,FifthOwnSeparated.coefficientPrices,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),actualRanges,geometry,eventually_gt_atTop (0:ℕ)]
    with N width sizes error ranges geom n0
  intro n q Q r prime deg odd qY f s hs T small R σ mass μ
  have qLog : log (q:ℝ)≤W N := (log_le_log (Nat.cast_pos.mpr prime.out.pos)
    (Nat.cast_le.mpr qY)).trans (by simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using ranges.firstHigh)
  have wp : 0≤W N := by
    change 0≤slopeScale N*(slopeScale N*lam N)
    exact mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _)
      (mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (zero_le_one.trans geom.2.1))
  have id : slopeScale N*W N=log (N:ℝ) := ShortDescent.workIdentity N
    (zero_lt_one.trans_le geom.1) (zero_lt_one.trans_le geom.2.1)
  have logN : W N≤log (N:ℝ) := id ▸ le_mul_of_one_le_left wp (one_le_rpow geom.1 (by norm_num))
  have qN : q≤N := Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr prime.out.pos)
    (Nat.cast_pos.mpr n0)).mp (qLog.trans logN))
  have qj : q≤2^N.size := qN.trans (Nat.lt_size_self N).le
  have dj : n+2≤N.size := by
    rw [deg]
    exact (by omega : mainDegree N≤8*mainDegree N).trans sizes.2.1
  obtain ⟨flat,wide,_⟩ := width q prime.out.pos qY
  have wide' : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((σ:ℝ)/q)^2 := by
    rw [deg,show 1024*(mainDegree N:ℝ)+1024=1024*((mainDegree N:ℝ)+1) by ring]
    exact wide
  have law := OriginalSignedRootTape.affineRoot N.size σ sizes.1 sizes.2.2.1 dj qj odd f s hs flat wide' T small
  have ε := error q prime.out.pos qj (exp (-H N)) (by rw [neg_one_mul])
  have B0 : 0≤B N := pow_nonneg (by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)]) 3
  have pr : (D N)^(-8*B N)≤1 := rpow_le_one_of_one_le_of_nonpos geom.1 (by linarith only [B0])
  exact ⟨law.1,law.2.1,law.2.2.trans (ε.trans (mul_le_of_le_one_right (sq_nonneg _) pr))⟩

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n e q y Q r : ℕ) [Fact q.Prime] (θ : ℝ) (c b : ℕ→ℤ),
    n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    2<q → q≤2^e → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    (∀p : ℕ,p.Prime → p≤y → ¬p∣N) → FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤b j ∧ b j≤1) →
    let f := fixed n Q r c b
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y (M N) (internalWidth N e) Q r s → w∈childBox q y (M N) (internalWidth N e) Q r s →
    v≠w →
    ∀ (o o' : Mode e (next N e θ) ω ω0),
    let X := radius N q Q r v
    let X' := radius N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let d := ref o.ask ⌊X⌋₊ h
    let d' := ref o'.ask ⌊X'⌋₊ h'
    let P := (D N)^(300000:ℝ)
    let R := (N.size:ℝ)
    let U := (2*R+3)*(5*P+1)+1
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let σ := ShortScorePhysicalWidth.sigma N
    let u := fun a => (test o.ask).read (value q Q r f v a)
    let u' := fun a => (test o'.ask).read (value q Q r f w a)
    let mass := OriginalSignedRootTape.finiteMass N.size σ E
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧ exp (-H N)≤d ∧ exp (-H N)≤d' ∧
    |OriginalSignedRootTape.finiteMean N.size σ E (fun a => u a*u' a)|≤(8*(U^2+2)+1)*d*d' ∧
    |OriginalSignedRootTape.finiteMean N.size σ E u|≤(8*(U*(2*R+3)+2)+1)*d := by
  filter_upwards [OriginalMainNearGeometry.positivePair rh grh ω ω0,MainInternalSpectralPair.actual,
    actualCenter,widthHeight,transfer,geometry] with N pair lattice center widths tape geo
  intro n e q y Q r prime θ c b degree elo ehi θp θhi nextLe q2 qY hQ hr rough anchor digits bits
    f fa bin mon fd s hs v w hv hw ne o o' X X' h h' d d' P R U E σ u u' mass
  let V := internalWidth N e
  have VM := widths e elo ehi
  have vv : PointData q y (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v hv
  have ww : PointData q y (M N) V Q r s w := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr w hw
  obtain ⟨g,root,a,l,r₁,sg,gV,rq,ev,ew,h₀,h₁,_,_,_⟩ := lattice n e q y Q r θ f degree elo ehi θp nextLe q2 qY hQ hr s hs v w hv hw ne
  have av : g.a=(v.1:ℤ) := congrArg Prod.fst l
  have bv : g.b=(v.2:ℤ) := congrArg Prod.snd l
  have aw : g.A=(w.1:ℤ) := congrArg Prod.fst r₁
  have bw : g.B=(w.2:ℤ) := congrArg Prod.snd r₁
  have vx := roughUnit VM hQ s vv f rough fa (FifthSourceUnit.binaryParity f v vv.primitive (by omega) bin mon fd)
  have wx := roughUnit VM hQ s ww f rough fa (FifthSourceUnit.binaryParity f w ww.primitive (by omega) bin mon fd)
  have ux := FifthSourceUnit.dividedUnit a.base₁ (show IsCoprime a.F a.h by rw [ev,h₀];exact vx.neg_right)
  have uy := FifthSourceUnit.dividedUnit a.base₂ (show IsCoprime a.F' a.h' by rw [ew,h₁];exact wx.neg_right)
  let j := PhysicalPairOmission.zeroTag g n root
  let ax := PhysicalCoefficientGrid.X g n root a j
  let ay := PhysicalCoefficientGrid.Y g n root a j
  have QR : root.q.natAbs=q := by rw [rq];rfl
  have lx : 8*(N.size:ℝ)^11*ax.width=X := by
    have k := (ShortScorePhysicalWidth.leftAxisRadius N n g root a j degree sg).1.symm
    simpa only [ax,X,radius,QR,h₀,bv,av,Int.cast_natCast,Int.natAbs_natCast] using k
  have ly : 8*(N.size:ℝ)^11*ay.width=X' := by
    have k := (FifthSourcePositiveRows.rightAxisRadius N n g root a j degree sg).1.symm
    simpa only [ay,X',radius,QR,h₁,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using k
  have cenx : |ax.center|≤8*(N.size:ℝ)^11*ax.width/2 := by
    rw [lx]
    change |(a.F:ℝ)/root.q|≤_
    rw [rq,ev,Int.cast_natCast]
    exact center n q y Q r V c b s v degree prime.out.pos hQ hr vv anchor digits bits
  have ceny : |ay.center|≤8*(N.size:ℝ)^11*ay.width/2 := by
    rw [ly]
    change |(a.F':ℝ)/root.q|≤_
    rw [rq,ew,Int.cast_natCast]
    exact center n q y Q r V c b s w degree prime.out.pos hQ hr ww anchor digits bits
  obtain ⟨stripv,s0,s1⟩ := strip vv
  obtain ⟨stripw,t0,t1⟩ := strip ww
  have hstrip := stepBound vv
  have wstrip := stepBound ww
  have ha : a.h.natAbs=h := congrArg Int.natAbs h₀
  have hb : a.h'.natAbs=h' := congrArg Int.natAbs h₁
  have gv : (g.a:ℝ)/g.b=(v.1:ℝ)/v.2 := by rw [av,bv];rfl
  have gw : (g.A:ℝ)/g.B=(w.1:ℝ)/w.2 := by rw [aw,bw];rfl
  have sv : (V:ℝ)/2≤(g.b:ℝ) := by simpa only [bv,Int.cast_natCast] using stripv
  have sw : (V:ℝ)/2≤(g.B:ℝ) := by simpa only [bw,Int.cast_natCast] using stripw
  have ideal := pair g n e root a θ degree sg gV elo ehi θp θhi nextLe (QR ▸ qY) ux uy sv sw (ha ▸ hstrip) (hb ▸ wstrip)
    (gv ▸ s0) (gv ▸ s1) (gw ▸ t0) (gw ▸ t1) cenx ceny o o'
  have volumeX : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.X g n root a (PhysicalPairOmission.zeroTag g n root)).width=X := lx
  have volumeY : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.Y g n root a (PhysicalPairOmission.zeroTag g n root)).width=X' := ly
  simp only [volumeX,volumeY,ha,hb] at ideal
  obtain ⟨dl,dr,pairBound,firstBound⟩ := ideal
  change _ ≤ d at dl
  change _ ≤ d' at dr
  have same := FifthChildAnyModulus.conditionalPlane f q2 s hs vv g root a av bv aw bw rq ev ew h₀ h₁ (test o.ask).read (test o'.ask).read
  have first := FifthChildAnyModulus.conditionalPlane f q2 s hs vv g root a av bv aw bw rq ev ew h₀ h₁ (test o.ask).read (fun _ => 1)
  rw [sg] at same first
  have I : |FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id E (fun a => u a*u' a)|≤8*(U^2+2)*d*d' := by
    change |FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id E
      (fun a => (test o.ask).read (value q Q r f v a)*(test o'.ask).read (value q Q r f w a))|≤_
    rw [same,←sg]
    exact pairBound
  have I' : |FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id E u|≤8*(U*(2*R+3)+2)*d := by
    rw [show u=(fun a => (test o.ask).read (value q Q r f v a)*1) by funext a;rw [mul_one],first,←sg]
    exact firstBound
  have small (o : Request (next N e θ)) (m : ℕ) : |(test o).read m|≤1 := by
    rw [abs_of_nonneg ((test o).unit m).1];exact ((test o).unit m).2
  have guard (a) : |u a*u' a|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul (small o.ask _) (small o'.ask _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have qTop : q≤childY N := qY.trans (Nat.pow_le_pow_right (by decide) ehi)
  have both := tape n q Q r degree q2 qTop f s hs (fun a => u a*u' a) guard
  have first := tape n q Q r degree q2 qTop f s hs u (fun _ => small o.ask _)
  have d0 := (exp_pos _).le.trans dl
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have e1 : exp (-H N)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr H0)
  have pay : (exp (-H N))^2≤d*d' := by
    rw [pow_two]
    exact mul_le_mul dl dr (exp_pos _).le d0
  have pay' : (exp (-H N))^2≤d := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (exp_pos _).le e1).trans dl
  refine ⟨both.1,both.2.1,dl,dr,?_,?_⟩
  · have tri := abs_sub_le (OriginalSignedRootTape.finiteMean N.size σ E (fun a => u a*u' a))
      (FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id E (fun a => u a*u' a)) 0
    simp only [sub_zero] at tri
    nlinarith only [tri,I,both.2.2,pay]
  · have tri := abs_sub_le (OriginalSignedRootTape.finiteMean N.size σ E u)
      (FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id E u) 0
    simp only [sub_zero] at tri
    nlinarith only [tri,I',first.2.2,pay']

end OriginalMainNearTape

#print axioms OriginalMainNearTape.transfer
#print axioms OriginalMainNearTape.original
