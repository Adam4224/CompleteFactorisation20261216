module

public import MainRoutedMarked
public import FifthSeparatedPair
public import FifthChildTapePairs

@[expose] public section

/-! Astra 6.2. The ordinary signed residual at the actual top source,
with the same divided integer and the same admissible root on the
original completed coefficient tape. -/
noncomputable section
namespace MainRoutedTopMarked
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthSourcePairCase (fixed)
open FifthChildAlgebra (PointData pointData actualGeometry stepBound stepPositive)
open FifthChildAnyModulus (commonRootInput conditionalPlane)
open FifthChildPointCase (value roughUnit)
open FifthChildPairAtSearch (radius strip)
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open scoped Classical Topology BigOperators
set_option maxRecDepth 13000
set_option maxHeartbeats 4000000

theorem ideal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cpos : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (n q P y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),
    n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := parentV N
    2<q → V≤3*M/4 → y≤P → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤2*P → ¬l∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀k,0<k → k≤mainDegree N → |(c k:ℝ)|≤(Q:ℝ)/2) →
    (∀k,0≤e k ∧ e k≤1) →
    let f := fixed n Q r c e
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) →
    (baseForm 2 f).Monic → (baseForm 2 f).natDegree=n+2 →
    ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
    v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    let A := radius N q Q r v
    let B' := radius N q Q r w
    let u := FifthRetainedPair.residual N (FifthSourceUnit.step Q r v).natAbs A C
    let u' := FifthRetainedPair.residual N (FifthSourceUnit.step Q r w).natAbs B' C
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    |FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N:ℝ)) id R
      (fun x => u (value q Q r f v x)*u' (value q Q r f w x))|≤
      FifthRadialDensity.ρ N ⌊A⌋₊*FifthRadialDensity.ρ N ⌊B'⌋₊*exp (-(77*ShortDescent.rate N)) := by
  filter_upwards [FifthSeparatedPair.separated rh grh C Cpos,FifthSourcePairCase.actualScale,
    OriginalMainRootedResidual.actualCenter] with N sep scale cent
  intro n q P y Q r prime c e deg M V q2 VM yp hQ hr rough anc digits bits
    f fa irr mono fd s hs v w hv hw ne gap A B' u u' R
  have q0 : 0<q := prime.out.pos
  have sub := MainRoutedMarked.sourceSubset (q:=q) (V:=V) yp hQ hr s
  have hv' : v∈childBox q (2*P) M V Q r s := @sub v hv
  have hw' : w∈childBox q (2*P) M V Q r s := @sub w hw
  have vv : PointData q (2*P) M V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r s hQ hr v hv'
  have ww : PointData q (2*P) M V Q r s w := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r s hQ hr w hw'
  obtain ⟨σ1,flat⟩ := scale
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww ne σ1 flat
  let left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  let right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  obtain ⟨root,a,rq,ev,ew,h₁,h₂,_⟩ := commonRootInput f q2 s hs vv ww g left right
  have vx := roughUnit VM hQ s vv f rough fa (FifthSourceUnit.binaryParity f v vv.primitive (by omega) irr mono fd)
  have wx := roughUnit VM hQ s ww f rough fa (FifthSourceUnit.binaryParity f w ww.primitive (by omega) irr mono fd)
  have ux := FifthSourceUnit.dividedUnit a.base₁ (show IsCoprime a.F a.h by rw [ev,h₁];exact vx.neg_right)
  have uy := FifthSourceUnit.dividedUnit a.base₂ (show IsCoprime a.F' a.h' by rw [ew,h₂];exact wx.neg_right)
  let form := FifthSourceUnit.fixedField g root a f Q r v w left right ev ew h₁ h₂
  let z := PhysicalPairOmission.zeroTag g n root
  let ax := X g n root a z
  let ay := Y g n root a z
  have QR : root.q.natAbs=q := by rw [rq];rfl
  have lx : 8*(N.size:ℝ)^11*ax.width=A := by
    have k := (ShortScorePhysicalWidth.leftAxisRadius N n g root a z deg gs).1.symm
    simpa only [ax,A,radius,QR,h₁,bv,av,Int.cast_natCast,Int.natAbs_natCast] using k
  have ly : 8*(N.size:ℝ)^11*ay.width=B' := by
    have k := (FifthSourcePositiveRows.rightAxisRadius N n g root a z deg gs).1.symm
    simpa only [ay,B',radius,QR,h₂,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using k
  have cenx : |ax.center|≤8*(N.size:ℝ)^11*ax.width/2 := by
    rw [lx]
    change |(a.F:ℝ)/root.q|≤_
    rw [rq,ev,Int.cast_natCast]
    exact cent n q (2*P) Q r V c e s v deg q0 hQ hr vv anc digits bits
  have ceny : |ay.center|≤8*(N.size:ℝ)^11*ay.width/2 := by
    rw [ly]
    change |(a.F':ℝ)/root.q|≤_
    rw [rq,ew,Int.cast_natCast]
    exact cent n q (2*P) Q r V c e s w deg q0 hQ hr ww anc digits bits
  obtain ⟨stripv,s₀,s₁⟩ := strip vv
  obtain ⟨stripw,t₀,t₁⟩ := strip ww
  have hstrip := stepBound vv
  have wstrip := stepBound ww
  rw [←h₁] at hstrip
  rw [←h₂] at wstrip
  have gv : (g.a:ℝ)/g.b=(v.1:ℝ)/v.2 := by rw [av,bv];rfl
  have gw : (g.A:ℝ)/g.B=(w.1:ℝ)/w.2 := by rw [aw,bw];rfl
  have sv : (V:ℝ)/2≤(g.b:ℝ) := by simpa only [bv,Int.cast_natCast] using stripv
  have sw : (V:ℝ)/2≤(g.B:ℝ) := by simpa only [bw,Int.cast_natCast] using stripw
  have h := sep g n root a form deg gV gs ux uy sv sw hstrip wstrip (gv ▸ s₀) (gv ▸ s₁)
      (gw ▸ t₀) (gw ▸ t₁) (by simpa only [gv,gw] using gap) cenx ceny
  have changeMean := conditionalPlane f q2 s hs vv g root a av bv aw bw rq ev ew h₁ h₂ u u'
  rw [gs] at changeMean
  rw [show R=FifthChildRootLaw.event (Q:=Q) (r:=r) f s from rfl,changeMean]
  have volumeX : 8*(N.size:ℝ)^11*(X g n root a (PhysicalPairOmission.zeroTag g n root)).width=A := lx
  have volumeY : 8*(N.size:ℝ)^11*(Y g n root a (PhysicalPairOmission.zeroTag g n root)).width=B' := ly
  simpa only [gs,FifthRadialDensity.outerWidth,h₁,h₂,volumeX,volumeY,u,u'] using h

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cpos : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (n q P y Q r : ℕ) [Fact q.Prime] (c e : ℕ→ℤ),
    n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := parentV N
    2<q → q≤childY N → V≤3*M/4 → y≤P → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤2*P → ¬l∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀k,0<k → k≤mainDegree N → |(c k:ℝ)|≤(Q:ℝ)/2) →
    (∀k,0≤e k ∧ e k≤1) →
    let f := fixed n Q r c e
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) →
    (baseForm 2 f).Monic → (baseForm 2 f).natDegree=n+2 →
    ∀ (s : ZMod q),admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
    v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    let A := radius N q Q r v
    let B' := radius N q Q r w
    let u := FifthRetainedPair.residual N (FifthSourceUnit.step Q r v).natAbs A C
    let u' := FifthRetainedPair.residual N (FifthSourceUnit.step Q r w).natAbs B' C
    |FifthChildRootLaw.conditionalMean N n Q r q f s
      (fun x => u (value q Q r f v x)*u' (value q Q r f w x))|≤
      FifthRadialDensity.ρ N ⌊A⌋₊*FifthRadialDensity.ρ N ⌊B'⌋₊*exp (-(76*ShortDescent.rate N)) := by
  filter_upwards [ideal rh grh C Cpos,FifthChildSignedLaw.signed,FifthSeparatedPair.anchorFloor rh,
    FifthOwnSeparated.coefficientPrices] with N idl finite floor sz
  intro n q P y Q r prime c e deg M V q2 qY VM yp hQ hr rough anc digits bits
    f fa irr mono fd s hs v w hv hw ne gap A B' u u'
  have q0 : 0<q := prime.out.pos
  have sub := MainRoutedMarked.sourceSubset (q:=q) (V:=V) yp hQ hr s
  have hv' : v∈childBox q (2*P) M V Q r s := @sub v hv
  have hw' : w∈childBox q (2*P) M V Q r s := @sub w hw
  have vv : PointData q (2*P) M V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r s hQ hr v hv'
  have ww : PointData q (2*P) M V Q r s w := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r s hQ hr w hw'
  have lower (z : ℕ×ℕ) (zd : PointData q (2*P) M V Q r s z) :
      exp (-(2048*H N))≤FifthRadialDensity.ρ N ⌊radius N q Q r z⌋₊ := by
    obtain ⟨blo,t0,t1⟩ := strip zd
    have vp : 0<V := Nat.pow_pos (by decide)
    have ratio : q*1≤2*childY N*V^2 := by
      rw [mul_one]
      exact qY.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos vp)))
    exact floor q _ z.2 1 _ q0 (Int.natAbs_pos.mpr (stepPositive zd).ne') Nat.one_pos
      blo (denominatorLe zd.denominator) ratio t0 (t1.trans (by norm_num)) (stepBound zd)
  have allowance := FifthChildTapePairs.transferPrice sz.1 sz.2.2.2.1 sz.2.2.2.2.1 sz.2.2.2.2.2
    (lower v vv) (lower w ww)
  let F := fun x => u (value q Q r f v x)*u' (value q Q r f w x)
  have ok (x) : |F x|≤1 := by
    dsimp only [F]
    rw [abs_mul]
    exact (mul_le_mul (FifthRetainedPair.rangeUnit _ _ _ _ _)
      (FifthRetainedPair.rangeUnit _ _ _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have a := finite n Q r q deg q2 qY f s hs F ok
  have b : |FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N:ℝ)) id
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) F|≤
      FifthRadialDensity.ρ N ⌊A⌋₊*FifthRadialDensity.ρ N ⌊B'⌋₊*exp (-(77*ShortDescent.rate N)) := by
    with_reducible
      exact @idl n q P y Q r prime c e deg q2 VM yp hQ hr rough anc digits bits fa irr mono fd
        s hs v w hv hw ne gap
  have xx := abs_sub_le (FifthChildRootLaw.conditionalMean N n Q r q f s F)
    (FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N:ℝ)) id
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) F) (0:ℝ)
  rw [sub_zero,sub_zero] at xx
  exact (xx.trans (add_le_add a b)).trans
    (by simpa only [add_comm] using allowance.2)

#print axioms MainRoutedTopMarked.ideal
#print axioms MainRoutedTopMarked.actual
end MainRoutedTopMarked
