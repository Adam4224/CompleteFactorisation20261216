module

public import MainRoutedTopMarked
public import Batteries.Tactic.OpenPrivate
public import MainRoutedTopEnergy
public import FifthOwnProxy
import all FifthSourcePositiveRows

@[expose] public section

/-! Astra 6.2. The clipped proxy of the very same divided observation
as the signed pair estimate has a deterministic upper bound at every
coefficient address, for all admissible marked rational points. -/
noncomputable section
namespace MainRoutedTopProxy
open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthRetainedPair FifthOwnProxy FifthChildPairAtSearch PhysicalGeometricCells
open FifthChildAlgebra (PointData pointData stepPositive stepBound)
open FifthOwnRationalPopulation
open private pointSteps from FifthSourcePositiveRows
open scoped Classical Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 2600000

theorem physical (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀(q P Q r y : ℕ) (s : ZMod q),
    let M:=ShortScorePhysicalWidth.fieldM N
    let V:=parentV N
    0<q → q≤V → y≤P → Q∈fieldPrimes M → r∈offsets M →
    ∀v∈sourcePoints q y M V P Q r s,∀ j : ℕ,
    let a:=FifthOwnProxy.proxy N (FifthSourceUnit.step Q r v).natAbs (radius N q Q r v) 1 j
    0≤a ∧ a≤2*(D N)^(193:ℝ)*incomingDensity N q := by
  filter_upwards [FifthOwnProxy.fitted rh 1 zero_lt_one, FifthFittedRectangle.meshFit 1 zero_lt_one,
    FifthRetainedPair.allWidths 1 zero_lt_one, FifthSourcePositiveRows.sourcePointDensityNear rh 1 zero_lt_one,
    IntegerInputScales.geometry] with N fit make widths near geom
  intro q P Q r y s M V qp qv _yp hQ hr v hv j a
  let h:=(FifthSourceUnit.step Q r v).natAbs
  let t:=(v.1:ℝ)/v.2
  let X:=radius N q Q r v
  let den:=FifthRadialDensity.ρ N ⌊X⌋₊
  have bound:=near q P Q r y s qp qv hQ hr v hv
  have last : den≤ incomingDensity N q:=bound.2.2
  have up : 0≤2*(D N)^(193:ℝ) := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have x0 : 0≤X := by
    dsimp only [X,radius,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  by_cases ok : ∃i<bins N 1,j∈block X (mesh N 1) i
  · obtain ⟨i,ii,inside⟩:=ok
    with_reducible
      obtain ⟨_,below,_,_,vd,_⟩:=@sourcePointGeometry q y M V P Q r s hQ hr v hv
      have hpos : 0<h:=Int.natAbs_pos.mpr (@FifthSourceUnit.stepPositive q y M V P Q r s v hv).ne'
      have hcap : h≤M*V:=(@pointSteps q y M V P Q r s v hv).2.2
    have endb : v.2≤V:=denominatorLe vd
    have strip : (V:ℝ)/2≤v.2 := by
      have a:=(denominatorData vd).2.1
      have z : (V:ℝ)≤2*(v.2:ℝ):=by exact_mod_cast (show V≤2*v.2 by omega)
      linarith only [z]
    have vp : 0<(v.2:ℝ):=Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt below)
    have t0 : 0≤t:=div_nonneg (Nat.cast_nonneg _) vp.le
    have t1 : t≤1:=(div_le_one vp).mpr (Nat.cast_le.mpr below.le)
    have det : q*1≤2*childY N*V^2 := by
      rw [mul_one]
      exact qv.trans ((Nat.le_self_pow (by decide : 2≠0) V).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))))
    have width:=widths q h v.2 1 t qp hpos Nat.one_pos strip endb det t0 t1 hcap i ii
    let w : SignedCellTransport.Window 1 := ⟨fun _=>0,h*1,by omega,node X (mesh N 1) (i+1)+1,
      length X (mesh N 1) i,width,1,by decide,0,1,by norm_num⟩
    obtain ⟨f,lo,fq,fb,ft⟩:=make q h v.2 1 t qp hpos Nat.one_pos strip endb det t0 t1
      hcap i ii w rfl rfl rfl
    let cell : RadialCell N h X 1 w := ⟨f,i,ii,lo,rfl,by rw [fq,fb,ft];rfl⟩
    have use:=fit h 1 X w cell j x0 inside
    have factor : 64*((1:ℝ)+2)+1=193:=by norm_num
    rw [factor] at use
    exact ⟨use.1,use.2.1.trans (mul_le_mul_of_nonneg_left last up)⟩
  · have zero : a=0 := by
      change ordinary N j - residual N h X 1 j=0
      rw [FifthRetainedPair.residual,dif_neg ok,sub_self]
    rw [zero]
    exact ⟨le_refl _,mul_nonneg up (mul_nonneg (exp_pos _).le bound.1.le)⟩
end MainRoutedTopProxy
#print axioms MainRoutedTopProxy.physical
