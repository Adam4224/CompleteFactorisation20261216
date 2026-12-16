module

public import MainInternalSpectral
public import FifthChildAnyModulus

@[expose] public section

/-! Astra 6.2. Both progression margins on the same original root for
every distinct pair of actual ranks at every internal main level. -/
noncomputable section
namespace MainInternalSpectralPair
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

def price (g : Geometry) (n : ℕ) (root : Root g n) :=
  (root.k.natAbs:ℝ)/sinAngle g n

def axisOK (N e q Q r : ℕ) (θ K : ℝ) (v : ℕ×ℕ) : Prop :=
  ∀ P : ℕ,0<P → P≤2^e →
    (workScale N+rootScale N*logCut N e θ)/10 ≤
    15*log (FifthChildPairAtSearch.radius N q Q r v)-
    33*log (((FifthSourceUnit.step Q r v).natAbs:ℝ)*K)-15*log (P:ℝ)

/-- The two axes are on the same actual affine lattice and share the
original degree, Gaussian width, prime and admissible root. -/
theorem actual : ∀ᶠ N : ℕ in atTop,∀ (n e q y Q r : ℕ) [Fact q.Prime] (θ : ℝ)
    (f : FieldIncidences.Form (n+2)),n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    0<θ → next N e θ≤e → 2<q → q≤2^e → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀s : ZMod q,admissible q Q r s → ∀v w : ℕ×ℕ,
    v∈childBox q y (M N) (internalWidth N e) Q r s →
    w∈childBox q y (M N) (internalWidth N e) Q r s → v≠w →
    ∃(g : Geometry) (root : Root g n) (a : Input g n root),
      (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
      g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) ∧ g.width=(internalWidth N e:ℝ) ∧ root.q=(q:ℤ) ∧
      a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
      a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧
      FieldIncidences.isRoot (FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val ∧
      axisOK N e q Q r θ (price g n root) v ∧ axisOK N e q Q r θ (price g n root) w := by
  filter_upwards [MainInternalSpectral.margin,FifthSourcePairCase.actualScale,actualRanges] with N cost scale ranges
  intro n e q y Q r prime θ f _ lo hi θp cut q2 qhi hQ hr s admiss v w hv hw ne
  let V := internalWidth N e
  have vv : PointData q y (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr v hv
  have ww : PointData q y (M N) V Q r s w := by
    with_reducible exact @FifthChildAlgebra.pointData q y (M N) V Q r s hQ hr w hw
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (vv.below.trans_le (denominatorLe vv.denominator)))
  have vtop : (V:ℝ)≤parentV N := Nat.cast_le.mpr ((widthRange lo hi).2.trans ranges.widthHigh)
  have sp := zero_lt_one.trans_le scale.1
  have z6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have less := GaussianFibres.thetaErrorAntitone
    (div_pos sp (mul_pos z6 (pow_pos (vp.trans_le vtop) 2)))
    (div_le_div_of_nonneg_left sp.le (mul_pos z6 (pow_pos vp 2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le vtop 2) z6.le))
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww ne scale.1 (less.trans_lt scale.2)
  have left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  have right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  obtain ⟨root,a,rq,ev,ew,h₁,h₂,base⟩ := FifthChildAnyModulus.commonRootInput f q2 s admiss vv ww g left right
  let K := price g n root
  have Kp : 0<K := div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root))) (PhysicalPairOmission.angles g n).1
  have cap := FifthChildPairAtSearch.period vv ww ne g root av bv aw bw
  rw [rq] at cap
  have one (p : ℕ×ℕ) (d : PointData q y (M N) V Q r s p) : axisOK N e q Q r θ K p := by
    intro P Pp Phi
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip d
    exact cost e q (FifthSourceUnit.step Q r p).natAbs p.2 P θ _ K lo hi θp cut prime.out.pos qhi
      (Int.natAbs_pos.mpr (stepPositive d).ne') (stepBound d) bL (denominatorLe d.denominator)
      t0 (t1.trans (by norm_num)) Pp Phi Kp cap
  exact ⟨g,root,a,left,right,gs,gV,rq,ev,ew,h₁,h₂,base,one v vv,one w ww⟩

end MainInternalSpectralPair
#print axioms MainInternalSpectralPair.actual
