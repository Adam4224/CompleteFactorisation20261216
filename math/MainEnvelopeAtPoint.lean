module

public import MainOuterReferences
public import AuxiliaryEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. Compare the envelope in the stated internal-main
count theorem with each of its actual physical point references. -/
noncomputable section
namespace MainEnvelopeAtPoint
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration FifthChildAlgebra
open scoped Classical Topology BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

theorem cap {e : ℕ} (N q V : ℕ) [NeZero q] (o : PhysicalPointTest.Request e) (C : ℝ)
    (floor : exp (-(968/1000:ℝ)*H N)≤C)
    (per : ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,∀v∈childBox q (y N) (M N) V Q r s,
      OriginalMainLocalCount.density N q Q r o v≤C) : OriginalMainLocalCount.envelope N q V o≤C := by
  apply Finset.max'_le
  intro z hz
  rcases mem_insert.mp hz with eq | rem
  · exact eq.trans_le floor
  · obtain ⟨Q,hm,rs⟩ := mem_biUnion.mp rem
    obtain ⟨r,hr,ss⟩ := mem_biUnion.mp rs
    obtain ⟨s,_,vs⟩ := mem_biUnion.mp ss
    obtain ⟨v,hv,eq⟩ := mem_image.mp vs
    exact eq ▸ per Q hm r hr s v hv

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) [NeZero q] (θ : ℝ) (o : Mode e (next N e θ) ω ω0),
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
      0<ShortScorePhysicalWidth.sigma N →
      let V := internalWidth N e
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,∀v∈childBox q (y N) (M N) V Q r s,
      OriginalMainLocalCount.envelope N q V o.ask≤
        AuxiliaryOuterBand.factor ω*OriginalMainLocalCount.density N q Q r o.ask v := by
  filter_upwards [MainOuterReferences.original rh grh ω ω0,OriginalMainCalibration.outerReference rh grh ω ω0,
    OriginalMainPhysicalVolume.integerSize] with N comp floor sizes
  intro e q inst θ o elo ehi θ0 θhi cut qp qc sig V Q Qm r rm s v vm
  have vv : PointData q (y N) (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s Qm rm v vm
  let u := AuxiliaryEnvelopeAtPoint.site vv
  have vp : 0<V := (Nat.zero_le _).trans_lt (vv.below.trans_le (denominatorLe vv.denominator))
  have kV : 1≤2*V^2 := by have k : (1:ℕ)≤V^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ vp.ne');omega
  have hN := (sizes e u.h 1 θ elo ehi θ0 θhi cut u.pos u.high (by decide) kV).1
  have d := (floor e q u.h u.b θ u.t o elo ehi θ0 θhi cut qp qc u.pos u.high hN u.left u.right u.t0 u.t1).2.1
  apply cap N q V o.ask
  · have fc : 1≤AuxiliaryOuterBand.factor ω := (one_le_exp (by norm_num)).trans (le_max_left _ _)
    exact d.trans (le_mul_of_one_le_left (PhysicalPointTest.refNonneg _ _ _) fc)
  · intro Q' hm r' hr s' w hw
    have ww : PointData q (y N) (M N) V Q' r' s' w := by
      with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q' r' s' hm hr w hw
    exact comp e q θ u (AuxiliaryEnvelopeAtPoint.site ww)
      o elo ehi θ0 θhi cut qp qc hN sig

end MainEnvelopeAtPoint
#print axioms MainEnvelopeAtPoint.original
