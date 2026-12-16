module

public import PhysicalPointTest

@[expose] public section

/-! Astra 6.2. Scalar references at two actual integer radii, including
a complete parent band with its forbidden primes and original weights. -/
noncomputable section
namespace RadialReferenceCharge
open Real Filter Finset DyadicSaddle SmoothRatios PhysicalSmoothProjection FixedContentBand
open TiltedLimits TiltedPrimeBand ScalarContentBounds PhysicalPointTest
open scoped BigOperators Classical Topology

structure RangeAt (v J B : ℝ) (e X x p : ℕ) : Prop where
  positive : 0<p
  fits : p≤x
  large : v≤ index e X p
  lower : index e X p≤log (((2^e:ℕ):ℝ))
  upper : log (((2^e:ℕ):ℝ))≤(index e X p)^4
  span : |J|≤log (((2^e:ℕ):ℝ))*(L (index e X p))^5/2
  tilt : (1-beta e X p)*J≤B

def admitted {e : ℕ} (o : Request e) (v J B : ℝ) (X x h : ℕ) : Prop :=
  match o with
  | .ordinary => RangeAt v J B e X x 1
  | .band P _ _ _ _ _ => ∀p∈CompleteBandMoment.allowed P h,RangeAt v J B e X x p

theorem scalar (rh : RiemannHypothesis) :
    ∃v : ℝ,∀(e X x p : ℕ) (B : ℝ),64≤e → 0<X → 0<x →
    let J := log ((X:ℝ)/x)
    RangeAt v J B e X x p → dens e x p≤exp (4+B)*dens e X p := by
  obtain ⟨v,law⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and PhysicalSmoothWindow.tolerable)
  refine ⟨max 1 v,?_⟩
  intro e X x p B wide Xp xp J r
  let u := index e X p
  let Y := log (((2^e:ℕ):ℝ))
  let t := u*Y
  have us : 1≤u := (le_max_left _ _).trans r.large
  have law' := law u ((le_max_right _ _).trans r.large)
  have up : 0<u := zero_lt_one.trans_le us
  have yp : 0<Y := up.trans_le r.lower
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr r.positive
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have Xr : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have te : t=log ((X:ℝ)/p) := div_mul_cancel₀ _ yp.ne'
  have ex : exp t=(X:ℝ)/p := te ▸ exp_log (div_pos Xr pr)
  have ex' : exp (t-J)=(x:ℝ)/p := by
    rw [exp_sub,ex,show exp J=(X:ℝ)/x from exp_log (div_pos Xr xr)]
    field_simp [pr.ne',xr.ne',Xr.ne'] <;> ring
  have s := (abs_le.mp (law'.1 e J wide r.lower r.upper r.span)).2
  change log (density (2^e) (exp (t-J))/density (2^e) (exp t))-(1-saddle e t)*J≤8*TiltedPrefix.tolerance u at s
  rw [ex',ex,te] at s
  have ratio : log (dens e x p/dens e X p)≤4+B := by
    change log (dens e x p/dens e X p)-(1-beta e X p)*J≤8*TiltedPrefix.tolerance u at s
    linarith only [s,r.tilt,law'.2]
  have big : 1≤(X:ℝ)/p := ex ▸ one_le_exp (mul_nonneg up.le yp.le)
  have small : 1≤(x:ℝ)/p := (one_le_div pr).mpr (Nat.cast_le.mpr r.fits)
  have d := div_pos (SmoothRatios.positive (y:=2^e) big) (div_pos Xr pr)
  have d' := div_pos (SmoothRatios.positive (y:=2^e) small) (div_pos xr pr)
  exact (div_le_iff₀ d).mp ((log_le_iff_le_exp (div_pos d' d)).mp ratio)

theorem actual (rh : RiemannHypothesis) :
    ∃v : ℝ,∀(e X x h : ℕ) (o : Request e) (B : ℝ),64≤e → 0<X → 0<x →
    admitted o v (log ((X:ℝ)/x)) B X x h → ref o x h≤exp (4+B)*ref o X h := by
  obtain ⟨v,one⟩ := scalar rh
  refine ⟨v,?_⟩
  intro e X x h o B wide Xp xp data
  cases o with
  | ordinary => exact one e X x 1 B wide Xp xp data
  | band P ω w above pos weights =>
    unfold ref reference
    rw [mul_sum]
    apply sum_le_sum
    intro p pj
    have law := one e X x p B wide Xp xp (data p pj)
    have weight := pos.le.trans (weights p (mem_filter.mp pj).1).1
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left law weight) (Nat.cast_nonneg _)).trans_eq (by ring)
end RadialReferenceCharge
#print axioms RadialReferenceCharge.actual
