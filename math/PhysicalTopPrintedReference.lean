module

public import PhysicalEarlyPrintedReference
public import FifthSourcePositiveRows
public import MainRoutedTopOwn
import all PhysicalEarlyPrintedReference

@[expose] public section

/-! Astra 6.2. Uniform identification of the exact denominator sum at both upper fixed-tag sources. -/
noncomputable section
namespace PhysicalTopPrintedReference
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainRoutedSchedule
open FifthOwnRationalPopulation FifthSourcePositiveRows
open PhysicalEarlyPrintedReference (atDenominator normalizer)
open private aggregate from PhysicalEarlyPrintedReference
open scoped Topology Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 3100000

theorem band (rh : RiemannHypothesis) (k : ℝ) (kp : 1<k) : ∀ᶠ N : ℕ in atTop,
    ∀(j : Fin 5) (p : ℕ),route j=0 →
    let c:=boxDensity N 1
    let v:=actualReference N p*c
    v/k≤normalizer N j p ∧ normalizer N j p≤k*v := by
  have kp0:=zero_lt_one.trans kp
  filter_upwards [boxDensityNear rh (log k) (log_pos kp),MainRoutedTopOwn.topGeometry,
    MainRoutedMarked.initialStep,fieldAndWidthTop.1.eventually_gt_atTop 0,
    fieldAndWidthTop.2.eventually_ge_atTop 2] with N near geom next mp vp2
  intro j p route0 c v
  let M:=fieldHeight N
  let V:=sourceWidth N j
  have w:= (geom j route0).1
  have vc : V=parentV N:=w
  have vp : 0<parentV N:=(by decide : 0<2).trans_le vp2
  have hp:=Nat.mul_pos mp vp
  have point (b : ℕ) (hb : b∈dens V) : c/k≤atDenominator N j b ∧ atDenominator N j b≤k*c:=by
    have hb':b∈dens (parentV N):=vc ▸ hb
    have cut : (parentV N:ℝ)/2≤b:=by
      have h:=(denominatorData hb').2.1
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast (by omega : parentV N≤b*2))
    have bd : 1*1≤2*childY N*(parentV N)^2:=Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos vp)
    have e:=near 1 (M*parentV N) b 1 0 mp vp2 Nat.one_pos vp hp Nat.one_pos cut (denominatorLe hb')
      bd le_rfl zero_le_one (by rw [Nat.cast_mul];exact div_le_self (by positivity) (by norm_num)) le_rfl
    let X:=⌊ShortScorePhysicalWidth.outer N 1 (M*parentV N) b 0⌋₊
    have eq : atDenominator N j b=FifthRadialDensity.ρ N X:=by
      simp only [atDenominator,route0,Nat.zero_add,next,w,FixedContentBand.dens,Nat.cast_one,div_one]
      rfl
    rw [eq]
    rw [exp_neg,exp_log kp0] at e
    exact ⟨by simpa only [div_eq_mul_inv,mul_comm c] using e.2.1,e.2.2⟩
  have low:=sum_le_sum (s:=dens V) (fun b hb=>(point b hb).1)
  have up:=sum_le_sum (s:=dens V) (fun b hb=>(point b hb).2)
  simp only [sum_const,nsmul_eq_mul] at low up
  let n:ℝ:=(nums (rationalCutoff N) M V p).card
  let d:ℝ:=(dens V).card
  let factor:=n/(M:ℝ)
  have fn : 0≤factor:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have l:=mul_le_mul_of_nonneg_left low fn
  have u:=mul_le_mul_of_nonneg_left up fn
  change factor*(d*(c/k))≤factor*(∑b∈dens V,atDenominator N j b) at l
  change factor*(∑b∈dens V,atDenominator N j b)≤factor*(d*(k*c)) at u
  change actualReference N p*c/k≤_ ∧ _≤k*(actualReference N p*c)
  unfold actualReference
  rw [←vc]
  change n*d/(M:ℝ)*c/k≤n*(∑b∈dens V,atDenominator N j b)/(M:ℝ) ∧
    n*(∑b∈dens V,atDenominator N j b)/(M:ℝ)≤k*(n*d/(M:ℝ)*c)
  exact aggregate n (M:ℝ) d _ c k l u

end PhysicalTopPrintedReference
#print axioms PhysicalTopPrintedReference.band
