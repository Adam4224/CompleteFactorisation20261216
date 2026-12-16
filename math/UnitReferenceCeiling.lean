module

public import ScheduledSignedWindow
public import RadialReferenceCharge

@[expose] public section

/-! Astra 6.2. A uniform upper comparison between the unit-corrected
reference at any radial cell and the reference at the outer endpoint.
This polynomial loss suffices for the signed covariance. -/
noncomputable section
namespace UnitReferenceCeiling
open Finset Real PhysicalPointTest SignedPhysicalScore SaddleFormula SmoothSieveTransfer
open FixedContentBand
open scoped BigOperators Classical

theorem scalar (y h : ℕ) {β ρ : ℝ} (hp : 0<h) (bp : 0<β) (rp : 0≤ρ) :
    0≤corrected ρ β h y ∧ corrected ρ β h y≤h.size*ρ := by
  let S := smallUnit h y
  have pos (p) (pj : p∈S) := SmoothEuler.localPositive (Nat.prime_of_mem_primeFactors (mem_filter.mp pj).1) (neg_lt_zero.mpr bp)
  have hi : signed S β≤1 :=
    Finset.prod_le_one₀ (fun p pj => (pos p pj).le) (fun p _ => sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg p) _))
  have rat := TotientLoss.ratio h hp
  have val : corrected ρ β h y=((h:ℝ)/h.totient)*(ρ*signed S β) := by
    dsimp only [corrected,S];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  rw [val]
  have sz : 0≤signed S β := (SaddleFormula.signedPos S (fun p pj => Nat.prime_of_mem_primeFactors (mem_filter.mp pj).1) bp).le
  exact ⟨by positivity,mul_le_mul rat (mul_le_of_le_one_right rp hi) (mul_nonneg rp sz) (Nat.cast_nonneg h.size)⟩

theorem reference {e : ℕ} (o : Request e) (h x : ℕ) (hp : 0<h)
    (pos : ∀p∈parents o h,0<beta e x p) : 0≤correctedRef o h x ∧ correctedRef o h x≤h.size*ref o x h := by
  have one (p) (pj : p∈parents o h) := scalar (2^e) h hp (pos p pj)
    (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg p)) : 0≤dens e x p)
  refine ⟨sum_nonneg (fun p pj => mul_nonneg (weights o h p pj) (one p pj).1),?_⟩
  cases o with
  | ordinary => simpa only [correctedRef,ref,parents,rate,sum_singleton,one_mul,FixedContentBand.dens,PhysicalSmoothProjection.density] using (one 1 (by simp [parents])).2
  | band P ω w above op wt =>
    dsimp only [correctedRef,ref,parents];rw [ScalarContentBounds.reference,mul_sum]
    apply sum_le_sum;intro p pj
    have wz := div_nonneg (op.le.trans (wt p (mem_filter.mp pj).1).1) (Nat.cast_nonneg p : (0:ℝ)≤p)
    have b := mul_le_mul_of_nonneg_left (one p pj).2 wz
    change (w p/(p:ℝ))*corrected (dens e x p) (beta e x p) h (2^e)≤(w p/(p:ℝ))*(h.size*dens e x p) at b
    dsimp only [rate];convert b using 1;ring

end UnitReferenceCeiling
#print axioms UnitReferenceCeiling.reference
