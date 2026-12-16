module

public import SamplingPrimeMoments
public import SamplingPrimeTilt

@[expose] public section

/-! Astra 6.2. Exact prime moments under a varying, once-normalized
rational tilt. This includes a single marked root after summing its
admissible slopes, followed by a uniformly small setup debit. -/
noncomputable section
namespace SamplingPrimeAcceptedMoment
open Filter FifthIncoming SamplingPrimeThetaMoment SamplingPrimeTilt
open scoped Topology

theorem scale (M j : ℕ) (s : ℝ) (h : s≠0) (w : ℕ→ℕ→ℝ) :
    weighted M j (fun Q r=>s*w Q r)=weighted M j w := by
  unfold weighted
  simp only [mul_assoc,originalScale]
  exact mul_div_mul_left _ _ h

theorem actual (rh : RiemannHypothesis) (height : ℕ→ℕ) (heightTop : Tendsto height atTop atTop)
    (w : ℕ→ℕ→ℕ→ℝ) (normal error : ℕ→ℝ) (et : Tendsto error atTop (𝓝 0))
    (hp : ∀ᶠ N : ℕ in atTop,0<normal N)
    (law : ∀ᶠ N : ℕ in atTop,∀ Q∈fieldPrimes (height N),∀ r∈offsets (height N),
      |w N Q r/normal N-1|≤error N) :
    Tendsto (fun N=>weighted (height N) 1 (w N)) atTop (𝓝 (4*Real.log (4/3))) ∧
      Tendsto (fun N=>weighted (height N) 2 (w N)) atTop (𝓝 (4/3)) := by
  let v := fun N Q r=>(normal N)⁻¹*w N Q r
  have v' : ∀ᶠ N : ℕ in atTop,∀ Q∈fieldPrimes (height N),∀ r∈offsets (height N),
      |v N Q r-1|≤error N := by simpa only [v,div_eq_mul_inv,mul_comm] using law
  have restart (j : ℕ) : (fun N=>weighted (height N) j (v N))=ᶠ[atTop]
      fun N=>weighted (height N) j (w N) := by
    filter_upwards [hp] with N hn
    exact scale (height N) j (normal N)⁻¹ (inv_ne_zero hn.ne') (w N)
  have a := SamplingPrimeMoments.actual rh
  have a1 := SamplingPrimeTilt.preservesAt rh height heightTop 1 _ (1:ℝ) zero_lt_one v error et v'
    (by simpa only [pow_one,Function.comp_def] using a.1.comp heightTop)
  have a2 := SamplingPrimeTilt.preservesAt rh height heightTop 2 _ (1:ℝ) zero_lt_one v error et v'
    (a.2.comp heightTop)
  exact ⟨a1.congr' (restart 1),a2.congr' (restart 2)⟩

end SamplingPrimeAcceptedMoment
#print axioms SamplingPrimeAcceptedMoment.actual
