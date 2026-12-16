module

public import BitGenusAbsoluteZetaReduction

@[expose] public section

/-! Astra 6.2. Cancel the Hadamard constant and regularizing terms before
taking real parts and reindexing by the functional-equation reflection. -/
noncomputable section
namespace BitGenusHadamardNormalization

open BitGenusTraceMonotone BitGenusHadamardComparison BitGenusAbsoluteZetaReduction
open scoped BigOperators

def regularized (s : ℝ) (ρ : ℂ) : ℂ := ((s:ℂ)-ρ)⁻¹+ρ⁻¹

theorem logDeriv_reflect (G : ℂ→ℂ) (fe : ∀ z, G (1-z)=G z) (z : ℂ)
    (diff : DifferentiableAt ℂ G (1-z)) :
    deriv G z/G z = -(deriv G (1-z)/G (1-z)) := by
  have c := diff.hasDerivAt.comp z ((hasDerivAt_id z).const_sub (1:ℂ))
  have h : (fun x : ℂ => G (1-x)) = G := funext fe
  change HasDerivAt (fun x : ℂ => G (1-x)) (deriv G (1-z)*(-1)) z at c
  rw [h] at c
  rw [c.deriv,fe]
  ring

private theorem inverse_re (s : ℝ) (z : ℂ) : (((s:ℂ)-z)⁻¹).re=kernel s z := by
  simp only [kernel,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_mul_neg,pow_two]

private theorem diff_re {ι : Type*} (ρ : ι→ℂ) (e : ι≃ι)
    (reflection : ∀ i, ρ (e i)=1-ρ i) (s : ℝ) (i : ι) :
    (regularized s (ρ i)-regularized (1-s) (ρ i)).re =
      kernel s (ρ i)+kernel s (ρ (e i)) := by
  have h : ((↑(1-s):ℂ)-ρ i)=-((s:ℂ)-ρ (e i)) := by
    rw [reflection,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have diff : regularized s (ρ i)-regularized (1-s) (ρ i) =
      ((s:ℂ)-ρ i)⁻¹+((s:ℂ)-ρ (e i))⁻¹ := by
    unfold regularized
    rw [h,inv_neg]
    ring
  rw [diff,Complex.add_re,inverse_re,inverse_re]

theorem paired_identity {ι : Type*} (ρ : ι→ℂ) (e : ι≃ι)
    (reflection : ∀ i, ρ (e i)=1-ρ i)
    {s : ℝ} {A B b : ℂ} (fe : A= -B)
    (plusSum : Summable (fun i => regularized s (ρ i)))
    (minusSum : Summable (fun i => regularized (1-s) (ρ i)))
    (plusEq : A=b+∑' i,regularized s (ρ i))
    (minusEq : B=b+∑' i,regularized (1-s) (ρ i))
    (pairSum : Summable (fun i => paired s (ρ i))) :
    A.re = (∑' i,paired s (ρ i)).re := by
  let k := fun i => kernel s (ρ i)
  let a := fun i => regularized s (ρ i)
  let b' := fun i => regularized (1-s) (ρ i)
  have pairedMap := Complex.reCLM.map_tsum pairSum
  change (∑' i,paired s (ρ i)).re=(∑' i,(paired s (ρ i)).re) at pairedMap
  rw [pairedMap]
  simp only [paired_re]
  change A.re=∑' i,k i
  have ks : Summable k := by
    have h := Complex.reCLM.summable pairSum
    change Summable (fun i => (paired s (ρ i)).re) at h
    simpa only [paired_re,k] using h
  have cs := plusSum.sub minusSum
  have map := Complex.reCLM.map_tsum cs
  change (∑' i, (a i - b' i)).re=(∑' i, (a i - b' i).re) at map
  have H : A-B=(∑' i, (a i - b' i)) := by
    rw [plusSum.tsum_sub minusSum,plusEq,minusEq] <;> ring
  have both : (A-B).re=(∑' i,k i)+(∑' i,k i) := by
    rw [H,map]
    simp only [a,b',diff_re ρ e reflection]
    change (∑' i, (k i + k (e i)))=(∑' i,k i)+(∑' i,k i)
    have reflected : Summable (fun i => k (e i)) := ks.comp_injective e.injective
    calc
      _ = (∑' i,k i)+(∑' i,k (e i)) := ks.tsum_add reflected
      _ = _ := congrArg (fun v => (∑' i,k i)+v) (e.tsum_eq k)
  rw [Complex.sub_re,show B.re= -A.re by rw [fe,Complex.neg_re,neg_neg]] at both
  linarith only [both]

/-- Construct the native expansion from the canonical regularized expansion
and the real logarithmic derivative of the actual completion. -/
def expansion {ι : Type*} (F : ℝ→ℝ) (ρ : ι→ℂ) (e : ι≃ι)
    (L : ℝ→ℂ) (b : ℂ)
    (strip : ∀ i, 0<(ρ i).re ∧ (ρ i).re<1)
    (reflection : ∀ i, ρ (e i)=1-ρ i)
    (fe : ∀ s, 1<s → L s= -L (1-s))
    (summable : ∀ s, 1<s → Summable (fun i => regularized s (ρ i)) ∧
      Summable (fun i => regularized (1-s) (ρ i)))
    (canonical : ∀ s, 1<s → (L s=b+∑' i,regularized s (ρ i)) ∧
      (L (1-s)=b+∑' i,regularized (1-s) (ρ i)))
    (pairSum : ∀ s, 1≤s → Summable (fun i => paired s (ρ i)))
    (readback : ∀ s, 1<s → deriv F s/F s=(L s).re) :
    Expansion F ι where
  zero := ρ
  strip := strip
  summable := pairSum
  identity s hs := (readback s hs).trans (paired_identity ρ e reflection (fe s hs)
    (summable s hs).1 (summable s hs).2 (canonical s hs).1 (canonical s hs).2 (pairSum s hs.le))

end BitGenusHadamardNormalization

set_option linter.hashCommand false in
#print axioms BitGenusHadamardNormalization.expansion
