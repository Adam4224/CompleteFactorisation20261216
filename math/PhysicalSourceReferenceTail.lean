module

public import FifthOwnFieldCount

@[expose] public section

/-! Astra 6.2. Two-sided concentration about the field's summed site-density reference. -/
noncomputable section
namespace PhysicalSourceReferenceTail
open Real Finset FifthOwnFieldCount
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
def referenceTail (σ j d : ℕ) (count : (Fin d→ℤ)→ℝ) (S : ℝ) : ℝ :=
  DyadicCoefficientDraw.tape σ j d (fun xs => if S/32 < |DyadicSearchLaw.completed count xs-S| then 1 else 0)

private theorem onCompletion (σ j d : ℕ) (count : (Fin d→ℤ)→ℝ) (S : ℝ) (pos : 0<S) :
    referenceTail σ j d count S=
      probabilityWithExhaustion σ j d (fun a => S/32 < |count a-S|) := by
  dsimp only [referenceTail,probabilityWithExhaustion]
  apply congrArg (DyadicCoefficientDraw.tape σ j d)
  funext a
  unfold DyadicSearchLaw.completed
  by_cases ok : a=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d a)
  · simp only [if_pos ok]
  · simp only [if_neg ok,zero_sub,abs_neg,abs_of_pos pos,if_pos (by linarith only [pos] :
      S/32<S)]

theorem measured {σ j d : ℕ} (big : 64≤j) (sp : 0<σ) (dim : d≤j)
    (S : ℝ) (S0 : 0<S) (Z U R W : (Fin d→ℤ)→ℝ)
    (decomp : ∀a,Z a=U a+R a) (nonnegative : ∀a,0≤W a)
    (center : ∀a,|U a-S|≤S/64+W a) :
    let M:=finiteMean σ j d (fun a=>(R a)^2)
    let B:=finiteMean σ j d W
    referenceTail σ j d Z S≤2*exp (-((j:ℝ)^10))+16384*M/S^2+128*B/S := by
  intro M B
  have jp : 0<j:=by omega
  have debt:=exhaustionBound σ j d big sp dim
  let Fail (a : Fin d→ℤ) := S/32 < |Z a-S|
  let BadR (a : Fin d→ℤ) := S^2/16384<(R a)^2
  let BadW (a : Fin d→ℤ) := S/128<W a
  have imp (a) (lose : Fail a) : BadR a ∨ BadW a := by
    by_contra hn
    have hR : (R a)^2≤S^2/16384 := le_of_not_gt (not_or.mp hn).1
    have hW : W a≤S/128 := le_of_not_gt (not_or.mp hn).2
    have lR : |R a|≤S/128 := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      linarith only [hR,show (S/128)^2=S^2/16384 by ring]
    have good : |Z a-S|≤S/32 := by
      rw [abs_le]
      constructor
      · linarith only [decomp a,(abs_le.mp lR).1,(abs_le.mp (center a)).1,hW,S0]
      · linarith only [decomp a,(abs_le.mp lR).2,(abs_le.mp (center a)).2,hW,S0]
    exact not_lt_of_ge good lose
  have dominate (a : Fin d→ℤ) : (if Fail a then (1:ℝ) else 0)≤
      (if BadR a then 1 else 0)+(if BadW a then 1 else 0) := by
    by_cases h : Fail a
    · rcases imp a h with hR|hW
      · rw [if_pos h,if_pos hR]; split <;> norm_num
      · rw [if_pos h,if_pos hW]; split <;> norm_num
    · rw [if_neg h]; split <;> split <;> norm_num
  have prob := meanMono sp jp _ _ dominate
  rw [meanAdd] at prob
  change completedProbability σ j d Fail≤completedProbability σ j d BadR+completedProbability σ j d BadW at prob
  have rp := markov sp jp (fun a => (R a)^2) (fun _ => sq_nonneg _)
    (show 0<S^2/16384 by positivity)
  have wp := markov sp jp W nonnegative (show 0<S/128 by positivity)
  change completedProbability σ j d BadR≤M/(S^2/16384) at rp
  change completedProbability σ j d BadW≤B/(S/128) at wp
  rw [onCompletion _ _ _ _ S S0]
  change probabilityWithExhaustion σ j d Fail≤_
  rw [probabilityWithExhaustionEq]
  rw [show M/(S^2/16384)=16384*M/S^2 by field_simp] at rp
  rw [show B/(S/128)=128*B/S by field_simp] at wp
  linarith only [prob,rp,wp,debt]

end PhysicalSourceReferenceTail
#print axioms PhysicalSourceReferenceTail.measured
