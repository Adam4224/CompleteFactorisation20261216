module

public import MainRoutedEarlyOwnReference
public import MainSourceRareRational
public import OriginalFiniteCoefficientLaw

@[expose] public section

/-! Astra 6.2. Original global-moment accounting with the full
squared-population price of exceptional rational pairs. -/
noncomputable section
namespace MainSourceGlobalAccounting
open Filter Real Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 9000

theorem original {M : ℕ} (env : 0<envSize M) (B : ℕ→ℕ→Prop) (cnt μ T : ℕ→ℕ→ℝ)
    (c m C : ℝ) (cp : 0<c) (mp : 0<m) (Cp : 0<C)
    (extent : originalMean M (fun Q r=>(cnt Q r)^2)≤10*m^2)
    (rare : originalMean M (fun Q r=>if B Q r then (1:ℝ) else 0)≤1/2)
    (exception : originalMean M (fun Q r=>if B Q r then (cnt Q r)^2 else 0)≤c^2*m^2)
    (data : ∀Q∈fieldPrimes M,∀r∈offsets M,0≤μ Q r ∧ T Q r≤(cnt Q r)^2 ∧
      (¬B Q r → m*c/(4*C)≤μ Q r ∧ T Q r≤26*(C*c)^2*(cnt Q r)^2)) :
    m*c/(8*C)≤originalMean M μ ∧
    originalMean M T/(originalMean M μ)^2≤64*C^2*(260*C^2+1) := by
  let g:=fun Q r=>if B Q r then (0:ℝ) else 1
  let b:=fun Q r=>if B Q r then (1:ℝ) else 0
  have complement : originalMean M g+originalMean M b=1:=by
    rw [←meanAdd]
    have eq : (fun Q r=>g Q r+b Q r)=(fun _ _=>1):=by
      funext Q r
      by_cases h : B Q r <;> simp [b,g,h]
    rw [eq,meanConst M env]
  have high : 1/2≤originalMean M g:=by change originalMean M b≤_ at rare;linarith only [complement,rare]
  let v:=m*c/(4*C)
  have vp : 0<v:=div_pos (mul_pos mp cp) (mul_pos (by norm_num) Cp)
  have price:=originalMono M (fun Q r=>v*g Q r) μ (fun Q hQ r hr=>by
    by_cases bd : B Q r
    · simp only [g,if_pos bd,mul_zero];exact (data Q hQ r hr).1
    · simpa only [g,if_neg bd,mul_one] using ((data Q hQ r hr).2.2 bd).1)
  rw [originalScale] at price
  have lower : m*c/(8*C)≤originalMean M μ:=calc
    _ = v*(1/2):=by dsimp only [v];ring
    _ ≤ _:= (mul_le_mul_of_nonneg_left high vp.le).trans price
  have upper:=originalMono M T (fun Q r=>26*(C*c)^2*(cnt Q r)^2+(if B Q r then (cnt Q r)^2 else 0)) (fun Q hQ r hr=>by
    by_cases bd : B Q r
    · rw [if_pos bd]
      exact (data Q hQ r hr).2.1.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
    · simpa only [if_neg bd,add_zero] using ((data Q hQ r hr).2.2 bd).2)
  rw [meanAdd,originalScale] at upper
  have upper2 : originalMean M T≤(260*C^2+1)*(m*c)^2:=calc
    _ ≤ (26*(C*c)^2)*(10*m^2)+c^2*m^2:=upper.trans (add_le_add
      (mul_le_mul_of_nonneg_left extent (mul_nonneg (by norm_num) (sq_nonneg _))) exception)
    _ = _:=by ring
  have vp' : 0<m*c/(8*C):=div_pos (mul_pos mp cp) (mul_pos (by norm_num) Cp)
  have hsq:=pow_le_pow_left₀ vp'.le lower 2
  refine ⟨lower,(div_le_iff₀ (sq_pos_of_pos (vp'.trans_le lower))).mpr (upper2.trans ?_)⟩
  calc (260*C^2+1)*(m*c)^2=64*C^2*(260*C^2+1)*(m*c/(8*C))^2:=by field_simp [Cp.ne'];ring
       _ ≤ _:=mul_le_mul_of_nonneg_left hsq (by positivity)
end MainSourceGlobalAccounting
#print axioms MainSourceGlobalAccounting.original
