module

public import TaylorWave
public import TiltedMoments

@[expose] public section

/-! Astra 6.2. Quantitative third-order expansion on the actual Euler
product. The geometric prime valuations are not truncated. -/
noncomputable section
namespace TiltedExpansion
open Complex Finset TiltedEuler TiltedMoments TaylorWave RoundedPrimePhases
open scoped BigOperators Classical

def cubic (m₁ m₂ m₃ v : ℝ) : ℂ :=
  (m₁:ℂ)*((v:ℂ)*I) - (m₂:ℂ)*(v^2/2:ℝ) - (m₃:ℂ)*((v^3/6:ℝ):ℂ)*I

theorem third_eq (x : ℝ) : third x-1=cubic 1 1 1 x := by
  dsimp only [third,cubic]
  push_cast
  rw [mul_pow,mul_pow,Complex.I_sq,show I^3= -I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

theorem perPrime {a : ℝ} (az : 0≤a) (ao : a<1) (v : ℝ) :
    ‖logLocal a v-cubic (moment 0 a) (moment 1 a) (moment 2 a) v‖≤moment 3 a*|v|^4/24 := by
  have sum (k : ℕ) : HasSum (fun j : ℕ => ((coefficient a j*(j:ℝ)^(k+1):ℝ):ℂ)) (moment k a:ℂ) :=
    Complex.hasSum_ofReal.mpr (TiltedMoments.summable az ao k).hasSum
  let candidate := fun j : ℕ => (coefficient a j:ℂ)*(third (j*v)-1)
  have h := (((sum 0).mul_right ((v:ℂ)*I)).sub ((sum 1).mul_right ((v^2/2:ℝ):ℂ))).sub
    ((sum 2).mul_right (((v^3/6:ℝ):ℂ)*I))
  have model : HasSum candidate (cubic (moment 0 a) (moment 1 a) (moment 2 a) v) := by
    convert h using 1
    · funext j;dsimp only [candidate];rw [third_eq];unfold cubic;push_cast;ring
    · unfold cubic;ring
  have difference := (expansion az ao v).sub model
  have point (j : ℕ) : ‖term a v j-candidate j‖≤(coefficient a j*(j:ℝ)^4)*(|v|^4/24) := by
    have cz : 0≤coefficient a j := div_nonneg (pow_nonneg az _) (Nat.cast_nonneg _)
    dsimp only [term,candidate]
    rw [←mul_sub,sub_sub_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg cz]
    apply (mul_le_mul_of_nonneg_left (fourth (j*v)) cz).trans_eq
    rw [abs_mul,_root_.abs_of_nonneg (Nat.cast_nonneg j),mul_pow];ring
  rw [←difference.tsum_eq]
  apply (norm_tsum_le_tsum_norm difference.summable.norm).trans
  apply (difference.summable.norm.tsum_le_tsum point ((TiltedMoments.summable az ao 3).mul_right (|v|^4/24))).trans_eq
  rw [tsum_mul_right];change moment 3 a*(|v|^4/24)=_;ring

def exponent (y : ℕ) (β v : ℝ) := ∑p∈(y+1).primesBelow,logLocal (atom β p) (v*Real.log p)

theorem global (y : ℕ) {β : ℝ} (bp : 0<β) (v : ℝ) :
    ‖exponent y β v-cubic (DyadicSaddle.pressure y β) (DyadicSaddle.curvature y β)
      (cumulant y 2 β) v‖≤cumulant y 3 β*|v|^4/24 := by
  let P := (y+1).primesBelow
  let M := fun p => fun k => moment k (atom β p)
  have add (k : ℕ) (z : ℂ) :
      (∑p∈P,(M p k:ℂ)*((Real.log p:ℝ):ℂ)^(k+1)*z)=(cumulant y k β:ℂ)*z := by
    rw [←sum_mul];congr 1;unfold cumulant;push_cast
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have collapse :
      (∑p∈P,cubic (M p 0) (M p 1) (M p 2) (v*Real.log p))=
        cubic (cumulant y 0 β) (cumulant y 1 β) (cumulant y 2 β) v := by
    let l := fun p : ℕ => ((Real.log p:ℝ):ℂ)
    have expand (p : ℕ) : cubic (M p 0) (M p 1) (M p 2) (v*Real.log p)=
      (M p 0:ℂ)*l p^(0+1)*((v:ℂ)*I)-(M p 1:ℂ)*l p^(1+1)*((v^2/2:ℝ):ℂ)-
        (M p 2:ℂ)*l p^(2+1)*(((v^3/6:ℝ):ℂ)*I) := by dsimp only [l,cubic];push_cast;ring
    simp_rw [expand]
    simp only [sum_sub_distrib,l,add,cubic];ring
  obtain ⟨c₁,c₂⟩ := sumMoments y bp
  rw [←c₁,←c₂,←collapse,exponent,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [cumulant,show (∑p∈(y+1).primesBelow,(Real.log p)^(3+1)*moment 3 (atom β p))*|v|^4/24=
    ∑p∈P,((Real.log p)^4*M p 3)*(|v|^4/24) by rw [←sum_mul];dsimp only [P,M];ring]
  apply sum_le_sum
  intro p hp
  obtain ⟨az,ao⟩ := atomSmall bp (Nat.prime_of_mem_primesBelow hp)
  apply (perPrime az.le ao (v*Real.log p)).trans_eq
  rw [abs_mul,_root_.abs_of_nonneg (Real.log_natCast_nonneg p),mul_pow];dsimp only [M];ring

end TiltedExpansion
#print axioms TiltedExpansion.perPrime
#print axioms TiltedExpansion.global
