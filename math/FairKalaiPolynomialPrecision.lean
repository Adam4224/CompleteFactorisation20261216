module

public import KalaiUniformVisitTail
public import KalaiSamplerCost
import all KalaiSamplerCost

@[expose] public section

/-! Astra 6.2. Quantitative finite-fuel bridge from the executed retained
factor list to the uniform integer-proposal atom. Both caps may grow. -/
noncomputable section
namespace FairKalaiPolynomialPrecision
open Finset KalaiProductLaw KalaiFiniteDraw KalaiVisitMean KalaiWork FiniteKalaiDistortion
open KalaiPhysicalFactored FairStoppedSuffix.Reader Real
open scoped BigOperators Classical
open private harmonic_bound from KalaiSamplerCost

theorem error (t m k : ℕ) (mp : 0<m) (kp : 0<k) :
    0≤mass m k-run t m k ∧ mass m k-run t m k≤survival t m := by
  induction t generalizing m k with
  | zero => simpa [run,survival] using bounds m k kp
  | succ t ih =>
    have rp : 0<(m:ℝ) := Nat.cast_pos.mpr mp
    have localB (j : ℕ) (hj : j∈Icc 2 m) : 0≤branch j k-branchWith (run t) j k ∧
        branch j k-branchWith (run t) j k≤survival t j := by
      have jp:= (by decide : 0<2).trans_le (mem_Icc.mp hj).1
      dsimp only [branchWith,branch]
      split_ifs with prime divides
      · exact ih j (k/j) jp (Nat.div_pos (Nat.le_of_dvd kp divides) jp)
      · simp only [sub_self,le_refl,true_and,survival_nonneg]
      · exact ih j k jp kp
    have full:=firstDraw m k mp kp
    have val : mass m k=((if k=1 then (1:ℝ) else 0)+∑j∈Icc 2 m,branch j k)/m :=
      (eq_div_iff rp.ne').mpr ((mul_comm _ _).trans full)
    rw [val,run,←sub_div,add_sub_add_left_eq_sub,←sum_sub_distrib]
    exact ⟨div_nonneg (sum_nonneg (fun j hj=>(localB j hj).1)) rp.le,
      div_le_div_of_nonneg_right (sum_le_sum (fun j hj=>(localB j hj).2)) rp.le⟩

def blockLength (M : ℕ) := 2*(2+M.size)

theorem long_enough (M : ℕ) (mp : 0<M) : 2*KalaiWork.mean M≤(blockLength M:ℝ) := by
  have h:=harmonic_bound M mp
  have le:=log_le_log (Nat.cast_pos.mpr mp) (show (M:ℝ)≤(2:ℝ)^M.size by exact_mod_cast (Nat.lt_size_self M).le)
  rw [log_pow] at le
  have z:=mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg M.size)
  unfold KalaiWork.mean blockLength
  push_cast
  linarith only [h,le,z]

theorem original (b v M k : ℕ) (h : k∈Icc 1 M) :
    let t:=v*blockLength M
    let mass':=(FairKalaiRetention.retain M b t).mean (fun z=>if returnsProduct k z then 1 else 0)
    good b^(t+1)*(constant M/(M:ℝ)-(1/2:ℝ)^v)≤mass' ∧ mass'≤constant M/(M:ℝ) := by
  intro t mass'
  have kp:0<k:=(mem_Icc.mp h).1
  have le: k≤M := (mem_Icc.mp h).2
  have mp:=kp.trans_le le
  have cap:=FiniteKalaiDistortion.retained b t M k h
  have gap:=error t M k mp kp
  have survive:=KalaiUniformVisitTail.geometric M (blockLength M) v M mp le_rfl (long_enough M mp)
  let z:ℝ:=(k:ℝ)/M
  have zn : 0≤z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have one : z≤1 := (div_le_one (Nat.cast_pos.mpr mp)).mpr (Nat.cast_le.mpr le)
  have ideal : mass M k*z=constant M/M := by
    have accept : fits M k := fun p _ dv=>(Nat.le_of_dvd kp dv).trans le
    simp only [mass,if_pos accept,z]
    field_simp [Nat.cast_ne_zero.mpr mp.ne',Nat.cast_ne_zero.mpr kp.ne']
  have finite : KalaiCappedDraw.retained t M k=run t M k*z := by
    rw [KalaiCappedDraw.retained,if_pos h,KalaiCappedDraw.attempt_eq_run _ _ _ _ _ (by decide) kp (by simpa using le)]
  have bounds:=mul_le_mul_of_nonneg_right gap.2 zn
  rw [sub_mul,ideal,←finite] at bounds
  have low : constant M/M-(1/2:ℝ)^v≤KalaiCappedDraw.retained t M k := by
    linarith only [bounds,(mul_le_of_le_one_right (survival_nonneg t M) one).trans survive]
  have high:=mul_nonneg gap.1 zn
  rw [sub_mul,ideal,←finite] at high
  exact ⟨(mul_le_mul_of_nonneg_left low (pow_nonneg (range_good b).1 _)).trans cap.1,
    cap.2.trans (sub_nonneg.mp high)⟩

end FairKalaiPolynomialPrecision
set_option linter.hashCommand false in
#print axioms FairKalaiPolynomialPrecision.original
