module

public import FairKalaiRelativeAtoms
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. One visit and block cap works for every smaller
integer interval endpoint in a rectangle and on every retained atom. -/
noncomputable section
namespace SharedKalaiPrecision
open Finset KalaiProductLaw KalaiPhysicalFactored FairStoppedSuffix.Reader
open FairKalaiPolynomialPrecision FiniteKalaiDistortion FairKalaiRelativeAtoms

theorem all (M U r k : ℕ) (valid : k∈Icc 1 M) (le : M≤U) :
    let t:=visits U r
    let b:=blocks U r
    let atom:=(FairKalaiRetention.retain M b t).mean (fun z=>if returnsProduct k z then 1 else 0)
    (1-(1/2:ℝ)^r)^2*(constant M/M)≤atom ∧ atom≤constant M/M := by
  intro t b atom
  let v:=repetitions U r
  let P:=constant M/(M:ℝ)
  let e:ℝ:=(1/2:ℝ)^r
  have kp:0<k:=(mem_Icc.mp valid).1
  have mk: k≤M := (mem_Icc.mp valid).2
  have mp:=kp.trans_le mk
  have ppos : 0≤P := div_nonneg (constantBounds M).1.le (Nat.cast_nonneg _)
  have en:=pow_nonneg (by norm_num : (0:ℝ)≤1/2) r
  have el:=pow_le_one₀ (n := r) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
  have ep : 0≤1-e := sub_nonneg.mpr el
  have debit : ((t+1:ℕ):ℝ)*(1/2:ℝ)^b≤e := by
    change ((t+1:ℕ):ℝ)*(1/2:ℝ)^((t+1).size+r)≤_
    rw [pow_add,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (dyadic (t+1)) en).trans_eq (one_mul _)
  have scale : 1-e≤good b^(t+1) := (sub_le_sub_left debit 1).trans
    (bernoulli _ (pow_le_one₀ (n := b) (by norm_num) (by norm_num)) _)
  have vlarge : repetitions M r≤v := by
    dsimp only [v,repetitions];have h:=Nat.size_le_size le;omega
  have tail : (1/2:ℝ)^v≤e*P :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) vlarge).trans (target_floor M r mp)
  have visit := KalaiUniformVisitTail.geometric U (blockLength U) v M mp le (long_enough U (mp.trans_le le))
  have z : 0≤(k:ℝ)/M := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have z1 : (k:ℝ)/M≤1 := (div_le_one (Nat.cast_pos.mpr mp)).mpr (Nat.cast_le.mpr mk)
  have err:=FairKalaiPolynomialPrecision.error t M k mp kp
  have ideal : mass M k*((k:ℝ)/M)=P := by
    have accept : fits M k := fun p _ dv=>(Nat.le_of_dvd kp dv).trans mk
    simp only [mass,if_pos accept,P]
    field_simp [Nat.cast_ne_zero.mpr mp.ne',Nat.cast_ne_zero.mpr kp.ne']
  have finite : KalaiCappedDraw.retained t M k=KalaiFiniteDraw.run t M k*((k:ℝ)/M) := by
    rw [KalaiCappedDraw.retained,if_pos valid,KalaiCappedDraw.attempt_eq_run _ _ _ _ _ (by decide) kp (by simpa using mk)]
  have upper:=mul_nonneg err.1 z
  have lower:=mul_le_mul_of_nonneg_right err.2 z
  rw [sub_mul,ideal,←finite] at upper lower
  have lost : P-KalaiCappedDraw.retained t M k≤e*P :=
    lower.trans (((mul_le_of_le_one_right (KalaiVisitMean.survival_nonneg t M) z1).trans visit).trans tail)
  have fit : (1-e)*P≤KalaiCappedDraw.retained t M k := by linarith only [lost,sub_mul (1:ℝ) e P,one_mul P]
  have cap:=FiniteKalaiDistortion.retained b t M k valid
  refine ⟨?_,cap.2.trans (sub_nonneg.mp upper)⟩
  rw [pow_two,mul_assoc]
  exact (mul_le_mul scale fit (mul_nonneg ep ppos) (ep.trans scale)).trans cap.1

end SharedKalaiPrecision
set_option linter.hashCommand false in
#print axioms SharedKalaiPrecision.all
