module

public import FairKalaiPolynomialPrecision

@[expose] public section

/-! Astra 6.2. Explicit binary budgets give simultaneous relative
error for every retained product with a single polynomial visit cap. -/
noncomputable section
namespace FairKalaiRelativeAtoms
open Finset KalaiProductLaw KalaiPhysicalFactored FairStoppedSuffix.Reader
open FairKalaiPolynomialPrecision FiniteKalaiDistortion

theorem reciprocal_floor (M : ℕ) (mp : 0<M) : (M:ℝ)⁻¹≤constant M := by
  induction M,mp using Nat.le_induction with
  | base => norm_num [constant,Nat.not_prime_one]
  | succ m mp ih =>
    have mpos:0<(m:ℝ):=Nat.cast_pos.mpr mp
    have next:0<(m:ℝ)+1:=by linarith
    rw [constant,Nat.cast_succ]
    split
    · have pos : 0≤1-1/((m:ℝ)+1) := sub_nonneg.mpr ((div_le_one next).mpr (by linarith))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih pos)
      apply le_of_eq
      field_simp [mpos.ne',next.ne']
      ring
    · exact (inv_anti₀ mpos (by linarith : (m:ℝ)≤(m:ℝ)+1)).trans ih

theorem dyadic (x : ℕ) : (x:ℝ)*(1/2:ℝ)^x.size≤1 := by
  have u : (x:ℝ)≤(2:ℝ)^x.size := by exact_mod_cast (Nat.lt_size_self x).le
  rw [one_div,inv_pow,←div_eq_mul_inv]
  exact (div_le_one (pow_pos (by norm_num) _)).mpr u

def repetitions (M r : ℕ) := M.size+M.size+r
def visits (M r : ℕ) := repetitions M r*blockLength M
def blocks (M r : ℕ) := (visits M r+1).size+r

theorem target_floor (M r : ℕ) (mp : 0<M) : (1/2:ℝ)^(repetitions M r)≤
    (1/2:ℝ)^r*(constant M/M) := by
  have mpos : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  have one:=dyadic M
  have small : (1/2:ℝ)^M.size≤(M:ℝ)⁻¹ := by
    rw [←one_div,le_div_iff₀ mpos,mul_comm]
    exact one
  have nn:=pow_nonneg (by norm_num : (0:ℝ)≤1/2) M.size
  have prod:=mul_le_mul small (small.trans (reciprocal_floor M mp)) nn (inv_nonneg.mpr mpos.le)
  rw [repetitions,pow_add,pow_add,mul_comm _ ((1/2:ℝ)^r),show constant M/(M:ℝ)=(M:ℝ)⁻¹*constant M from div_eq_inv_mul _ _]
  exact mul_le_mul_of_nonneg_left prod (pow_nonneg (by norm_num) _)

theorem bernoulli (z : ℝ) (le : z≤1) (v : ℕ) : 1-(v:ℝ)*z≤(1-z)^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.cast_succ,pow_succ]
    have h:=mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr le)
    nlinarith only [h,mul_nonneg (Nat.cast_nonneg v : (0:ℝ)≤v) (sq_nonneg z)]

theorem relative (M r k : ℕ) (valid : k∈Icc 1 M) :
    let t:=visits M r
    let b:=blocks M r
    let atom:=(FairKalaiRetention.retain M b t).mean (fun z=>if returnsProduct k z then 1 else 0)
    (1-(1/2:ℝ)^r)^2*(constant M/M)≤atom ∧ atom≤constant M/M := by
  intro t b atom
  let e:ℝ:=(1/2:ℝ)^r
  let P:=constant M/(M:ℝ)
  have ppos : 0≤P := div_nonneg (constantBounds M).1.le (Nat.cast_nonneg _)
  have en := pow_nonneg (by norm_num : (0:ℝ)≤1/2) r
  have el := pow_le_one₀ (n := r) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
  have ep : 0≤1-e := sub_nonneg.mpr el
  have loss : ((t+1:ℕ):ℝ)*(1/2:ℝ)^b≤e := by
    change ((t+1:ℕ):ℝ)*(1/2:ℝ)^((t+1).size+r)≤_
    rw [pow_add,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (dyadic (t+1)) en).trans_eq (one_mul _)
  have l:=bernoulli ((1/2:ℝ)^b) (pow_le_one₀ (n := b) (by norm_num) (by norm_num)) (t+1)
  have scale : 1-e≤good b^(t+1) := (sub_le_sub_left loss 1).trans l
  have mp:0<M:=(mem_Icc.mp valid).1.trans (mem_Icc.mp valid).2
  have tail:=target_floor M r mp
  have lower : (1-e)*P≤P-(1/2:ℝ)^(repetitions M r) := by
    change (1-e)*P≤_
    change _≤e*P at tail
    linarith only [tail,sub_mul (1:ℝ) e P,one_mul P]
  have both:=mul_le_mul scale lower (mul_nonneg ep ppos) (ep.trans scale)
  have bounded:=original b (repetitions M r) M k valid
  exact ⟨(by rw [pow_two,mul_assoc];exact both.trans bounded.1),bounded.2⟩

end FairKalaiRelativeAtoms
set_option linter.hashCommand false in
#print axioms FairKalaiRelativeAtoms.relative
