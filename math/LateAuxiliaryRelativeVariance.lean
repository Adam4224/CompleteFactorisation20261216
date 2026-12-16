module

public import LateAuxiliaryDeficientRatio

@[expose] public section

/-! Astra 6.2. The relative variance on sufficient rational fibres is
paid by the actual quadratic deviation from the prime-specific reference.
The accepted comparison retains the setup likelihood. -/
noncomputable section
namespace LateAuxiliaryRelativeVariance
open Real IntegerInputScales FiniteExpectation OriginalFieldLaw
open LateAuxiliaryDeficientRatio
open scoped Classical
set_option maxHeartbeats 4700000
set_option maxRecDepth 16000

private theorem expand {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) (a : ℝ) :
    P.mean (fun x=>(Z x-a)^2)=P.mean (fun x=>(Z x)^2)- (2*a)*P.mean Z+a^2 := by
  have e : (fun x=>(Z x-a)^2)=fun x=>(Z x)^2-(2*a)*Z x+a^2 := by
    funext x
    ring
  rw [e,P.mean_add,P.mean_sub,P.mean_scale,P.mean_const]

theorem fromReference {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) {d c : ℝ} (dp : 0<d) (cp : 0<c)
    (floor : c*d≤P.mean Z) (b : ℝ) :
    |second P Z-1|≤P.mean (fun x=>(Z x/d-b)^2)/c^2 := by
  let μ := P.mean Z
  have μp : 0<μ := (mul_pos cp dp).trans_le floor
  have w : 0≤P.mean (fun x=>(Z x)^2)-μ^2 := by
    have v := P.mean_nonneg (f:=fun x=>(Z x-μ)^2) (fun x _=>sq_nonneg _)
    rw [expand] at v
    change 0≤P.mean (fun x=>(Z x)^2)-2*μ*μ+μ^2 at v
    nlinarith only [v]
  have id : second P Z-1=(P.mean (fun x=>(Z x)^2)-μ^2)/μ^2 := by
    unfold second
    change P.mean (fun x=>(Z x)^2)/μ^2-1=(P.mean (fun x=>(Z x)^2)-μ^2)/μ^2
    field_simp [μp.ne']
  have z := expand P Z (d*b)
  have square : P.mean (fun x=>(Z x)^2)-μ^2≤P.mean (fun x=>(Z x-d*b)^2) := by
    change P.mean _=P.mean _-(2*(d*b))*μ+(d*b)^2 at z
    nlinarith only [z,sq_nonneg (μ-d*b)]
  have q : P.mean (fun x=>(Z x-d*b)^2)=d^2*P.mean (fun x=>(Z x/d-b)^2) := by
    have e : (fun x=>(Z x-d*b)^2)=fun x=>d^2*(Z x/d-b)^2 := by
      funext x
      field_simp [dp.ne']
    rw [e,P.mean_scale]
  have μlow : (c*d)^2≤μ^2 := pow_le_pow_left₀ (mul_pos cp dp).le floor 2
  have nn : 0≤P.mean (fun x=>(Z x-d*b)^2) := P.mean_nonneg (fun x _=>sq_nonneg _)
  calc
    _ = (P.mean (fun x=>(Z x)^2)-μ^2)/μ^2 := by rw [id,abs_of_nonneg (div_nonneg w (sq_nonneg _))]
    _ ≤ P.mean (fun x=>(Z x-d*b)^2)/μ^2 := div_le_div_of_nonneg_right square (sq_nonneg _)
    _ ≤ P.mean (fun x=>(Z x-d*b)^2)/(c*d)^2 := div_le_div_of_nonneg_left nn (sq_pos_of_pos (mul_pos cp dp)) μlow
    _ = _ := by rw [q];field_simp [cp.ne',dp.ne'] <;> ring

theorem acceptedReference {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ) {d c : ℝ}
    (dp : 0<d) (cp : 0<c) (floor : c*d≤(conditioned P A).mean Z) (b : ℝ) :
    P.prob A*|second (conditioned P A) Z-1|≤P.mean (fun x=>(Z x/d-b)^2)/c^2 := by
  have a0 : 0≤P.prob A := P.mean_nonneg (fun x _=>by split <;> norm_num)
  have near := fromReference (conditioned P A) Z dp cp floor b
  apply (mul_le_mul_of_nonneg_left near a0).trans
  rw [←mul_div_assoc,conditionalIntegral]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply P.mono
  intro x _
  unfold keep
  split
  · exact le_rfl
  · exact sq_nonneg _

end LateAuxiliaryRelativeVariance
#print axioms LateAuxiliaryRelativeVariance.fromReference
#print axioms LateAuxiliaryRelativeVariance.acceptedReference
