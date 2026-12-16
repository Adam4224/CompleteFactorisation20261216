module

public import PhysicalEarlyDeterministicMoments
public import PhysicalLateCountArithmetic

@[expose] public section

/-! Astra 6.2. Turning the printed joint first moment and tight bias tail into a half-tail about the actual mean. -/
noncomputable section
namespace PhysicalDeterministicHalf
open Real FiniteExpectation PhysicalJointPrimeMoments PhysicalLateCountArithmetic
open scoped Classical
theorem firstRange : 1≤first ∧ first≤4/3:=by
  have lower:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)
  have upper:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
  rw [show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,log_inv] at lower
  rw [show (4/3:ℝ)⁻¹=3/4 by norm_num] at lower
  unfold first
  constructor <;> linarith only [lower,upper]

theorem raw {Ω : Type*} (P : Law Ω) (X b : Ω→ℝ) {c : ℝ} (cp : 0<c)
    (mean : |P.mean X/c-first|≤1/100) (band : ∀z∈P.support,1≤b z ∧ b z≤134/100) :
    P.prob (fun z=>P.mean X/2< |X z-P.mean X|)≤P.mean (fun z=>exceeds (c/20) (X z-c*b z)):=by
  have a:=abs_le.mp mean
  have lo:=(le_div_iff₀ cp).mp (show 99/100≤P.mean X/c by linarith only [a.1,firstRange.1])
  have hi:=(div_le_iff₀ cp).mp (show P.mean X/c≤4/3+1/100 by linarith only [a.2,firstRange.2])
  apply P.mono
  intro z hz
  change (if P.mean X/2< |X z-P.mean X| then (1:ℝ) else 0)≤exceeds (c/20) (X z-c*b z)
  unfold exceeds
  by_cases flag : c/20< |X z-c*b z|
  · rw [if_pos flag];split <;> norm_num
  · have a:=abs_le.mp (le_of_not_gt flag)
    have l:=mul_le_mul_of_nonneg_left (band z hz).1 cp.le
    have u:=mul_le_mul_of_nonneg_left (band z hz).2 cp.le
    have bnd : |X z-P.mean X|≤P.mean X/2:=(abs_le.mpr ⟨by linarith only [a.1,l,hi,cp],by linarith only [a.2,u,lo,cp]⟩)
    rw [if_neg (not_lt.mpr bnd),if_neg flag]
theorem both {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (X b : Ω→ℝ) {c E : ℝ} (cp : 0<c)
    (half : 1/2≤P.prob A) (mean : |P.mean X/c-first|≤1/100)
    (mean' : |(OriginalFieldLaw.conditioned P A).mean X/c-first|≤1/100)
    (band : ∀z∈P.support,1≤b z ∧ b z≤134/100)
    (cost : P.mean (fun z=>exceeds (c/20) (X z-c*b z))≤E) :
    let K:=OriginalFieldLaw.conditioned P A
    P.prob (fun z=>P.mean X/2< |X z-P.mean X|)≤E ∧
    K.prob (fun z=>K.mean X/2< |X z-K.mean X|)≤2*E:=by
  intro K
  let fail:=fun z=>c/20< |X z-c*b z|
  have h:=AcceptedCountTransfer.restrict_test P A fail
  have nn : 0≤K.prob fail:=K.mean_nonneg (fun _ _=>by split <;> norm_num)
  have p:=mul_le_mul_of_nonneg_right half nn
  have r : P.prob fail≤E:=cost
  have cut : K.mean (fun z=>exceeds (c/20) (X z-c*b z))≤2*E:=by
    change K.prob fail≤2*E
    linarith only [p,h,r]
  exact ⟨(raw P X b cp mean band).trans cost,(raw K X b cp mean'
    (fun z h=>band z (PhysicalPrimeSetupTransfer.supported P A h))).trans cut⟩
end PhysicalDeterministicHalf
#print axioms PhysicalDeterministicHalf.raw
