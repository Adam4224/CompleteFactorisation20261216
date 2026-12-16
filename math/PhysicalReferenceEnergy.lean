module

public import PhysicalSourceReferenceTail
public import Batteries.Tactic.OpenPrivate
import all FifthOwnFieldCount

@[expose] public section

/-! Astra 6.2. A shrinking relative square error on the whole coefficient draw, including exhaustion. -/
noncomputable section
namespace PhysicalReferenceEnergy
open Real Finset FifthOwnFieldCount
open private vectorAdd vectorScale from FifthOwnFieldCount
open scoped Classical BigOperators
set_option maxHeartbeats 1600000

theorem centered {X : Type*} (S : Finset X) (u d : X→ℝ) (B : X→Prop) (C a : ℝ)
    (cp : 0≤C) (ap : 0≤a) (positive : ∀x∈S,0≤d x)
    (site : ∀x∈S,0≤u x ∧ u x≤C*d x ∧ (¬B x → |u x-d x|≤a*d x)) :
    |(∑x∈S,u x)-∑x∈S,d x|≤a*(∑x∈S,d x)+(C+1)*∑x∈S,d x*(if B x then 1 else 0):=by
  have one (x) (h : x∈S) : |u x-d x|≤a*d x+(C+1)*(d x*(if B x then 1 else 0)):=by
    obtain ⟨lo,hi,fit⟩:=site x h
    by_cases b : B x
    · rw [if_pos b,mul_one,abs_le]
      constructor <;> nlinarith only [lo,hi,positive x h,mul_nonneg ap (positive x h),mul_nonneg cp (positive x h)]
    · simpa only [if_neg b,mul_zero,add_zero] using fit b
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _≤∑x∈S,(a*d x+(C+1)*(d x*(if B x then 1 else 0))):=sum_le_sum one
       _=_:=by rw [sum_add_distrib,mul_sum,mul_sum]

theorem full {σ j d : ℕ} (big : 64≤j) (sp : 0<σ) (dim : d≤j)
    (S C θ η : ℝ) (S0 : 0≤S) (C0 : 0≤C)
    (Z U R W : (Fin d→ℤ)→ℝ)
    (total : ∀x,Z x=U x+R x) (W0 : ∀x,0≤W x) (Wu : ∀x,W x≤(C+1)*S)
    (near : ∀x,|U x-S|≤θ*S+W x)
    (signed : finiteMean σ j d (fun x=>(R x)^2)≤3*η*S^2)
    (rare : finiteMean σ j d W≤η*S) (exhaust : 2*exp (-((j:ℝ)^10))≤η) :
    DyadicCoefficientDraw.tape σ j d (fun xs=>(DyadicSearchLaw.completed Z xs-S)^2)≤
      (4*θ^2+4*(C+1)*η+7*η)*S^2 := by
  have jp : 0<j:=by omega
  have each (x : Fin d→ℤ) : (Z x-S)^2≤4*(θ*S)^2+4*((C+1)*S)*W x+2*(R x)^2:=by
    have a:=pow_le_pow_left₀ (abs_nonneg _) (near x) 2
    rw [sq_abs] at a
    have w:=mul_le_mul_of_nonneg_right (Wu x) (W0 x)
    rw [total]
    nlinarith only [a,w,sq_nonneg (θ*S-W x),sq_nonneg (U x-S-R x)]
  have summed:=meanMono sp jp _ _ each
  rw [meanAdd,meanAdd,meanScale σ j d (4*((C+1)*S)) W,meanScale σ j d 2 (fun x=>(R x)^2)] at summed
  have one:=completionLeOne (d:=d) sp jp
  have cons : finiteMean σ j d (fun _=>4*(θ*S)^2)≤4*(θ*S)^2:=by
    rw [show (fun _ : Fin d→ℤ=>4*(θ*S)^2)=(fun _=> (4*(θ*S)^2)*1) by funext;ring,meanScale]
    exact mul_le_of_le_one_right (by positivity) one
  have w:=mul_le_mul_of_nonneg_left rare (show 0≤4*((C+1)*S) by positivity)
  let H:=fun xs=>DyadicSearchLaw.completed (fun _ : Fin d→ℤ=>(1:ℝ)) xs
  let loss:=fun xs=>1-H xs
  have failed : DyadicCoefficientDraw.tape σ j d loss≤η:=by
    have eq : loss=(fun xs=>(1:ℝ)+(-1)*H xs):=by funext;dsimp [loss];ring
    rw [eq,vectorAdd,vectorConst,vectorScale]
    have debt:=exhaustionBound σ j d big sp dim
    change 1+(-1)*finiteMean σ j d (fun _=>1)≤η
    linarith only [debt,exhaust]
  have all (xs) : (DyadicSearchLaw.completed Z xs-S)^2=
      DyadicSearchLaw.completed (fun x=>(Z x-S)^2) xs+S^2*loss xs:=by
    dsimp only [loss,H,DyadicSearchLaw.completed]
    by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
    · simp only [if_pos h,sub_self,mul_zero,add_zero]
    · simp only [if_neg h,sub_zero,mul_one,zero_add,zero_sub,even_two.neg_pow]
  simp_rw [all]
  rw [vectorAdd,vectorScale]
  change finiteMean σ j d (fun x=>(Z x-S)^2)+_≤_
  have exhausted:=mul_le_mul_of_nonneg_left failed (sq_nonneg S)
  nlinarith only [summed,cons,w,signed,exhausted]

end PhysicalReferenceEnergy
#print axioms PhysicalReferenceEnergy.centered
#print axioms PhysicalReferenceEnergy.full
