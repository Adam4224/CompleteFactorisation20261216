module

public import PhysicalEarlyDeterministicMoments
public import SameFieldMeasure

@[expose] public section

/-! Astra 6.2. Consequences of the moments at a single true joint mean, for arbitrary
events on the same marked field. -/
noncomputable section
namespace PhysicalMomentSelection
open Real FiniteExpectation OriginalFieldLaw PhysicalJointPrimeMoments
open PhysicalEarlyDeterministicMoments (Fits)
open scoped Classical

theorem constants : 1≤first ∧ first≤4/3 := by
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
  rw [show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,log_inv] at a
  unfold first
  norm_num at a b ⊢
  constructor <;> linarith only [a,b]

theorem bounds {Ω : Type*} (P : Law Ω) (X : Ω→ℝ) {c : ℝ} (cp : 0<c)
    (fit : Fits P X c (1/100)) :
    0<P.mean X ∧ P.mean X≤2*c ∧ P.mean (fun x=>(X x)^2)≤(2*c)^2 ∧
      P.mean (fun x=>(X x)^2)/(P.mean X)^2≤2 := by
  obtain ⟨one,two,ratio⟩:=fit
  have lo := (abs_le.mp one).1
  have hi := (abs_le.mp one).2
  have sqhi := (abs_le.mp two).2
  have rat := (abs_le.mp ratio).2
  have f := constants
  have mainPos : 0<P.mean X/c := by linarith only [f.1,lo]
  have upper : P.mean X/c≤2 := by linarith only [f.2,hi]
  have upper2 : P.mean (fun x=>(X x)^2)/c^2≤4 := by
    unfold second at sqhi
    linarith only [sqhi]
  have norm : second/first^2≤4/3 := by
    apply (div_le_iff₀ (sq_pos_of_pos firstPos)).mpr
    unfold second
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) f.1 2
    nlinarith only [h]
  exact ⟨(div_pos_iff_of_pos_right cp).mp mainPos,(div_le_iff₀ cp).mp upper,
    ((div_le_iff₀ (sq_pos_of_pos cp)).mp upper2).trans_eq (by ring),by linarith only [rat,norm]⟩

theorem debit {Ω : Type*} (P : Law Ω) (X Y : Ω→ℝ) (B : Ω→Prop) {c η : ℝ}
    (cp : 0<c) (fit : Fits P X c (1/100))
    (nonneg : ∀x∈P.support,0≤X x) (sub : ∀x∈P.support,Y x≤X x)
    (tail : P.prob (fun x=>P.mean X/2 < |X x-P.mean X|)≤η) :
    P.mean (keep B Y)≤3*c*P.prob B+sqrt η*(2*c) := by
  classical
  have b := bounds P X cp fit
  let T := fun x=>P.mean X/2 < |X x-P.mean X|
  have covered : P.mean (keep B Y)≤P.mean (keep B X) := by
    apply P.mono
    intro x hx
    by_cases h:B x <;> simp only [keep,h,if_true,if_false,le_refl]
    exact sub x hx
  refine covered.trans (SameFieldMeasure.badSelection P B T X (by positivity) (by positivity) nonneg ?_ tail b.2.2.1)
  intro x _hx good
  have small : |X x-P.mean X|≤P.mean X/2 := le_of_not_gt good
  linarith only [(abs_le.mp small).2,b.2.1]

end PhysicalMomentSelection
set_option linter.hashCommand false in
#print axioms PhysicalMomentSelection.debit
