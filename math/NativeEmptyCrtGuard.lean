module

public import AcceptedCountTransfer

@[expose] public section

noncomputable section
namespace NativeEmptyCrtGuard
open FiniteExpectation OriginalFieldLaw
open scoped Classical
theorem removeCondition {A : Type*} (p : Law A) (S T : A→Prop) :
    1-p.prob T≤(1-p.prob S)+(1-(conditioned p S).prob T) := by
  have h := AcceptedCountTransfer.restrict_test p S T
  have s := AcceptedCountTransfer.complement p S
  have t := AcceptedCountTransfer.complement (conditioned p S) T
  have sn : 0≤p.prob (fun x=>¬S x) := p.mean_nonneg (fun _ _=>by split <;> norm_num)
  have tn : 0≤(conditioned p S).prob (fun x=>¬T x) :=
    (conditioned p S).mean_nonneg (fun _ _=>by split <;> norm_num)
  have both : 0≤(1-p.prob S)*(1-(conditioned p S).prob T) := by
    apply mul_nonneg <;> linarith
  nlinarith only [h,both]


end NativeEmptyCrtGuard
