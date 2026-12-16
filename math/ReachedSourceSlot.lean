module

public import LateNumericPrivateDriver
public import LatePrivateArray
public import ReachedProductMeanDraft
import all MainPrivateQuotaRun

@[expose] public section

/-! Astra 6.2. Once the five screens have returned a launch, the next source
draw is indexed by the factor list the program has just produced. For every
outcome test the reached draw has the marginal of the original slot book. -/
noncomputable section
namespace ReachedSourceSlot
open MainPrivateStoppedDriver MainPrivateScreenScan MainPrivateScreenReports
open LateAddressedSlots
open PrivateAddressedSlots (BoundedNorm)
open PrivateWordProduct (Records)
open PrivateVirtualUniform
open private launch_state from MainPrivateQuotaRun
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def reply {N : ℕ} (X : LateAddressedSlots.Source N) (a : ℕ) (fs : SmallPart.Factors)
    (counts : Counts) (bits : X.Coins fs) : SlotReply N Records :=
  match X.run fs bits with
  | .failed => .discarded counts
  | .factor d good => .halted (.factor ⟨d,good⟩)
  | .row rows =>
    if PrivateCheckedPhysicalRow.defect N X.Q X.r a fs (.row rows)
    then .discarded counts else .retained (bumpRow counts) rows

variable {k raw u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : LateAddressedSlots.Source (u*v)) (book : ArrayBook k X raw) (caps : Caps)

theorem launch_result (i : Fin raw) (a : BoundedNorm (u*v)) (cop : a.val.val.Coprime (u*v))
    (screen : Screen k (u*v)) (used reached : Counts)
    (good : launchable (u*v) (endState k a screen))
    (scanned : scan caps (LatePrivateReports.reports k (u*v) screen) printedOrder used
      (initial a.val.val a.property) = .launch reached (endState k a screen) good)
    (rest : SourceBook k X) :
    LateNumericPrivateDriver.attemptNat X (Function.update book i (screen,rest)) caps i.val used a.val.val =
      reply X a.val.val (endState k a screen).factors reached (rest (a,screen)) := by
  have bounded : a.val.val≤u*v := Nat.le_of_lt_succ a.val.isLt
  have key : (⟨⟨a.val.val,Nat.lt_succ_of_le bounded⟩,a.property⟩ : BoundedNorm (u*v))=a := rfl
  have fetched : fetch (Function.update book i (screen,rest)) i.val = (screen,rest) :=
    (fetch_known _ i).trans (Function.update_self i _ _)
  simp only [LateNumericPrivateDriver.attemptNat,if_pos cop,dif_pos a.property,
    fetched,scanned,dif_pos (And.intro a.property bounded),key,if_pos rfl]
  unfold checkedReply listResult reply
  dsimp only
  cases _eq : X.run (endState k a screen).factors (rest (a,screen)) with
  | failed | factor => rfl
  | row rows =>
    by_cases defect : PrivateCheckedPhysicalRow.defect (u*v) X.Q X.r a.val.val
        (endState k a screen).factors (.row rows) <;> simp [defect]

theorem launch_law (i : Fin raw) (a : BoundedNorm (u*v)) (cop : a.val.val.Coprime (u*v))
    (screen : Screen k (u*v)) (used reached : Counts) (st : State a.val.val)
    (good : launchable (u*v) st)
    (scanned : scan caps (LatePrivateReports.reports k (u*v) screen) printedOrder used
      (initial a.val.val a.property) = .launch reached st good)
    (event : SlotReply (u*v) Records → Prop) :
    prob (fun rest : SourceBook k X => event (LateNumericPrivateDriver.attemptNat X
      (Function.update book i (screen,rest)) caps i.val used a.val.val)) =
    prob (fun bits : X.Coins st.factors => event (reply X a.val.val st.factors reached bits)) := by
  have same : st=endState k a screen := launch_state _ _ _ _ _ scanned
  subst st
  let pay := fun bits : X.Coins (endState k a screen).factors =>
    event (reply X a.val.val (endState k a screen).factors reached bits)
  have select := prob_pi_at (A:=fun key : BoundedNorm (u*v) × Screen k (u*v) =>
    X.Coins (endState k key.1 key.2).factors) (a,screen) pay
  have point := launch_result X book caps i a cop screen used reached good scanned
  simp_rw [point]
  change prob (fun rest : SourceBook k X => pay (rest (a,screen))) = prob pay
  exact (congrArg (fun F : Fintype (SourceBook k X) => @prob _ F
    (fun rest => pay (rest (a,screen)))) (Subsingleton.elim _ _)).trans select

theorem launch_mean (i : Fin raw) (a : BoundedNorm (u*v)) (cop : a.val.val.Coprime (u*v))
    (screen : Screen k (u*v)) (used reached : Counts) (st : State a.val.val)
    (good : launchable (u*v) st)
    (scanned : scan caps (LatePrivateReports.reports k (u*v) screen) printedOrder used
      (initial a.val.val a.property) = .launch reached st good)
    (pay : SlotReply (u*v) Records → ℝ) :
    ReachedProductMeanDraft.avg (fun rest : SourceBook k X => pay (LateNumericPrivateDriver.attemptNat X
      (Function.update book i (screen,rest)) caps i.val used a.val.val)) =
    ReachedProductMeanDraft.avg (fun bits : X.Coins st.factors => pay (reply X a.val.val st.factors reached bits)) := by
  have same : st=endState k a screen := launch_state _ _ _ _ _ scanned
  subst st
  simp_rw [launch_result X book caps i a cop screen used reached good scanned]
  let P := fun bits : X.Coins (endState k a screen).factors => pay (reply X a.val.val _ reached bits)
  have coord := ReachedProductMeanDraft.avg_pi_at (K:=fun key : BoundedNorm (u*v) × Screen k (u*v) =>
    X.Coins (endState k key.1 key.2).factors) (a,screen) P
  exact (congrArg (fun F : Fintype (SourceBook k X) => @ReachedProductMeanDraft.avg _ F
    (fun rest => P (rest (a,screen)))) (Subsingleton.elim _ _)).trans coord

end ReachedSourceSlot
set_option linter.hashCommand false in
#print axioms ReachedSourceSlot.launch_law
