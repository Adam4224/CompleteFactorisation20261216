module

public import ReachedInternalLiveDraft
public import SmallFactorStreamedTrials
public import RetainedPivotQueue
public import Batteries.Tactic.OpenPrivate
import all RetainedPivotQueue

@[expose] public section

/-! Build the ordered distinct child requests from the accepted factor list
and execute them on one suffix. Stop at the first failure or divisor. -/
namespace BitPrivateChildrenInput

open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthPrintedGateWiring (Report)
open MainInternalChildLoop (Outcome ordered labels)
open MainInternalRequestLoop (Word)
open MainInternalRecognizedSearch (ledgerExponent needsChild)
open SmallFactorStreamedTrials (Input ret thenRead transform)
open private members from RetainedPivotQueue
set_option maxHeartbeats 850000

def needed (bad : ℤ) (fs : SmallPart.Factors) (q : ℕ) : Bool :=
  decide (bad % (q : ℤ) ≠ 0 ∧ ledgerExponent q fs % 2 = 1)

theorem needed_eq (bad : ℤ) (fs : SmallPart.Factors) (q : ℕ) :
    needed bad fs q = needsChild bad fs q := by
  apply Bool.eq_iff_iff.mpr
  simp only [needed, needsChild, decide_eq_true_iff, Int.dvd_iff_emod_eq_zero]

def childList (base : ℕ) (bad : ℤ) (fs : SmallPart.Factors) : List ℕ :=
  (((fs.map Prod.fst).filter fun q => decide (base < q) && needed bad fs q).mergeSort
    (· ≤ ·)).destutter (· < ·)

theorem child_list (base : ℕ) (bad : ℤ) (fs : SmallPart.Factors) :
    childList base bad fs = ordered base bad fs := by
  have sorted : (childList base bad fs).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp (List.isChain_destutter _ _)
  have rightSort : (ordered base bad fs).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (sorted.imp Nat.le_of_lt) rightSort
  apply (List.perm_ext_iff_of_nodup (sorted.imp Nat.ne_of_lt) (Finset.sort_nodup _ _)).mpr
  intro q
  simp only [childList, ordered, labels]
  rw [members q _ (List.pairwise_mergeSort' _ _), (List.mergeSort_perm _ _).mem_iff]
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_iff, needed_eq,
    List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_image, List.mem_toFinset]

def children {N : ℕ} (child : ℕ → Input (Outcome N Word)) :
    ℕ → List ℕ → Input (Outcome N (List Word))
  | _, [] => ret (.row [])
  | 0, _ :: _ => ret .failed
  | m+1, q :: qs => thenRead (child q) fun out =>
      match out with
      | .failed => ret .failed
      | .factor d h => ret (.factor d h)
      | .row w => transform (children child m qs) (ReachedFloorTrialDraft.prependWord w)

theorem children_eq {N : ℕ} (child : ℕ → Reader (Outcome N Word))
    (m : ℕ) (qs : List ℕ) :
    children (fun q => (child q).read) m qs =
      (ReachedFloorTrialDraft.childrenReader child m qs).read := by
  induction m generalizing qs with
  | zero => cases qs <;> rfl
  | succ m ih =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      rw [children, ReachedFloorTrialDraft.childrenReader, SmallFactorStreamedTrials.read_bind]
      apply congrArg (thenRead (child q).read)
      funext out
      cases out with
      | failed => rfl
      | factor d h => rfl
      | row w =>
        rw [SmallFactorStreamedTrials.read_bind, ←ih]
        rfl

def descend {N : ℕ} (base room : ℕ) (bad : ℤ) (child : ∀ q : ℕ, ZMod q → Input (Outcome N Word))
    (v : ℕ × ℕ) (a : Report) : Input (Outcome N (List Word)) :=
  children (fun q => child q (FifthSourceIncidence.pointSlope q v)) room (childList base bad a.factors)

theorem descend_eq {N : ℕ} (k : ℕ) (bad : ℤ)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (v : ℕ × ℕ) (a : Report) :
    descend (2^LateInternalGeometry.lower k N) (LateInternalStopped.childrenRoom N) bad
      (fun q s => (child q s).read) v a = (ReachedInternalLiveDraft.descendList k N bad child v a).read := by
  unfold descend ReachedInternalLiveDraft.descendList
  rw [child_list, children_eq]
  rfl

end BitPrivateChildrenInput

set_option linter.hashCommand false in
#print axioms BitPrivateChildrenInput.descend_eq
