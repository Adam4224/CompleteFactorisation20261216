module

public import BitYPublicWalk

@[expose] public section

/-! Read rational labels and return the exact sorted distinct pivot queue.
This uses the same ordered set routine as the counted sparse mount. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSparseMount BitYSparseCode
open LiteralLatePivotPhase (snapshot)
open RetainedPivotQueue (occurrences)
open BitPublicDemandClock (structural keyWidth select)
open BitPublicPivotDebit (needed)

namespace Demand

def filterBody : T :=
  let rest := T.app .self (.mk (.fst .arg) (.snd (.snd .arg)))
  .branch (.snd .arg) (.literal .nil) (.branch (lt (.fst .arg) (.fst (.snd .arg)))
    rest (.mk (.fst (.snd .arg)) rest))

def filterCost (s w : ℕ) := s*(38*w+90)+6

theorem filter_run (b : ℕ) (xs : List ℕ) (ρ : T) :
    Within filterBody (push (.pair (num b) (data id xs)) filterBody ρ)
      (data id (select b xs)) (filterCost xs.length b.size) := by
  unfold filterCost select
  induction xs with
  | nil => exact (Within.no Within.arg.right Within.literal).mono (by simp)
  | cons x xs ih =>
    let e := push (.pair (num b) (data id (x::xs))) filterBody ρ
    have h : Within .arg e (.pair (num b) (.pair (num x) (data id xs))) 2 := .arg
    have cmp := lt_run h.left h.right.left (min_le_left _ _)
    have next := Within.app Within.self (h.left.mk h.right.right) ih
    rw [List.length_cons,Nat.succ_mul,List.filter_cons]
    split
    · rename_i p
      rw [p] at cmp
      exact (h.right.yes (cmp.yes (h.right.left.mk next))).mono (by omega)
    · rename_i p
      rw [Bool.eq_false_iff.mpr p] at cmp
      exact (h.right.yes (cmp.no next)).mono (by omega)

theorem width (b : ℕ) (xs : List ℕ) :
    b.size ≤ keyWidth b xs ∧ ∀ x∈xs, x.size ≤ keyWidth b xs := by
  have all (l : List ℕ) (i : ℕ) : i ≤ l.foldl (fun w x => max w x.size) i ∧
      ∀ x∈l, x.size ≤ l.foldl (fun w x => max w x.size) i := by
    induction l generalizing i with
    | nil => simp
    | cons x l ih =>
      obtain ⟨a,c⟩ := ih (max i x.size)
      rw [List.foldl_cons]
      refine ⟨(le_max_left _ _).trans a,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact (le_max_right _ _).trans a
      exact c _ e
  exact all _ _

def body : T := .app (.lam sortBody)
  (.app (.lam filterBody) (.mk (.fst (.snd (.fst .outer)))
    (.app (.lam logBody) (.mk .arg (.literal .nil)))))
def code := T.lam (.lam (.lam (.lam body)))

def price (links length width : ℕ) := cost links+filterCost length width+sortCost length width+40

variable {k N : ℕ} (S : Schedule) (xs : Returned (LatePrivateCutoffs.raw k N))
noncomputable def bill := price (structural (snapshot xs)) (occurrences (snapshot xs)).length
  (keyWidth S.base (occurrences (snapshot xs)))

theorem run {t v : T} (hs : RSchedule S t) (hx : RRows _ xs v) (ρ : T) :
    Within body (push v body (push t (.lam body) ρ))
      (data id (needed (k:=k) (N:=N) S xs)) (bill S xs) := by
  let labels := occurrences (snapshot xs)
  let w := keyWidth S.base labels
  have len := List.length_filter_le (fun p : ℕ => decide (S.base<p)) labels
  have sm : (select S.base labels).length ≤ labels.length := len
  have bw := (width S.base labels).1
  have l (x : ℕ) (h : x∈select S.base labels) : (id x).size≤w :=
    (width S.base labels).2 _ (List.mem_filter.mp h).1
  let z := push v body (push t (.lam body) ρ)
  have a : Within .arg z v 2 := .arg
  have b : Within (.fst (.snd (.fst .outer))) z (num S.base) 6 := by
    rw [← (show t.right.left=num S.base from hs.2.1)]
    exact Within.outer.left.snd.fst
  have h := Within.app Within.lam (a.mk (Within.literal (y:=.nil))) (log_walk xs hx z)
  have f := Within.app Within.lam (b.mk h) (filter_run S.base labels z)
  have s := Within.app Within.lam f (order_run id Function.injective_id _ l z)
  have hneeded : needed (k:=k) (N:=N) S xs = SparseOrderedColumns.ordered id (select S.base labels) :=
    (BitPublicDemandClock.order N.size S.base labels).agrees
  rw [hneeded]
  refine s.mono ?_
  change _ ≤ price _ labels.length w
  have filt : filterCost labels.length S.base.size ≤ filterCost labels.length w := by
    unfold filterCost
    gcongr
  have sort : sortCost (select S.base labels).length w ≤ sortCost labels.length w := by
    unfold sortCost
    gcongr
  unfold price
  omega

abbrev Rule := Arrow RN fun {k} => Arrow RN fun {N} => Arrow RSchedule fun _ =>
  Arrow (RRows (LatePrivateCutoffs.raw k N)) fun _ => RL RN

theorem realizes (ρ : T) : Realizes Rule (@needed) code ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  intro S t hs
  apply Realizes.lam
  intro xs v hx
  exact ⟨_,(run S xs hs hx _).value,represents (num ∘ id) _ (fun _ => rfl)⟩

theorem counted {a b c d t v ρ : T} {i j l m : ℕ}
    (hk : Within a ρ (num k) i) (hn : Within b ρ (num N) j)
    (hs : Within c ρ t l) (hx : Within d ρ v m)
    (st : RSchedule S t) (xv : RRows _ xs v) :
    Within (.app (.app (.app (.app code a) b) c) d) ρ
      (data id (needed (k:=k) (N:=N) S xs)) (i+j+l+m+bill S xs+8) := by
  exact (Within.app (Within.app (Within.app (Within.app .lam hk .lam) hn .lam) hs .lam)
    hx (run S xs st xv _)).mono (by omega)

end Demand
end BitYPublic
#print axioms BitYPublic.Demand.realizes
#print axioms BitYPublic.Demand.counted
