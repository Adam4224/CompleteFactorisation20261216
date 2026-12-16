module

public import ReachedAuxiliaryFrame
import all LateAuxiliaryOrderedPivot

@[expose] public section

/-! Follow the actual auxiliary row list on the same initialized field. -/
noncomputable section
namespace ReachedAuxiliarySource

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open LateAuxiliarySchedule (Row first parentAt childAt baseCut)
open LateAuxiliaryExecutedSchedule (rest)
open LateAuxiliaryExecutedTree (FamilyTape Key SourceTape pointMode children)
open LateAuxiliaryExecutedFrame (FrameTape)
open LateAuxiliaryFloorRank (D)
open private frameLive familyLive from LateAuxiliaryOrderedPivot
open scoped Classical
set_option maxHeartbeats 5300000
set_option maxRecDepth 27000
set_option synthInstance.maxHeartbeats 500000

local instance finiteSource (j N Q r p : ℕ) : Fintype (SourceTape j N Q r p) :=
  letI := LateAuxiliaryExecutedTree.familyFinite j N Q r (rest j)
  inferInstanceAs (Fintype (FrameTape j N (first j) (D j N (first j) (.source p) Q r)
    (FamilyTape j N Q r (rest j))))

/-- Compare already available integer endpoints before invoking the bounded
prime test. No interval of candidate integers is constructed by this test. -/
def inPrimeInterval (lo hi q : ℕ) : Bool :=
  decide (lo<q ∧ q≤hi) && NativeLiteralPrimeTest.test q

theorem interval_iff (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lo hi q : ℕ) :
    inPrimeInterval lo hi q=true ↔ q.Prime ∧ lo<q ∧ q≤hi := by
  simp only [inPrimeInterval,Bool.and_eq_true,decide_eq_true_eq,NativeLiteralPrimeTest.correct rh grh]
  tauto

def withChild {α : Type*} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N q : ℕ) (s : ZMod q) (missing : α) (use : Key j N→α) : α :=
  if ok : inPrimeInterval (baseCut j N) (childAt j (first j) N) q=true then
    let h := (interval_iff rh grh _ _ _).mp ok
    use ⟨⟨q,LateAuxiliaryExecutedTree.child_of_le h.1 h.2.1 h.2.2⟩,s⟩
  else missing

private theorem withChild_eq {α : Type*} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N q : ℕ) (s : ZMod q) (missing : α) (use : Key j N→α) :
    withChild rh grh j N q s missing use =
      if ok : q∈children j (first j) N then use ⟨⟨q,ok⟩,s⟩ else missing := by
  by_cases ok : q∈children j (first j) N
  · have good := (interval_iff rh grh _ _ _).mpr (LateAuxiliaryExecutedTree.childData ⟨q,ok⟩)
    simp only [withChild,dif_pos ok,dif_pos good]
  · have no : ¬inPrimeInterval (baseCut j N) (childAt j (first j) N) q=true := by
      intro pass
      obtain ⟨pr,lo,hi⟩ := (interval_iff rh grh _ _ _).mp pass
      exact ok (LateAuxiliaryExecutedTree.child_of_le pr lo hi)
    simp only [withChild,dif_neg no,dif_neg ok]

def internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) :
    List Row → Key j N → Reader (Outcome N Word)
  | [],_ => .done .failed
  | R::rs,key =>
    if key.1.val≤parentAt j R N then
      if key.1.val≤childAt j R N then internal rh grh j N Q r F bad rs key
      else
        let child := fun (q : ℕ) (s : ZMod q) =>
          withChild rh grh j N q s (.done .failed) (internal rh grh j N Q r F bad rs)
        (ReachedAuxiliaryFrame.frame rh grh j N R (pointMode key) Q r F bad child).bind
          fun z => .done z.2
    else .done .failed

def down (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (rs : List Row) (q : ℕ) (s : ZMod q) : Reader (Outcome N Word) :=
  withChild rh grh j N q s (.done .failed) (internal rh grh j N Q r F bad rs)

theorem internal_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (rows : List Row) (key : Key j N) (pay : Outcome N Word → ℝ) :
    (internal rh grh j N Q r F bad rows key).mean pay =
      avg (fun t : FamilyTape j N Q r rows => pay (LateAuxiliaryFloorTree.internal j N Q r F bad rows key t)) := by
  induction rows generalizing key pay with
  | nil => simp only [internal,LateAuxiliaryFloorTree.internal,mean,avg_const]
  | cons R rs ih =>
    let C := FamilyTape j N Q r rs
    let K (k : Key j N) := FrameTape j N R (D j N R (pointMode k) Q r) C
    letI : Fintype C := LateAuxiliaryExecutedTree.familyFinite j N Q r rs
    letI : Nonempty C := familyLive j N Q r rs
    letI : DecidableEq (Key j N) := Classical.decEq _
    letI (k : Key j N) : Fintype (K k) := inferInstanceAs (Fintype (FrameTape j N R
      (D j N R (pointMode k) Q r) C))
    letI (k : Key j N) : Nonempty (K k) := frameLive
    letI : Nonempty (FamilyTape j N Q r (R::rs)) := familyLive j N Q r (R::rs)
    by_cases cap : key.1.val≤parentAt j R N
    · by_cases carry : key.1.val≤childAt j R N
      · simp only [internal,LateAuxiliaryFloorTree.internal,if_pos cap,if_pos carry]
        rw [ih key pay]
        exact (avg_fst (B:=∀k,K k)
          (fun t : C => pay (LateAuxiliaryFloorTree.internal j N Q r F bad rs key t))).symm
      · let next := down rh grh j N Q r F bad rs
        let book := LateAuxiliaryFloorTree.down j N Q r F bad rs
        have law (q : ℕ) (s : ZMod q) (g : Outcome N Word → ℝ) :
            (next q s).mean g = avg (fun t : C => g (book q s t)) := by
          by_cases ok : q∈children j (first j) N
          · simpa only [next,book,down,withChild_eq,LateAuxiliaryFloorTree.down,dif_pos ok] using ih ⟨⟨q,ok⟩,s⟩ g
          · simp only [next,book,down,withChild_eq,LateAuxiliaryFloorTree.down,dif_neg ok,mean,avg_const]
        let work (t : K key) := LateAuxiliaryFloorRank.run j N R (pointMode key) Q r F bad book t
        simp only [internal,LateAuxiliaryFloorTree.internal,if_pos cap,if_neg carry,mean_bind,mean]
        change (ReachedAuxiliaryFrame.frame rh grh j N R (pointMode key) Q r F bad next).mean
          (fun z => pay z.2) = avg (fun t : FamilyTape j N Q r (R::rs) => pay (work (t.2 key)))
        have active := ReachedAuxiliaryFrame.frame_mean rh grh j N R (pointMode key) Q r F bad
          next book law (fun z => pay z.2)
        simp only [ReachedAuxiliaryFrame.frame_result] at active
        rw [active]
        calc
          _ = avg (fun t : (∀k,K k) => pay (work (t key))) :=
            (avg_pi_at (A:=Key j N) (K:=K) key (fun t => pay (work t))).symm
          _ = _ := ((avg_prod (fun (_ : C) (t : ∀k,K k) => pay (work (t key)))).trans
            (avg_const C _)).symm
    · simp only [internal,LateAuxiliaryFloorTree.internal,if_neg cap,mean,avg_const]

theorem down_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    (rs : List Row) (q : ℕ) (s : ZMod q) (pay : Outcome N Word → ℝ) :
    (down rh grh j N Q r F bad rs q s).mean pay =
      avg (fun t : FamilyTape j N Q r rs => pay (LateAuxiliaryFloorTree.down j N Q r F bad rs q s t)) := by
  letI : Nonempty (FamilyTape j N Q r rs) := familyLive j N Q r rs
  by_cases ok : q∈children j (first j) N
  · simpa only [down,withChild_eq,LateAuxiliaryFloorTree.down,dif_pos ok] using
      internal_mean rh grh j N Q r F bad rs ⟨⟨q,ok⟩,s⟩ pay
  · simp only [down,withChild_eq,LateAuxiliaryFloorTree.down,dif_neg ok,mean,avg_const]

def source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) : Reader (Outcome N Word) :=
  if inPrimeInterval (baseCut j N) (parentAt j (first j) N) p=true then
    (ReachedAuxiliaryFrame.frame rh grh j N (first j) (.source p) Q r F bad
      (down rh grh j N Q r F bad (rest j))).bind fun z => .done z.2
  else .done .failed

theorem source_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N Q r p : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) (pay : Outcome N Word → ℝ) :
    (source rh grh j N Q r p F bad).mean pay =
      avg (fun t : SourceTape j N Q r p => pay (LateAuxiliaryFloorTree.source j N Q r p F bad t)) := by
  letI : Nonempty (FamilyTape j N Q r (rest j)) := familyLive j N Q r (rest j)
  letI : Nonempty (SourceTape j N Q r p) := frameLive
  by_cases ok : p.Prime ∧ baseCut j N<p ∧ p≤parentAt j (first j) N
  · simp only [source,interval_iff rh grh,LateAuxiliaryFloorTree.source,if_pos ok,mean_bind,mean]
    simpa only [ReachedAuxiliaryFrame.frame_result] using!
      ReachedAuxiliaryFrame.frame_mean rh grh j N (first j) (.source p) Q r F bad
        (down rh grh j N Q r F bad (rest j)) (LateAuxiliaryFloorTree.down j N Q r F bad (rest j))
        (down_mean rh grh j N Q r F bad (rest j)) (fun z => pay z.2)
  · simp only [source,interval_iff rh grh,LateAuxiliaryFloorTree.source,if_neg ok,mean,avg_const]

end ReachedAuxiliarySource

set_option linter.hashCommand false in
#print axioms ReachedAuxiliarySource.source_mean
