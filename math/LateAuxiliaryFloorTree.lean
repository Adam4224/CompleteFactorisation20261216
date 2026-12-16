module

public import LateAuxiliaryFloorChildren
public import LateAuxiliaryExecutionArithmetic

@[expose] public section

/-! Astra 6.2. One arithmetic rank decoder throughout an auxiliary field.
The schedule may carry the same request several levels. For each row
list a single permutation handles every reached key simultaneously. -/
noncomputable section
namespace LateAuxiliaryFloorTree
open Filter Finset FifthIncoming LateAuxiliarySchedule LateAuxiliaryExecutedTree
open LateAuxiliaryExecutedSchedule (rest)
open LateAuxiliaryExecutedFrame (FrameTape)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 27000
set_option synthInstance.maxSize 4800

def internal {n : ℕ} (j N Q r : ℕ) (F : FieldIncidences.Form n) (bad : ℤ) :
    (rs : List Row)→Key j N→FamilyTape j N Q r rs→Outcome N Word
  | [],_,_=>.failed
  | R::rs,k,bits=>
    if k.1.val≤parentAt j R N then
      if k.1.val≤childAt j R N then internal j N Q r F bad rs k bits.1
      else LateAuxiliaryFloorRank.run j N R (pointMode k) Q r F bad
        (fun q s t=>if h:q∈children j (first j) N then internal j N Q r F bad rs ⟨⟨q,h⟩,s⟩ t else .failed)
        (bits.2 k)
    else .failed

def down {n : ℕ} (j N Q r : ℕ) (F : FieldIncidences.Form n) (bad : ℤ)
    (rs : List Row) (q : ℕ) (s : ZMod q) (bits : FamilyTape j N Q r rs) : Outcome N Word :=
  if h:q∈children j (first j) N then internal j N Q r F bad rs ⟨⟨q,h⟩,s⟩ bits else .failed

def source {n : ℕ} (j N Q r p : ℕ) (F : FieldIncidences.Form n) (bad : ℤ) (bits : SourceTape j N Q r p) :=
  if p.Prime ∧ baseCut j N<p ∧ p≤parentAt j (first j) N then
    LateAuxiliaryFloorRank.run j N (first j) (.source p) Q r F bad (down j N Q r F bad (rest j)) bits
  else .failed

variable {j N Q r n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
variable (hq : Q∈fieldPrimes (fieldHeight j N)) (hr : r∈offsets (fieldHeight j N))
variable (height : 16≤fieldHeight j N)

include height in
theorem box (R : Row) : 16≤fieldHeight j N*widthAt j R N :=
  height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2)))

include hq hr height in
theorem coupled (rows : List Row) :
    ∃ e : Equiv.Perm (FamilyTape j N Q r rows),∀k t,
      internal j N Q r F bad rows k t=runInternal j N Q r F bad rows k (e t) := by
  induction rows with
  | nil => exact ⟨Equiv.refl _,fun _ _=>rfl⟩
  | cons R rs ih =>
    obtain ⟨E,eq⟩:=ih
    have matchChild (q : ℕ) (s : ZMod q) (t : FamilyTape j N Q r rs) :
        down j N Q r F bad rs q s t=descend j N Q r F bad rs q s (E t) := by
      unfold down descend
      split
      · exact eq _ _
      · rfl
    have frames (k : Key j N) := LateAuxiliaryFloorChildren.frame j N R (pointMode k) Q r F bad
      (down j N Q r F bad rs) (descend j N Q r F bad rs) E matchChild (childData k.1).1.pos hq hr (box height R)
    choose P reach using frames
    let all : Equiv.Perm (FamilyTape j N Q r (R::rs)) := Equiv.prodCongr E (Equiv.piCongrRight P)
    refine ⟨all,fun k t=>?_⟩
    have firstEq : (all t).1=E t.1 := rfl
    have secondEq : (all t).2 k=P k (t.2 k) := rfl
    by_cases inside : k.1.val≤parentAt j R N
    · by_cases carry : k.1.val≤childAt j R N
      · simpa only [internal,runInternal,if_pos inside,if_pos carry,firstEq] using eq k t.1
      · simpa only [internal,runInternal,if_pos inside,if_neg carry,secondEq,down,descend] using! reach k (t.2 k)
    · simp only [internal,runInternal,if_neg inside]

include hq hr height in
theorem sourceLaw (p : ℕ) :
    ∃ E : Equiv.Perm (SourceTape j N Q r p),∀ bits,
      source j N Q r p F bad bits=LateAuxiliaryExecutedTree.source j N Q r p F bad (E bits) := by
  by_cases ok : p.Prime ∧ baseCut j N<p ∧ p≤parentAt j (first j) N
  · obtain ⟨E,eq⟩:=coupled F bad hq hr height (rest j)
    have tr (q : ℕ) (s : ZMod q) (t : FamilyTape j N Q r (rest j)) :
        down j N Q r F bad (rest j) q s t=descend j N Q r F bad (rest j) q s (E t) := by
      unfold down descend
      split
      · exact eq _ _
      · rfl
    obtain ⟨perm,agree⟩:=LateAuxiliaryFloorChildren.frame j N (first j) (.source p) Q r F bad
      (down j N Q r F bad (rest j)) (descend j N Q r F bad (rest j)) E tr ok.1.pos hq hr (box height _)
    exact ⟨perm,fun b=>by simpa only [source,LateAuxiliaryExecutedTree.source,if_pos ok] using! agree b⟩
  · exact ⟨Equiv.refl _,fun _=>by simp only [source,LateAuxiliaryExecutedTree.source,if_neg ok]⟩

theorem eventual {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀ (Q r : ℕ), (Q ∈ fieldPrimes (fieldHeight j N)) → (r ∈ offsets (fieldHeight j N)) →
      ∀(n p : ℕ) (F : FieldIncidences.Form n) (bad : ℤ) (test : Outcome N Word→Prop),
      Nat.card {w : SourceTape j N Q r p // test (source j N Q r p F bad w)} =
      Nat.card {w : SourceTape j N Q r p // test (LateAuxiliaryExecutedTree.source j N Q r p F bad w)} := by
  filter_upwards [(AuxiliaryFieldGeometry.heightTop (du j) (LateAuxiliaryExecutionArithmetic.auxDegree late).1).eventually_ge_atTop 16]
    with N size
  intro Q r hQ hr n p F bad test
  obtain ⟨E,eq⟩:=sourceLaw F bad hQ hr size p
  exact Nat.card_congr (E.subtypeEquiv (fun w=>by rw [eq w]))

end LateAuxiliaryFloorTree
set_option linter.hashCommand false in
#print axioms LateAuxiliaryFloorTree.eventual
