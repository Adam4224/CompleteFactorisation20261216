module

public import FairCursorProduct
public import KalaiDyadicProposal

@[expose] public section

/-! Astra 6.2. The concrete ordered rectangle list has exactly one index
per legal label. Model its finite binary draw and the unread suffix. -/
noncomputable section
namespace LiteralRectangleLabel
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiDyadicProposal KalaiFactoredBits FairKalaiIndex
open KalaiBinaryClassCursor (rectangles label legal)
open scoped BigOperators Classical

theorem distinct (K : ℕ) : (rectangles K).Nodup := by
  unfold rectangles
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    apply List.Nodup.map
    · intro a b h;exact (Prod.mk.inj h).2
    · exact List.nodup_range.filter _
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j _ _ ne
    apply List.disjoint_left.mpr
    intro v a b
    obtain ⟨x,_,hx⟩:=List.mem_map.mp a
    obtain ⟨y,_,hy⟩:=List.mem_map.mp b
    exact ne (Prod.mk.inj (hx.trans hy.symm)).1

theorem length_eq (K : ℕ) : (rectangles K).length=(labels K).card := by
  have eq : (rectangles K).toFinset=labels K := by
    ext v;obtain ⟨i,j⟩:=v;simp only [List.mem_toFinset,legal,mem_labels]
  rw [←eq,List.toFinset_card_of_nodup (distinct K)]

def draw (K b : ℕ) := mapped (choose (rectangles K).length b)
  (fun z=>z.bind (fun j => (rectangles K)[j]?))

theorem native (K b : ℕ) : fits (draw K b) (label K b) := by
  let m:=(rectangles K).length
  refine ⟨b*Nat.clog 2 m,fun w room=>?_⟩
  rw [draw,mapped,execute_bind,FairKalaiIndex.concrete _ _ w room]
  cases h : readIndex (rectangles K).length b w with
  | mk z rest charge=>cases z <;> simp [label,KalaiBinaryClassCursor.bind,KalaiBinaryClassCursor.index,h,Reader.read]

theorem atom (K b : ℕ) (v : ℕ×ℕ) (valid : v∈labels K) :
    (draw K b).mean (hit v)=cappedIndexMass (labels K).card b := by
  classical
  have mem : v∈rectangles K := by obtain ⟨i,j⟩:=v;exact legal.mpr (mem_labels.mp valid)
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp mem
  let m:=(rectangles K).length
  have pos : 0<m := i.val.zero_le.trans_lt i.isLt
  have eq (j : ℕ) (bound : j<m) :
      hit v (rectangles K)[j]?=(if j=i.val then (1:ℝ) else 0) := by
    rw [show (rectangles K)[j]? = some ((rectangles K).get ⟨j,bound⟩) from List.getElem?_eq_getElem bound]
    by_cases e : j=i.val
    · subst j;simp [hit];exact hi
    · have diff : (rectangles K).get ⟨j,bound⟩≠v :=
        fun h=>e (congrArg Fin.val ((distinct K).get_inj_iff.mp (h.trans hi.symm)))
      simp [hit,e];exact diff
  rw [draw,map_mean,FairKalaiIndex.law _ pos b]
  simp only [Option.bind_none,Option.bind_some,show hit v none=0 from by simp [hit],mul_zero,add_zero]
  have total : (∑j ∈ Finset.range m,hit v (rectangles K)[j]?)=1 := by
    calc _ = ∑j ∈ Finset.range m,if j=i.val then (1:ℝ) else 0 :=
                Finset.sum_congr rfl fun j hj=>eq j (Finset.mem_range.mp hj)
         _ = _ := by simp;exact i.isLt
  rw [total,mul_one,show m=(labels K).card from length_eq K]

end LiteralRectangleLabel
set_option linter.hashCommand false in
#print axioms LiteralRectangleLabel.atom
