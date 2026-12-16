module

public import FairCursorProduct

@[expose] public section

/-! Astra 6.2. The actual numerator/denominator coin, including rejected
words and its unread suffix, followed by a stopped computation. -/
noncomputable section
namespace FairRootThinning
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct FairKalaiIndex
open KalaiFactoredBits

def after (s m b : ℕ) (rest : Reader (Option α)) : Reader (Option α) :=
  (choose m b).bind fun z=> match z with
  | none => .done none
  | some i => if i<s then rest else .done none

def physical (s m b : ℕ) (k : Cursor (Option α)) : Cursor (Option α) :=
  fun bits=>let coin:=KalaiExactCoin.execute s m b bits
    match coin.value with
    | some true=>k coin.remaining
    | _=>(none,coin.remaining)

theorem next {r : Reader (Option α)} {p : Cursor (Option α)} (hr : fits r p) (s m b : ℕ) :
    fits (after s m b r) (physical s m b p) := by
  let ind : Cursor (Option ℕ) := fun w=>((readIndex m b w).value,(readIndex m b w).remaining)
  have first : fits (choose m b) ind := ⟨_,FairKalaiIndex.concrete m b⟩
  let cont : Option ℕ→Cursor (Option α) := fun z=>match z with
    | none=>pureValue none | some i=>if i<s then p else pureValue none
  have same : physical s m b p = chain ind cont := by
    funext w
    rw [physical,←readIndex_asCoin]
    cases h : readIndex m b w with
    | mk z tail cost =>
      cases z with
      | none=>simp [ind,cont,chain,pureValue,asCoin,h]
      | some i=>by_cases valid : i<s <;> simp [ind,cont,chain,pureValue,asCoin,h,valid]
  rw [same]
  apply bind_fits (choose m b) ind first
  intro z
  cases z with
  | none=>exact pure_fits _
  | some i=>by_cases h : i<s <;> simp only [cont,h,if_pos,if_neg] <;> first | exact hr | exact pure_fits _

theorem atom (r : Reader (Option α)) (s m b : ℕ) (pos : 0<m) (under : s≤m) (x : α) :
    (after s m b r).mean (hit x)=(s:ℝ)*cappedIndexMass m b*r.mean (hit x) := by
  classical
  rw [after,mean_bind,FairKalaiIndex.law _ pos b]
  have empty : (Reader.done (none:Option α)).mean (hit x)=0 := by simp [mean,hit]
  simp only [empty,mul_zero,add_zero]
  have pick (i : ℕ) :
      (if i<s then r else .done none).mean (hit x) =
      (if i<s then r.mean (hit x) else 0) := by by_cases h : i<s <;> simp [h,empty]
  simp_rw [pick]
  have filtered : (Finset.range m).filter (fun i=>i<s)=Finset.range s := by
    ext i;simp only [Finset.mem_filter,Finset.mem_range];omega
  rw [←Finset.sum_filter,filtered,Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

end FairRootThinning
set_option linter.hashCommand false in
#print axioms FairRootThinning.atom
