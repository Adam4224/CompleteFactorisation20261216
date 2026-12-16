module

public import BitTapePanelBound
public import BitTapeEpochChance

@[expose] public section

noncomputable section
namespace BitTape.Panel
open BitXHeap (encode value)
open NativeLiteralPrimeTest (test)
open BitZFair (law readPrefix)
open BitZPrice (index)
open BitYCutoff (f)
open MeasureTheory
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

theorem index_eq {N k : ℕ} {w : Stream} (lt : k<count N)
    (h : Draw.Covers w 0 (encode (digits N) k)) : indexOf N w=k := by
  rw [indexOf,token,prefix_eq h (by simp),BitXHeap.value_encode lt]

theorem lower {P : Engine} {N k : ℕ} {S : Set Stream}
    (pos : 0<N) (no : test N=false) (lt : k<count N) (m : MeasurableSet S)
    (h : ∀ w ∈ S, (chosen P N k w).out.isSome=true) :
    (1/2:ℝ)^digits N * law.real S ≤ probability P N := by
  rw [prob_eq P pos]
  have e := Fair.withTail_mass 0 (encode (digits N) k) m
  simp only [BitXHeap.encode_length] at e
  rw [←e]
  refine measureReal_mono ?_
  intro w hw
  have eq := index_eq lt hw.1
  have tail : Fair.drop (digits N) w ∈ S := by
    have a : Fair.drop (0+(encode (digits N) k).length) w ∈ S := hw.2
    simpa using a
  simp only [Set.mem_ofPred_eq,reply,no,Bool.false_eq_true,ite_false,play,add,eq,found,Option.isSome_map]
  exact h _ tail

theorem positive (P : Engine) {N : ℕ} (one : 1<N) (correct : test N=true ↔ N.Prime) :
    0<probability P N := by
  have pos : 0<N := by omega
  cases e : test N
  case true => rw [prob_prime P pos e];exact zero_lt_one
  have np : ¬ N.Prime := by intro a;have := correct.mpr a;rw [e] at this;contradiction
  obtain ⟨d,dvd,gt,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt one).mp np
  have h : 0<count N := by unfold count;positivity
  have u := Fair.measurable_cylinder 0 (encode N.size d)
  refine lt_of_lt_of_le ?_ (lower (P:=P) pos e h u ?_)
  · rw [Fair.cylinder_mass]
    positivity
  · intro w hw
    have eq : readPrefix N.size w=encode N.size d := prefix_eq hw (by simp)
    have ok := (guessed_iff N (encode N.size d) (by simp)).mpr (by
      rw [BitXHeap.value_encode (lt.trans (Nat.lt_size_self _))]
      exact ⟨gt,lt,dvd⟩)
    simp [chosen,guess,guessed,eq,ok]

theorem zeros (xs : List Bool) :
    Thin.wins xs=true ↔ xs=List.replicate xs.length false := by
  unfold Thin.wins
  induction xs with
  | nil => simp
  | cons b xs ih => cases b <;> simp [List.replicate_succ,ih]

theorem selected (P : Engine) {N k : ℕ} (pos : 0<N) (no : test N=false)
    (gt : 0<k) (lt : k<count N) :
    (1/2:ℝ)^digits N * ((1/2:ℝ)^width P N k *
      P.chance N k) ≤ probability P N := by
  let E := P.event N k
  let x := List.replicate (width P N k) false
  have m : MeasurableSet E := P.measurable pos k
  have e := Fair.withTail_mass 0 x m
  rw [show x.length=width P N k by simp [x]] at e
  unfold Engine.chance
  rw [←e]
  apply lower pos no lt (Fair.measurable_withTail _ _ m)
  intro w hw
  have eq : readPrefix (width P N k) w=x := prefix_eq hw.1 (by simp [x])
  have ok : Thin.wins x=true := (zeros x).mpr (by simp [x])
  have j : Fair.drop (0+x.length) w ∈ E := hw.2
  rw [Nat.zero_add] at j
  simp only [chosen,ite_eq_right gt.ne',attempt,add,eq,run,ok,ite_true]
  exact j

end BitTape.Panel
#print axioms BitTape.Panel.positive
#print axioms BitTape.Panel.selected
