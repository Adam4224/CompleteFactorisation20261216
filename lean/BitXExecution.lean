module

public import BitXHeapInvocation
public import BitXCursorProgram

@[expose] public section

/-! The end-to-end statement at the heap boundary. A single fixed program
must implement the numerical prefix detector. In particular the same
program must work for every cutoff, independently of the comparison word.
The implementation premise is isolated in 'Executes'. -/
namespace BitXExecution
open BitXHeap BitXStop BitXCursor
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open PrintedDovetailRound (Factor)

variable {r l : ℕ} (P : Program r l) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

def Executes : Prop := ∀ k N : ℕ, 15 ≤ k → 1 < N →
    ∃ entered, Inspects (step P) entered (inspectNat k N rh grh) ∧
      entered [] (start P N k)

structure Run (N k : ℕ) (w : Word) (a : Option (Factor N)) (tail : Word)
    (tr : List (Option Bool)) : Prop where
  path : Path (step P) (start P N k) tr (a.map Subtype.val)
  split : w = coins tr ++ tail
  reads : (coins tr).length ≤ tr.length
  event : ∀ f, (invocation P N k f).Completes w a tail tr
  cut : ∀ f m, let b := runRAM P N k f w m
    b.bill = ⟨min f tr.length,(coins (tr.take f)).length,
      if tr.length ≤ f then a.map Subtype.val else none⟩ ∧
    b.tail = coins (tr.drop f) ++ tail ∧
    b.log.price r (width N k f) ≤ Q r N.size k.size f.size +
      (1 + min f tr.length) * D r (N.size + k.size + f.size + 1)

theorem run_of_path {N k : ℕ} {w tail : Word} {a : Option (Factor N)}
    {tr : List (Option Bool)} (path : Path (step P) (start P N k) tr (a.map Subtype.val))
    (split : w = coins tr ++ tail) : Run P N k w a tail tr := by
  refine ⟨path,split,coins_le tr,fun f => completes P N k f path split,?_⟩
  subst w
  intro f m
  have ok := sound P N k f (coins tr ++ tail) m
  have h := path.same_word f tail
  refine ⟨ok.same.trans h.1,ok.tail.trans h.2,?_⟩
  have price := ok.price
  unfold bill at h
  rw [h.1] at price
  exact price

theorem reference (exec : Executes P rh grh)
    {k N : ℕ} (late : 15 ≤ k) (large : 1 < N) (big : 16 ≤ M N)
    (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)) (C d : ℕ) :
    ∃ B : ℕ, ∀ w : Word, B ≤ w.length → ∃ a tail tr,
      BitDirectJoinedPaidAttempt.reference k N rh grh env pool C d w = some (a,tail) ∧
      Run P N k w a tail tr := by
  obtain ⟨_,body,entry⟩ := exec k N late large
  obtain ⟨B,b⟩ := reference_path k N rh grh big env pool C d body entry
  refine ⟨B,fun w room => ?_⟩
  obtain ⟨a,tail,tr,eq,p,split,_⟩ := b w room
  exact ⟨a,tail,tr,eq,run_of_path P p split⟩

theorem preliminary (exec : Executes P rh grh)
    {k N : ℕ} (late : 15 ≤ k) (large : 1 < N) {w tail : Word} {d : Factor N}
    (seen : BitDirectJoinedPaidAttempt.pre rh grh N (by omega) w = some (some d,tail)) :
    ∃ tr, Run P N k w (some d) tail tr := by
  obtain ⟨_,body,entry⟩ := exec k N late large
  obtain ⟨tr,p,split,_⟩ := preliminary_inspected_path k N rh grh (by omega) body entry seen
  exact ⟨tr,run_of_path P p split⟩

theorem hard_cap (k N f : ℕ) (w : Word) (m : RAM) :
    (runRAM P N k f w m).log.price r (width N k f) ≤
      Q r N.size k.size f.size + (1+f) * D r (width N k f) := by
  apply (sound P N k f w m).price.trans
  have bound := BitEpochCostCutoff.within (BitEpochCostCutoff.trace (step P) f (start P N k) w) f
  rw [← BitEpochCostCutoff.run_trace] at bound
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left bound.2 1)) _

end BitXExecution

#print axioms BitXExecution.reference
#print axioms BitXExecution.preliminary
#print axioms BitXExecution.hard_cap
