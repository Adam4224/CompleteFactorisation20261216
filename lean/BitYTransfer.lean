module

public import BitXCursorLinkedExecution
public import BitSeededSuccess

@[expose] public section

/-! Paying for a single batch. The uniform word used in the numerical
comparison can be much longer than the part actually given to the machine.
Only histories with strictly positive credit need a counted derivation. -/
namespace BitYTransfer

open BitXHeap BitXStop BitXCode BitXInterface BitXCursor
open PrintedDovetailRound (Factor)
open BitSeededSuccess (scoreRun)
open FairStoppedSuffix.Reader (uniform)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

variable {N k B E : ℕ} {e : Invocation N} {p : T}
variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

/-- A halting path on each affordable counted win. -/
def Batch (p : T) (k B E : ℕ) (e : Invocation N) : Prop :=
  ∀ (bs : Word) (d : Factor N) (n : ℕ), bs.length = B →
    Tree.Counted p (Heap.inputCode N k bs) (Heap.outputCode (some (some d.val))) n →
    n ≤ E → ∀ rest : Word, ∃ tr, e.Completes (bs ++ rest) (some d) rest tr ∧ tr.length ≤ e.limit

def Fast (p : T) (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (E : ℕ) (bs : Word) : Prop :=
  ∃ n ≤ E, Tree.Counted p (Heap.inputCode N k bs)
    (Heap.outputCode (inspectNat k N rh grh bs)) n

/-- The sufficient condition only concerns the actual prefixes of winning words. -/
def Pays (p : T) (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B E : ℕ) (ref : Word → BitSeededFactor.Phase N) : Prop :=
  ∃ D : ℕ, ∀ (w : Word) (d : Factor N) (tail : Word), D ≤ w.length →
    ref w = some (some d,tail) →
      w.length ≤ B + tail.length ∧ Fast p k N rh grh E (w.take B)

private theorem score (x : BitSeededFactor.Phase N) :
    scoreRun x ≤ 1 ∧ (0 < scoreRun x → ∃ (d : Factor N) (t : Word), x = some (some d,t)) := by
  rcases x with _ | ⟨_ | d,t⟩ <;>
    simp [scoreRun,BitSeededFactor.success,AdaptiveClassDraw.score]

theorem retains (batch : Batch p k B E e) {ref : Word → BitSeededFactor.Phase N}
    {q : ℝ} {L₀ : ℕ} (floor : ∀ L : ℕ, L₀ ≤ L → q ≤ uniform L (fun w => scoreRun (ref w)))
    (wins : ∃ D : ℕ, ∀ (w : Word) (d : Factor N) (tail : Word), D ≤ w.length →
      ref w = some (some d,tail) → ∃ n ≤ E, Tree.Counted p (Heap.inputCode N k (w.take B))
        (Heap.outputCode (some (some d.val))) n) :
    e.Retains q := by
  obtain ⟨D,paid⟩ := wins
  let L := e.limit + B + D + L₀
  refine ⟨L,fun w => scoreRun (ref w),by unfold L; omega,?_,fun w _ => (score _).1,
    floor L (by unfold L; omega)⟩
  intro w len win
  obtain ⟨d,t,h⟩ := (score (ref w)).2 win
  obtain ⟨n,hn,run⟩ := paid w d t (by unfold L at len; omega) h
  obtain ⟨tr,done,ok⟩ := batch (w.take B) d n (List.length_take_of_le (by unfold L at len; omega))
    run hn (w.drop B)
  rw [List.take_append_drop] at done
  exact ⟨d,_,tr,done,ok⟩

private theorem take_win {w tail : Word} {d : Factor N}
    (h : ∃ used : Word, w = used ++ tail ∧
      ∀ rest, BitXUncut.inspect k N rh grh (used ++ rest) = some (some d,rest))
    (fits : w.length ≤ B + tail.length) :
    inspectNat k N rh grh (w.take B) = some (some d.val) := by
  obtain ⟨u,rfl,seen⟩ := h
  rw [List.length_append] at fits
  have small : u.length ≤ B := by omega
  rw [List.take_append,List.take_of_length_le small,inspectNat,seen]
  rfl

theorem reference (batch : Batch p k B E e)
    (big : 16 ≤ M N) (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N))
    {q : ℝ} {L₀ : ℕ}
    (floor : ∀ L : ℕ, L₀ ≤ L → q ≤ uniform L (fun w => scoreRun
      (BitDirectJoinedPaidAttempt.reference k N rh grh env pool 0 0 w)))
    (pay : Pays p k N rh grh B E (BitDirectJoinedPaidAttempt.reference k N rh grh env pool 0 0)) :
    e.Retains q := by
  obtain ⟨r,agree⟩ := reference_agrees k N rh grh env pool 0 0
  have eqn := BitXUncut.inspect_exact k N rh grh big env pool 0 0 agree
  obtain ⟨D,eq⟩ := agree
  obtain ⟨D',ok⟩ := pay
  apply retains batch floor
  refine ⟨D+D',fun w d t long h => ?_⟩
  obtain ⟨fits,n,hn,run⟩ := ok w d t (by omega) h
  have seen := (congrFun eqn w).trans ((eq w (by omega)).trans h)
  obtain ⟨u,s,good,_⟩ := BitXUncut.inspect_minimal k N rh grh big env pool seen
  rw [take_win ⟨u,s,good⟩ fits] at run
  exact ⟨n,hn,run⟩

theorem preliminary (batch : Batch p k B E e) (pos : 0 < N) {q : ℝ} {L₀ : ℕ}
    (floor : ∀ L : ℕ, L₀ ≤ L → q ≤ uniform L (fun w => scoreRun
      (BitDirectJoinedPaidAttempt.pre rh grh N pos w)))
    (pay : Pays p k N rh grh B E (BitDirectJoinedPaidAttempt.pre rh grh N pos)) :
    e.Retains q := by
  obtain ⟨D,ok⟩ := pay
  apply retains batch floor
  refine ⟨D,fun w d t long h => ?_⟩
  obtain ⟨fits,n,hn,run⟩ := ok w d t long h
  obtain ⟨u,s,_,good⟩ := pre_prefix rh grh N pos h
  rw [BitDirectJoinedPaidAttempt.pre_eq] at good
  rw [take_win ⟨u,s,fun rest => BitXUncut.inspect_preliminary k N rh grh pos (good rest)⟩ fits] at run
  exact ⟨n,hn,run⟩

end BitYTransfer

#print axioms BitYTransfer.reference
#print axioms BitYTransfer.preliminary
