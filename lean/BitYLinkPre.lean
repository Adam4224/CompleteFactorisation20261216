module

public import BitYPhase
public import BitYCertifiedPre

@[expose] public section

/-! The preliminary code runs on the same input representation as the
continuation. Neither hypothesis is inspected. -/
namespace BitYPhase
open BitXCode BitXHeap
open PrintedDovetailRound (Factor)
open BitSeededFactor (Phase)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev RHyp := BitXCode.Erased RiemannHypothesis
abbrev GHyp := BitXCode.Erased CharacterAbel.GRH
abbrev RFactor (N : ℕ) : Rel (Factor N) := fun d x => x = num d.val
abbrev RReceipt (N : ℕ) := RO (RP (RO (RFactor N)) (RL RB))

theorem bits_eq {w : Word} {x : T} (h : RL RB w x) : x = T.bits w :=
  BitYCoin.input_repr w x h

theorem receipt_eq {N : ℕ} {o : Phase N} {x : T} (h : RReceipt N o x) :
    x = receipt o := by
  rcases o with _ | ⟨_ | d,t⟩
  · exact h
  · obtain ⟨_,rfl,v,z,rfl,hv,hz⟩ := h
    change v = .nil at hv
    rw [hv,bits_eq hz]
    rfl
  · obtain ⟨_,rfl,_,z,rfl,⟨a,rfl,ha⟩,hz⟩ := h
    change a = num d.val at ha
    rw [ha,bits_eq hz]
    rfl

def initial (c : T) : T :=
  .app (.app (.app (.app (.app c (.literal .nil)) (.literal .nil))
    (.fst .arg)) (.literal .nil)) (.snd (.snd .arg))

abbrev PreRel : Rel (∀ (_ : RiemannHypothesis) (_ : CharacterAbel.GRH) (N : ℕ),
    0 < N → Word → Phase N) :=
  Arrow RHyp (fun _ => Arrow GHyp (fun _ => Arrow RN (fun N =>
    Arrow (BitXCode.Erased (0 < N)) (fun _ => Arrow (RL RB) (fun _ => RReceipt N)))))

theorem initial_runs {c : T} (proof : ∀ ρ, Realizes PreRel BitDirectJoinedPaidAttempt.pre c ρ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (pos : 0 < N) (k : ℕ) (w : Word) :
    Executes (initial c) N k w (BitDirectJoinedPaidAttempt.pre rh grh N pos w) := by
  let ρ := root (initial c) N k w
  have h := proof ρ
  unfold PreRel at h
  have hn : Realizes RN N (.fst .arg) ρ := ⟨_,Eval.left .arg,rfl⟩
  have hw : Realizes (RL RB) w (.snd (.snd .arg)) ρ :=
    ⟨_,Eval.right (Eval.right .arg),bool_bits w⟩
  obtain ⟨_,ev,v⟩ := ((((h.app (erased rh ρ)).app (erased grh ρ)).app hn).app (erased pos ρ)).app hw
  rw [receipt_eq v] at ev
  exact ev

noncomputable def pre : T := initial YPrograms.code.BitDirectJoinedPaidAttempt.pre

theorem pre_runs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ}
    (pos : 0 < N) (k : ℕ) (w : Word) :
    Executes pre N k w (BitDirectJoinedPaidAttempt.pre rh grh N pos w) :=
  initial_runs YPrograms.correct.BitDirectJoinedPaidAttempt.pre rh grh pos k w

end BitYPhase
#print axioms BitYPhase.pre_runs
