module

public import BitYLinkPre
public import BitYEntry

@[expose] public section

/-! Use an independently charged continuation on the suffix. The
binary input and index are shared, and proof arguments remain erased. -/
namespace BitYPhase
open BitXCode BitXHeap
open BitSeededFactor (Phase)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def continuing (c : T) : T :=
  .app (.app (.app (.app (.app (.app c (.fst (.snd .arg))) (.fst .arg))
    (.literal .nil)) (.literal .nil)) (.literal .nil)) (.snd (.snd .arg))

abbrev RoughRel : Rel (∀ (_ : ℕ) (N : ℕ) (_ : RiemannHypothesis) (_ : CharacterAbel.GRH),
    0 < N → Word → Phase N) :=
  Arrow RN (fun _ => Arrow RN (fun N => Arrow RHyp (fun _ => Arrow GHyp (fun _ =>
    Arrow (BitXCode.Erased (0 < N)) (fun _ => Arrow (RL RB) (fun _ => RReceipt N))))))

theorem continuing_runs {c : T} (proof : ∀ ρ, Realizes RoughRel BitXUncut.rough c ρ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (pos : 0 < N) (k : ℕ) (w : Word) :
    Executes (continuing c) N k w (BitXUncut.rough k N rh grh pos w) := by
  let ρ := root (continuing c) N k w
  have h := proof ρ
  unfold RoughRel at h
  have hk : Realizes RN k (.fst (.snd .arg)) ρ := ⟨_,Eval.left (Eval.right .arg),rfl⟩
  have hn : Realizes RN N (.fst .arg) ρ := ⟨_,Eval.left .arg,rfl⟩
  have hw : Realizes (RL RB) w (.snd (.snd .arg)) ρ :=
    ⟨_,Eval.right (Eval.right .arg),bool_bits w⟩
  obtain ⟨_,ev,v⟩ := (((((h.app hk).app hn).app (erased rh ρ)).app
    (erased grh ρ)).app (erased pos ρ)).app hw
  rw [receipt_eq v] at ev
  exact ev

noncomputable def rough : T := continuing YPrograms.code.BitXUncut.rough

theorem rough_runs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ}
    (pos : 0 < N) (k : ℕ) (w : Word) :
    Executes rough N k w (BitXUncut.rough k N rh grh pos w) :=
  continuing_runs YPrograms.correct.BitXUncut.rough rh grh pos k w

end BitYPhase
#print axioms BitYPhase.rough_runs
