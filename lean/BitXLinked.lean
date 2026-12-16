module

public import BitXData
public import BitXCursorProgram

@[expose] public section

/-! The same closed program is applied to every stage and input.
Proof arguments use a fixed empty value. -/
namespace BitXLinked
open BitXCode BitXCursor

def inputCode (N k : ℕ) (bs : List Bool) : T :=
  .pair (num N) (.pair (num k) (T.bits bs))

def outputCode : Option (Option ℕ) → T
  | none => .nil
  | some none => .pair .nil .nil
  | some (some d) => .pair (.pair (num d) .nil) .nil

def TestRel : Rel (ℕ → ℕ → RiemannHypothesis → CharacterAbel.GRH →
    List Bool → Option (Option ℕ)) :=
  Arrow RN (fun _ => Arrow RN (fun _ =>
    Arrow (BitXCode.Erased RiemannHypothesis) (fun _ =>
      Arrow (BitXCode.Erased CharacterAbel.GRH) (fun _ =>
        Arrow (RL RB) (fun _ => RO (RO RN))))))

def wrap (c : T) : T :=
  .app (.app (.app (.app (.app c (.fst (.snd .env))) (.fst .env)) (.literal .nil))
    (.literal .nil)) (.snd (.snd .env))

theorem result {x : Option (Option ℕ)} {v : T} (h : RO (RO RN) x v) :
    v = outputCode x := by
  rcases x with _ | (_ | d)
  · exact h
  · obtain ⟨a,rfl,ha⟩ := h
    change a = .nil at ha
    subst a
    rfl
  · obtain ⟨a,rfl,b,rfl,hb⟩ := h
    change b = num d at hb
    subst b
    rfl

theorem runs {c : T} (proof : ∀ ρ, Realizes TestRel inspectNat c ρ)
    (N k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (w : List Bool) :
    Eval (wrap c) (inputCode N k w) (outputCode (inspectNat k N rh grh w)) := by
  let ρ := inputCode N k w
  have p := proof ρ
  unfold TestRel at p
  have pk : Realizes RN k (.fst (.snd .env)) ρ :=
    ⟨_,.fst (.snd .env),rfl⟩
  have pn : Realizes RN N (.fst .env) ρ := ⟨_,.fst .env,rfl⟩
  have pw : Realizes (RL RB) w (.snd (.snd .env)) ρ :=
    ⟨_,.snd (.snd .env),bool_bits w⟩
  obtain ⟨v,ev,h⟩ := ((((p.app pk).app pn).app (erased rh ρ)).app (erased grh ρ)).app pw
  rw [← result h]
  exact ev

theorem proper {N k : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {w : List Bool} {d : ℕ} (h : inspectNat k N rh grh w = some (some d)) :
    1 < d ∧ d < N ∧ d ∣ N := by
  unfold inspectNat at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨_,_,f,_,rfl⟩ := h
  exact f.property

end BitXLinked
#print axioms BitXLinked.runs
