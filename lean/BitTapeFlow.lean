module

public import BitTapeDrawBlock
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-! Finite programs of reusable deterministic tape blocks. Each branch
may request one bit after its local block finishes. All private scratch
is blank when data crosses a label boundary, including back edges. -/
namespace BitTape

structure Flow (I Q : Type) where
  code : Q → Block I
  branch : Q → View I Cell → Bool × (Bool → Option Q × (I → Cmd Cell))

namespace Flow
variable {I Q : Type} [DecidableEq Q] (F : Flow I Q)

abbrev Aux := (q : Q) × (F.code q).Aux
abbrev PC := Option ((q : Q) × (F.code q).PC)

def entry : Option Q → F.PC
  | some q => some ⟨q,(F.code q).start⟩
  | none => none

def port (q : Q) : Ports (I ⊕ (F.code q).Aux) (I ⊕ F.Aux) where
  slot
    | .inl i => .inl i
    | .inr j => .inr ⟨q,j⟩
  owner
    | .inl i => some (.inl i)
    | .inr ⟨r,j⟩ => if e : r=q then some (.inr (e ▸ j)) else none
  own := by
    rintro (i|j)
    · rfl
    · simp
  unique := by
    rintro (i|⟨r,j⟩) x h
    · cases h; rfl
    · by_cases g : r=q
      · subst r; simp at h; subst x; rfl
      · simp [g] at h

def fill (m : Store I Cell) := Block.fill F.Aux m

theorem blank (q : Q) (m : Store I Cell) :
    (F.port q).put (fun _ => []) (Block.fill (F.code q).Aux m) = F.fill m := by
  funext j
  rcases j with i|⟨r,t⟩
  · rfl
  · by_cases h : r=q
    · subst r; simp [Ports.put,port,Block.fill,fill]
    · simp [Ports.put,port,h,Block.fill,fill]

def liftCmd (a : I → Cmd Cell) : (I ⊕ F.Aux) → Cmd Cell
  | .inl i => a i
  | .inr _ => .stay

def rule : Draw.Rule (I ⊕ F.Aux) Cell F.PC
  | none,_ => Draw.idle none
  | some ⟨q,t⟩,v =>
    if t=(F.code q).done then
      let z := F.branch q (fun i => v (.inl i))
      (z.1,fun b => (F.entry (z.2 b).1,F.liftCmd (z.2 b).2))
    else
      let z := (F.port q).wire (F.code q).rule t v
      Draw.pureStep (some ⟨q,z.1⟩) z.2

theorem stopped : Draw.Stopped F.rule none := fun _ => rfl

def tag (q : Q) (t : (F.code q).PC) : F.PC := some ⟨q,t⟩

theorem lift (q : Q) {a b : (F.code q).PC} {x y : Store (I ⊕ F.Aux) Cell} {n : ℕ}
    (h : Runs ((F.port q).wire (F.code q).rule) a x b y n) :
    Draw.Runs F.rule (F.tag q a) x (F.tag q b) y [] n := by
  induction h with
  | refl => exact .refl _ _
  | @single t m u s eq =>
    by_cases e : t=(F.code q).done
    · subst t
      have stop := (F.port q).stopped (F.code q).stopped
      have fixed : step ((F.port q).wire (F.code q).rule) (F.code q).done m =
          ((F.code q).done,m) := by rw [step,stop]; rfl
      rw [fixed] at eq
      cases eq
      exact (Draw.Runs.refl _ _).mono (Nat.zero_le _)
    apply Draw.Runs.single false
    simp only [Draw.step,tag,rule,ite_eq_right e,Draw.pureStep,Bool.false_eq_true,ite_false]
    exact congrArg (fun z => (F.tag q z.1,z.2,([] : List Bool))) eq
  | trans _ _ h k => exact h.trans k
  | mono _ le h => exact h.mono le

theorem within (q : Q) {x y : Store I Cell} {n : ℕ} (h : (F.code q).Exec x y n) :
    Draw.Runs F.rule (F.entry (some q)) (F.fill x) (F.tag q (F.code q).done) (F.fill y) [] n := by
  have e := Runs.wire h (F.port q) (fun _ => [])
  rw [F.blank,F.blank] at e
  exact F.lift q e

end Flow
end BitTape
#print axioms BitTape.Flow.within
