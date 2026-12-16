module

public import BitTapeStack

@[expose] public section

/-! Allocate local stack names to physical tapes without copying. An
unallocated tape has no commands, even if it already stores live data. -/
namespace BitTape
variable {I J Γ Q : Type}

structure Ports (I J : Type) where
  slot : I → J
  owner : J → Option I
  own : ∀ i, owner (slot i) = some i
  unique : ∀ j i, owner j = some i → slot i = j

namespace Ports
variable (p : Ports I J)

theorem injective : Function.Injective p.slot := by
  intro i j eq
  have := congrArg p.owner eq
  rwa [p.own,p.own,Option.some.injEq] at this

def put {α : Type} (base : J → α) (localData : I → α) : J → α :=
  fun j => match p.owner j with
    | none => base j
    | some i => localData i

@[simp] theorem read {α : Type} (base : J → α) (m : I → α) (i : I) :
    p.put base m (p.slot i) = m i := by simp [put,p.own]

theorem untouched {α : Type} (base : J → α) (m : I → α) {j : J} (h : p.owner j = none) :
    p.put base m j = base j := by simp [put,h]

def wire (P : Rule I Γ Q) : Rule J Γ Q := fun q v =>
  let z := P q (fun i => v (p.slot i))
  (z.1,p.put (fun _ => .stay) z.2)

theorem update_put (base : Store J Γ) (m : Store I Γ) (a : I → Cmd Γ) :
    update (p.put (fun _ => .stay) a) (p.put base m) = p.put base (update a m) := by
  funext j
  cases e : p.owner j <;> simp [update,put,e,Cmd.act]

theorem step_put (P : Rule I Γ Q) (q : Q) (base : Store J Γ) (m : Store I Γ) :
    step (p.wire P) q (p.put base m) =
      ((step P q m).1,p.put base (step P q m).2) := by
  have h : (fun i => peek (p.put base m) (p.slot i)) = peek m := by
    funext i
    simp [peek]
  simp only [step,wire,h,update_put]

theorem stopped {P : Rule I Γ Q} {q : Q} (h : Stopped P q) :
    Stopped (p.wire P) q := by
  intro v
  unfold Stopped at h
  simp only [wire,h]
  congr 1
  funext j
  cases e : p.owner j <;> simp [put,e]

end Ports

theorem Runs.wire {P : Rule I Γ Q} {q r : Q} {m s : Store I Γ} {n : ℕ}
    (h : Runs P q m r s n) (p : Ports I J) (base : Store J Γ) :
    Runs (p.wire P) q (p.put base m) r (p.put base s) n := by
  induction h with
  | refl => exact .refl _ _
  | single eq => exact .single (by rw [p.step_put,eq])
  | trans _ _ x y => exact x.trans y
  | mono _ le x => exact x.mono le

end BitTape
#print axioms BitTape.Runs.wire
