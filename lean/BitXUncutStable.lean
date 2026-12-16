module

public import BitXCursorCore

@[expose] public section

/-! A cursor may mistake a short read for rejection. The guard B bounds the
length of any such unread block. When a returned suffix has at least B bits,
the same path works for any replacement suffix of at least that length. -/
namespace BitXUncut

open BitXCursor (Input read_prefix)
open FairStoppedSuffix (Reader)

set_option autoImplicit false
variable {α β : Type*} {B : ℕ}

def Stable (B : ℕ) (p : Input α) : Prop :=
  ∀ w a z, p w = some (a,z) → ∃ u, w = u++z ∧
    (B ≤ z.length → ∀ x : List Bool, B ≤ x.length → p (u++x) = some (a,x))

theorem stable_done (B : ℕ) (a : α) : Stable B (fun w => some (a,w)) := by
  intro w b z h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨[],rfl,fun _ _ _ => rfl⟩

theorem stable_read (B : ℕ) (r : Reader α) : Stable B r.read := by
  intro w a z h
  obtain ⟨u,split,_,seen⟩ := read_prefix r h
  exact ⟨u,split,fun _ x _ => BoundedNativeWord.read_append r u [] a seen x⟩

theorem Stable.bind_reached {p : Input α} {q : α → Input β} (h : Stable B p)
    (k : ∀ a, (∃ w t, p w = some (a,t)) → Stable B (q a)) :
    Stable B (fun w => (p w).bind fun (a,tail) => q a tail) := by
  intro w b z hit
  dsimp only at hit ⊢
  cases eq : p w with
  | none => rw [eq] at hit; contradiction
  | some packet =>
    obtain ⟨a,t⟩ := packet
    rw [eq] at hit
    obtain ⟨u,split,left⟩ := h w a t eq
    obtain ⟨v,rest,right⟩ := k a ⟨w,t,eq⟩ t b z hit
    refine ⟨u++v,by rw [split,rest,List.append_assoc],?_⟩
    intro room x enough
    have ht : B ≤ t.length := by rw [rest,List.length_append]; omega
    have hx : B ≤ (v++x).length := by rw [List.length_append]; omega
    rw [List.append_assoc,left ht _ hx]
    exact right room x enough

theorem Stable.bind {p : Input α} {q : α → Input β} (h : Stable B p)
    (k : ∀ a, Stable B (q a)) :
    Stable B (fun w => (p w).bind fun (a,tail) => q a tail) :=
  h.bind_reached fun a _ => k a

end BitXUncut

set_option linter.hashCommand false in
#print axioms BitXUncut.Stable.bind
