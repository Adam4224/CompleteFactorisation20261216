module

public import PhysicalRetainedPost

@[expose] public section

/-! Astra 6.2. On a publicly certified stopped input, evaluation on its
finite fresh tape has exactly the probability of the native action.
The value assigned to an unreachable input does not affect that law. -/
noncomputable section
namespace PhysicalPublicAction
open scoped Classical
structure Action (Out : Type*) where
  Tape : Type
  finite : Fintype Tape
  live : Nonempty Tape
  run : Tape → Out

instance {Out : Type*} (a : Action Out) : Fintype a.Tape := a.finite
instance {Out : Type*} (a : Action Out) : Nonempty a.Tape := a.live

def stopped {Out : Type*} (o : Out) : Action Out := ⟨Unit,inferInstance,inferInstance,fun _=>o⟩

def gate {Out : Type*} (ok : Prop) (run : ok → Action Out) (fallback : Out) : Action Out :=
  if h : ok then run h else stopped fallback

def mass {Out : Type*} (a : Action Out) (event : Out→Prop) :=
  PrivateVirtualUniform.prob (fun t : a.Tape=>event (a.run t))

theorem reached {Out : Type*} {ok : Prop} (h : ok) (run : ok→Action Out) (fallback : Out)
    (event : Out→Prop) : mass (gate ok run fallback) event=mass (run h) event := by
  rw [gate,dif_pos h]
end PhysicalPublicAction
