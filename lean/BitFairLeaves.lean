module

public import FairStoppedSuffix

@[expose] public section

namespace UniformRecursiveProgram
open FairStoppedSuffix FairStoppedSuffix.Reader
def Every {α : Type*} (P : α→Prop) : Reader α→Prop
  | .done a=>P a
  | .draw l r=>Every P l ∧ Every P r

theorem bind_all {α β : Type*} {P : α→Prop} {Q : β→Prop} (r : Reader α) (k : α→Reader β)
    (good : Every P r) (continues : ∀a,P a → Every Q (k a)) : Every Q (r.bind k) := by
  induction r with
  | done x => exact continues x good
  | draw l r il ir => exact ⟨il good.1,ir good.2⟩

end UniformRecursiveProgram
