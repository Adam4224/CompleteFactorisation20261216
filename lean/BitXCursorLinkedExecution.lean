module

public import BitXCursorValidation
public import BitXCursorHeapRun
public import BitXExecution

@[expose] public section

/-! The linked inspector and its validation have one fixed heap
realization. The two analytic proofs erase before any instruction runs. -/
namespace BitXCursor

open BitXCode BitXHeap

private theorem output_code_eq (a : Option (Option ℕ)) :
    Heap.outputCode a = BitXLinked.outputCode a := by
  rcases a with _ | (_ | d) <;> rfl

theorem heap_coded {c : T} (proof : ∀ ρ, Realizes BitXLinked.TestRel inspectNat c ρ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    Heap.CodedInspector (validatedCode c) (fun N k => inspectNat k N rh grh) := by
  intro N k bs
  change Eval (validatedCode c) (BitXLinked.inputCode N k bs) (Heap.outputCode (inspectNat k N rh grh bs))
  rw [output_code_eq]
  exact validated_runs proof N k rh grh bs

theorem linked_executes {c : T} (proof : ∀ ρ, Realizes BitXLinked.TestRel inspectNat c ρ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    BitXExecution.Executes (Heap.program (validatedCode c)) rh grh := by
  intro k N _ _
  exact ⟨Heap.Entered (validatedCode c) N k,
    Heap.program_inspects (heap_coded proof rh grh) (fun _ _ _ _ => BitXLinked.proper) N k,
    .boot⟩

theorem linked_program {c : T} (proof : ∀ ρ, Realizes BitXLinked.TestRel inspectNat c ρ) :
    ∃ (r l : ℕ) (P : Program r l), ∀ rh grh, BitXExecution.Executes P rh grh :=
  ⟨32,Heap.labels (validatedCode c),Heap.program (validatedCode c),linked_executes proof⟩

end BitXCursor

set_option linter.hashCommand false in
#print axioms BitXCursor.linked_program
