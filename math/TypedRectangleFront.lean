module

public import FairCursorProduct
public import LiteralRectangleFront

@[expose] public section

/-! Astra 6.2. Lift the fair rectangle reader back to its actual prime
certificates. Numerical probabilities are preserved on every reached word. -/
noncomputable section
namespace TypedRectangleFront
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open KalaiBinaryClassCursor (FactorList Limits)
open LiteralRectangleFront (Packed erase)
open FairRectangleLaw (Point front pay lists)
open scoped Classical

def restore (p : Point) : Option Packed :=
  if h : (∀q∈p.1,q.Prime) ∧ (∀q∈p.2.1,q.Prime) ∧ (∀q∈p.2.2.1,q.Prime)
  then some (⟨p.1,h.1⟩,⟨p.2.1,h.2.1⟩,⟨p.2.2.1,h.2.2⟩,p.2.2.2)
  else none

theorem restores (p : Packed) : restore (erase p)=some p := by
  obtain ⟨d,u,v,b⟩:=p
  have proof : (∀q∈d.values,q.Prime) ∧ (∀q∈u.values,q.Prime) ∧ (∀q∈v.values,q.Prime) :=
    ⟨d.valid,u.valid,v.valid⟩
  unfold restore
  dsimp only [erase]
  exact dite_eq_left proof

def reader (K i j : ℕ) (L : Limits) :=
  mapped (front K i j L) (fun z=>z.bind restore)

theorem erased (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K i j : ℕ) (L : Limits) :
    fits (front K i j L) (fun w=>let z:=LiteralRectangleFront.native rh grh K i j L w;(z.1.map erase,z.2)) :=
  LiteralRectangleFront.connected rh grh K i j L

theorem native (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K i j : ℕ) (L : Limits) :
    fits (reader K i j L) (LiteralRectangleFront.native rh grh K i j L) := by
  obtain ⟨B,h⟩:=erased rh grh K i j L
  refine ⟨B,fun w room=>?_⟩
  rw [reader,mapped,execute_bind,h w room]
  cases eq : LiteralRectangleFront.native rh grh K i j L w with
  | mk z rest=>
    cases z with
    | none=>simp only [eq,Reader.read];rfl
    | some p=>
      simp only [eq,Reader.read]
      change some (restore (erase p),rest)=some (some p,rest)
      rw [restores]

theorem same (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K i j : ℕ) (L : Limits)
    (cost : Option Point→ℝ) :
    (reader K i j L).mean (fun z=>cost (z.map erase)) = (front K i j L).mean cost := by
  have left:=native rh grh K i j L
  have right:=erased rh grh K i j L
  exact le_antisymm (compare left right _ _ (fun _=>le_rfl)) (compare right left _ _ (fun _=>le_rfl))

end TypedRectangleFront
set_option linter.hashCommand false in
#print axioms TypedRectangleFront.same
