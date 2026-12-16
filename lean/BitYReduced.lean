module

public import BitYBasePrice
public import BitYDispatchLink
public import BitYMachine

@[expose] public section

/-! It suffices to price the private body after both seeds have been
created. This identity ties the cost reductions to the actual generated
syntax, including the two charged coefficient callbacks. -/
namespace BitYReduced
open BitXCode BitYSeedBuild BitYPhase BitYDispatch Filter
open BitYBaseCalls (c e Prepared)
set_option maxHeartbeats 9500000
set_option maxRecDepth 36000

def strip : ℕ → T → T
  | 0,p => p
  | n+1,p => strip n p.right
def body (p : T) := p.right.left.right
noncomputable def dispatch := body (body (body (strip 11 entry)))

theorem installed : entry = whole c e dispatch := by rfl

def Remaining (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∃ (D : ℕ → ℕ) (a : ℝ) (f : BitYBackend.Cost (History k rh grh D)),
    a < ceiling k ∧ BitYBackend.Rate a f ∧ Prepared dispatch f

theorem close {k : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    (late : 15 ≤ k) (right : Remaining k rh grh) : ContinuingCost rough k rh grh := by
  obtain ⟨_,_,_,gap,paid,res⟩ := right
  have link : Enters rough entry := @actual
  rw [installed] at link
  exact BitYBaseCalls.continuing_cost late gap paid res link

theorem sufficient {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    (steps : ∃ᶠ k : ℕ in atTop, Remaining k rh grh) :
    ∃ᶠ k : ℕ in atTop, BitYRate.Rate BitYMachine.code k rh grh :=
  (steps.and_eventually (eventually_ge_atTop 15)).mono fun _ h =>
    BitYMachine.rate rh grh h.2 (close h.2 h.1)

end BitYReduced
set_option linter.hashCommand false in
#print axioms BitYReduced.installed
set_option linter.hashCommand false in
#print axioms BitYReduced.sufficient
