module

public import BitYLastJoin
public import BitYResumeRate

@[expose] public section

/-! Split the price of a reached continuation into two independent
uniform bounds. Capture is priced on every entered request. Its
success arm is priced only on a matching source and machine return. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYResume (Request)
open BitYDispatch (ceiling)
open BitYBackend (Rate Cost)
open Filter

def Prices (k : ℕ) (P : ∀ {N}, Request k N → ℕ → Prop) :=
  ∃ (a : ℝ) (f : Cost (Request k)), a < ceiling k ∧ Rate a f ∧
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, P q (f N q)

def Drivers (k : ℕ) := Prices k PrivateTime ∧ Prices k After

theorem reduce {k : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (work : Drivers k) : BitYResume.Remaining k rh grh := by
  obtain ⟨⟨a,f,sa,fa,ha⟩,⟨b,g,sb,fb,hb⟩⟩ := work
  have run := (fa.widen (le_max_left a b)).add (fb.widen (le_max_right a b))
  refine ⟨max a b,_,max_lt sa sb,run.add ((Rate.c 2000).widen run.sign),?_⟩
  filter_upwards [ha,hb] with N first next
  intro q _ _
  exact combine q (first q) (next q)

theorem sufficient (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (work : ∃ᶠ k : ℕ in atTop, Drivers k) :
    ∃ᶠ k : ℕ in atTop, BitYRate.Rate BitYMachine.code k rh grh :=
  BitYResume.sufficient (work.mono fun _ d => reduce rh grh d)

end
end BitYLast
#print axioms BitYLast.sufficient
