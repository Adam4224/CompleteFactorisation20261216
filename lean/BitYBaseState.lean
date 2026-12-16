module

public import BitYBaseLayout
public import BitYSeedExit

@[expose] public section

/-! The remaining visit estimate may use the priced coefficient closures
of either seed. It need only hold on reached, successful calls. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSparseCode BitYSeedBuild BitYDispatch Filter
open BitSeedSelection.IntegerSchedule
open BitYBackend (Cost Rate)
noncomputable section
set_option maxHeartbeats 5100000
set_option maxRecDepth 24000

variable {k : ℕ} {D : ℕ → ℕ} {p q : T} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {a : ℝ} {f : Cost (History k rh grh D)}

def Prepared (p : T) (f : Cost (History k rh grh D)) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ z : History k rh grh D N, ∃ y, ∀ ρ x t,
    let u := BitYSeedBuild.env c e p k N z.suffix ρ
    let v := push x (second c e p) u
    Eval (fstSeed c e) u x → Eval (sndSeed c e) v t →
    Coefficients N (mainDegree N-2) x → Coefficients N (auxiliaryDegree k N-2) t →
    Within p (push t p v) y (f N z)

theorem body (steps : Prepared p f) : Body c e p f := by
  filter_upwards [steps] with N h
  intro z
  obtain ⟨y,next⟩ := h z
  refine ⟨y,?_⟩
  intro ρ x t u v hx ht
  have first := left (idx 11 (num k) (env:=u) rfl) (idx 10 (num N) (env:=u) rfl) hx
  have aux := right (idx 12 (num k) (env:=v) rfl) (idx 11 (num N) (env:=v) rfl) ht
  exact next ρ x t hx ht first aux

theorem continuing_cost (late : 15 ≤ k) (gap : a < ceiling k) (bound : Rate a f)
    (steps : Prepared p f) (link : Enters q (whole c e p)) :
    BitYPhase.ContinuingCost q k rh grh :=
  continuation late gap bound (body steps) link

end
end BitYBaseCalls
set_option linter.hashCommand false in
#print axioms BitYBaseCalls.continuing_cost
