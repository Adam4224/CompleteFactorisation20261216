module

public import BitYLastBackend
public import BitYLastBridge

@[expose] public section

/-! Remove dispatch, casts and all argument setup from the
operational comparison on the final charged reconstruction. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYFlagPublic (Visit body env)
open BitYBackend (Rate Cost Final)
open BitYDispatch (ceiling)
open BitYFlag (Response)
open PrivateChronological (Row)
open LateAuxiliarySchedule (charge)
open BitPublicPaidTerminal (numericalRows)
open Filter

variable {k N : ℕ}

namespace Backend

def Core (s : Stage k N) (start : ℕ) (rows : List (ℕ×Row N)) (a : ℕ) :=
  letI := s.v.nz
  ∀ y, Eval (body go) (env go k N s.v.n s.v.m s.d s.u s.b s.g s.x s.v.bits s.ρ) y →
    Response N N.size (source s.v) y →
    ∀ f qs p tail, source s.v=some (.row (f,qs,p),tail) →
    ∀ z : Final k N, z.start=start → z.scalars=rows → z.call.payload=p →
      z.call.archive=⟨numericalRows k N s.v.log,qs⟩ → z.call.F=f →
      ∃ u, Within finishBody (input k N (lastEnv s.r y.left.left s.ρ)) u (a*(budget z+1))

variable {X : ℕ→Type}
def Reconstruction (step : ∀ N, X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) :=
  ∃ a : Cost X, Rate 0 a ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
    Core (step N x) (first N x) (sc N x) (a N x)


theorem lift (step : ∀ N,X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) (fixed : ∀ N,∀ x : X N,(step N x).r=result)
    (cost : Reconstruction step first sc) : Compare step first sc := by
  obtain ⟨a,small,h⟩ := cost
  refine ⟨_,small.add (fee_rate k),?_⟩
  filter_upwards [h] with N pay
  intro x y run rep f qs p tail out z start rows bits log family
  obtain ⟨u,c⟩ := pay x y run rep f qs p tail out z start rows bits log family
  have first := execute (k:=k) (N:=N) (ρ:=lastEnv (step N x).r y.left.left (step N x).ρ)
    (step N x).head.config (step N x).head.input c
  refine ⟨u.left,?_⟩
  rw [← fixed N x] at first
  exact first.mono (by rw [Nat.add_mul, Nat.mul_add (fee k N),Nat.mul_one]; omega)

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.lift
