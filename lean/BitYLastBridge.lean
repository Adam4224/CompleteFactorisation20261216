module

public import BitYLastStage
public import BitYLastFinal

@[expose] public section

/-! Lift a local visit comparison on each actual backend call to the
terminal allowance. The multiplier may depend on the reached stage
and must have rate zero. The source budget and row volume are proved. -/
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
def budget (z : Final k N) :=
  BitPublicBackendReserve.budget 0 z.call.archive z.call.F z.scalars z.call.payload

def Comparison (s : Stage k N) (start : ℕ) (rows : List (ℕ×Row N)) (a : ℕ) :=
  letI := s.v.nz
  ∀ y, Eval (body go) (env go k N s.v.n s.v.m s.d s.u s.b s.g s.x s.v.bits s.ρ) y →
    Response N N.size (source s.v) y →
    ∀ f qs p tail, source s.v=some (.row (f,qs,p),tail) →
    ∀ z : Final k N, z.start=start → z.scalars=rows → z.call.payload=p →
      z.call.archive=⟨numericalRows k N s.v.log,qs⟩ → z.call.F=f →
      ∃ u, Within s.r (lastEnv s.r y.left.left s.ρ) u (a*(budget z+1))

variable {X : ℕ→Type}
def Compare (step : ∀ N, X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) :=
  ∃ a : Cost X, Rate 0 a ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
    Comparison (step N x) (first N x) (sc N x) (a N x)

theorem sufficient_end (late : 15≤k) (step : ∀ N, X N→Stage k N)
    (first : ∀ N,X N→ℕ) (sc : ∀ N,X N→List (ℕ×Row N))
    (prior : ∀ N,∀ x : X N,Prior (step N x).v (first N x) (sc N x))
    (cost : Compare step first sc) : Stage.Ends step := by
  obtain ⟨a,small,h⟩ := cost
  have price : Rate (2*LateAuxiliarySchedule.base k) (fun N (x : Final k N)=>budget x) :=
    Final.price late
  have gap : 2*LateAuxiliarySchedule.base k < ceiling k :=
    lt_of_le_of_lt BitYFlagPublic.slack (slack late)
  obtain ⟨b,g,le,hg,up⟩ := envelope (Y:=X) gap price
  refine ⟨b,_,le,small.left (hg.add ((Rate.c 1).widen hg.sign)),?_⟩
  filter_upwards [h,up] with N fees bound
  intro x y ev rep reply tail eq
  obtain ⟨f,qs,p⟩ := reply
  let _ := (step N x).v.nz
  obtain ⟨z,start,rows,bits,archive,family⟩ := final_input _ (prior N x) eq
  obtain ⟨u,c⟩ := fees x y ev rep f qs p tail eq z start rows bits archive family
  exact ⟨u,c.mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right (bound z) 1))⟩

end
end BitYLast
#print axioms BitYLast.sufficient_end
