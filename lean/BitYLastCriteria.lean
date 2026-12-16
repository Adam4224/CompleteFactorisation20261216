module

public import BitYLastPair
public import BitYLastJoined

@[expose] public section

/-! With the source link, no separate estimate of the public meter
is needed. Use only the scalar call reached at the returned residue. -/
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

def LocalPair (s : Stage k N) (start : ℕ) (rows : List (ℕ×Row N)) (a : ℕ) :=
  letI := s.v.nz
  ∀ y, Eval (body go) (env go k N s.v.n s.v.m s.d s.u s.b s.g s.x s.v.bits s.ρ) y →
    Response N N.size (source s.v) y →
    ∀ f qs p tail, source s.v=some (.row (f,qs,p),tail) →
    ∀ z : Final k N, z.start=start → z.scalars=rows → z.call.payload=p →
      z.call.archive=⟨numericalRows k N s.v.log,qs⟩ → z.call.F=f →
      PairCost z (frame s y) (a*(budget z+1))

variable {X : ℕ→Type}
def LocalCosts (step : ∀ N, X N→Stage k N) (first : ∀ N,X N→ℕ)
    (sc : ∀ N,X N→List (ℕ×Row N)) :=
  ∃ a : Cost X, Rate 0 a ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,
    LocalPair (step N x) (first N x) (sc N x) (a N x)



theorem pair_sufficient {step : ∀ N, X N→Stage k N} {first : ∀ N,X N→ℕ}
    {sc : ∀ N,X N→List (ℕ×Row N)} (h : LocalCosts step first sc) :
    TwoCalls step first sc := by
  obtain ⟨a,rate,run⟩ := h
  refine ⟨a,rate,?_⟩
  filter_upwards [run] with N each
  intro x y ev rep f qs p tail eq z start rows bits ar family
  let _ := (step N x).v.nz
  have pr : z.call.archive.privateRows=numericalRows k N (step N x).v.log := by rw [ar]
  have hit : ∃ t,source (step N x).v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t) :=
    ⟨tail,by rw [family,ar,bits]; exact eq⟩
  exact jobs_of_pair z rep hit pr (each x y ev rep f qs p tail eq z start rows bits ar family)

end Backend

def FinalCosts (k : ℕ) := Backend.LocalCosts (stages k) (starts k) (scalars k)

theorem criteria (p : Prices k Private.Price) (a : Auxiliary k) (f : FinalCosts k) :
    Work k := ⟨p,a,Backend.pair_sufficient f⟩

theorem schedules (p : ∀ᶠ k : ℕ in atTop, Prices k Private.Price)
    (a : ∀ᶠ k : ℕ in atTop, Auxiliary k) (f : ∀ᶠ k : ℕ in atTop, FinalCosts k) :
    ∃ᶠ k : ℕ in atTop, Work k :=
  ((p.and a).and f).frequently.mono fun _ h=>criteria h.1.1 h.1.2 h.2

end
end BitYLast
#print axioms BitYLast.criteria
#print axioms BitYLast.schedules
