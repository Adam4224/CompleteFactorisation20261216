module

public import BitYSlotOne
public import BitYLastReserve

@[expose] public section

namespace BitYSlotControl
open BitYResume (Request)
open BitYLast.Private (screener rowLimit ScreenCosts)
open BitYBackend (Rate Cost)
open BitYDispatch (ceiling)
open Filter
noncomputable section
set_option maxRecDepth 24000

def StartCosts (k : ℕ) :=
  ∃ (a : ℝ) (b p : Cost (Request k)), a < ceiling k ∧ Rate 0 b ∧ Rate a p ∧
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, ∀ x, Start (screener q x) N (rowLimit q) (b N q) (p N q)

theorem screens {k : ℕ} (mounted : Installed) (h : StartCosts k) : ScreenCosts k := by
  obtain ⟨a,b,p,lt,rb,rp,go⟩ := h
  have c := Rate.c (X:=Request k)
  have w := BitYPrivate.raw_width_rate (X:=Request k) k
  have r := ((operation_rate.add ((c 15).left w)).add rb).add (c 5200)
  refine ⟨a,_,_,lt,r,rp.add ((c 100).widen rp.sign),?_⟩
  filter_upwards [go,eventually_ge_atTop 4] with N ready big
  exact fun q => one mounted q big (ready q)
end
end BitYSlotControl
#print axioms BitYSlotControl.screens
