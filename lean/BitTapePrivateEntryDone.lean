module

public import BitTapePrivateEntryGeometry
public import BitTapePrivateEntryServe

@[expose] public section

/-! At every reached prime the same physical source fits inside
the original per-launch allowance, including entry and exit. -/
noncomputable section
namespace BitTape.Private.Entry
open BitXCode (T num)
open BitTape.Probe.Cache (packet)
open Setting (area area_rate fixed_rate space_rate route_rate total_le dispatch controller)
open BitYSource.Allowance (bound_prime)
open Filter
set_option maxRecDepth 40000
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 120000
variable {d e k : ℕ} {P J : Draw.Block Pair.Port}

theorem paid (late : 15≤k) (ready : ScreenReport.All P d)
    (engine : Source.Price (dispatch reader) (controller reader P) J e) :
    ∃ W, Spec J k W := by
  obtain ⟨m,rate,get⟩ := geometry late
  have debit := total_le (fixed_rate reader e d rate) (route_rate rate) (space_rate reader d rate)
  refine ⟨fun N=>area reader d N (m N),area_rate reader d rate,?_⟩
  filter_upwards [bound_prime late,debit,get] with N bound cost available
  intro test good big nz l x u short prepared
  obtain ⟨a,key,src,vis⟩ := available test good big l x u short prepared
  have marked : a.Marked := by
    rw [Setting.Marked,key]
    exact ⟨_,_,_,_,rfl⟩
  rw [←key,←src]
  intro p prime le bits t o hit
  have h := a.serve vis marked ready e (bound 0 0 0) prime le
  obtain ⟨v,b,w,run⟩ := engine (by unfold area;omega) (by unfold area;omega) h hit
  exact ⟨v,b,w,run.mono (cost ())⟩

end BitTape.Private.Entry
#print axioms BitTape.Private.Entry.paid
