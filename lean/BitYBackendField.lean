module

public import BitYBackendAtoms

@[expose] public section

/-! On any reached input, the same bound handles every field of the
actual itinerary, including empty selections and early failures. -/
namespace BitYBackend
open Filter
open LateAuxiliarySchedule (base)
open BitPublicReconstructionReserve (fieldBudget shape_exact)
open BitPublicBackendClock (fieldRun)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000

namespace Focus
variable {k : ℕ} (late : 15≤k)
include late

theorem price : Rate (2*base k) (fun N (x : Focus k N)=>
    fieldBudget 0 x.call.archive x.call.F x.call.ids x.slot) := by
  have r := room late
  have c := Rate.c (X:=Focus k)
  have tick := r.addr.add (c 1)
  have count := atoms_rate late
  have records := reports_rate late
  have w := span_rate late
  have cap := r.width count w
  have ans := r.answer cap cap (search late)
  have d := r.len.add (c 1)
  have one := (c 1).widen count.sign
  have first := (count.add one).right ((r.atom w).add tick)
  have second := (c 2).left (r.product count w)
  have third := ((((c 64).left tick).left d).left ((count.add records).add one)).right (w.add (c 2))
  have product := (first.double.add second).add third.double
  have h := (r.height.add ((leading_rate late).add (c 1))).add (c 1)
  have overhead := (((c 256).left tick).left (d.pow 4)).left (h.pow 2)
  have ids := (Call.ids_rate late).pull (fun _ (x : Focus k _)=>x.call)
  have visits := (Call.rows_rate late).pull (fun _ (x : Focus k _)=>x.call)
  have select := (((c 64).left tick).left (ids.add one)).times (visits.add one)
  have walk := ((c 64).left tick).left (records.add one)
  have full := ((((product.add ans).add (r.unit.widen ans.sign)).add (overhead.widen ans.sign)).add
    select).add walk.double
  refine full.mono (Eventually.of_forall ?_)
  intro N x
  simp only [fieldBudget,shape_exact]
  exact le_rfl

theorem run : Rate (2*base k) (fun N (x : Focus k N)=>
    (fieldRun 0 x.call.archive x.call.F x.call.ids x.slot).2) := by
  refine (price late).mono (Eventually.of_forall ?_)
  intro N x
  let _ := x.call.nz
  exact BitPublicReconstructionReserve.field_ceiling _ _ _ _ _

end Focus
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Focus.run
