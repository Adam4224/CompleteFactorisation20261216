module

public import BitTapeOrderSelectedCore
public import BitYBackendField
public import BitTapePickMovement

@[expose] public section

/-! The cost of rescanning all selected bodies for one slot is below the
two-base rate. Each arithmetic charge refers to the same slot and the
same actual selected sequence. -/
namespace BitTape.Order.Selected
open BitTape.Order.Lift (Slot Mem put)
open BitYBackend (Focus Rate)
open BitPublicBackendClock (fieldRun)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
variable {k N : ℕ}


open BitYBackend (Cost Call)
variable {X : ℕ → Type} {a : ℝ} {d r : Cost X}

theorem recovery_rate (hd : Rate 0 d) (hr : Rate a r) :
    Rate a (fun N x => 2*Recover.price (d N x) (r N x)) :=
  (Rate.c 2).left (((Rate.c 10010000).add ((Rate.c 28).left hd)).left hr)

theorem answer_rate (hd : Rate 0 d) (hr : Rate a r) :
    Rate a (fun N x => Answer.price N (d N x) (r N x)) := by
  have c := Rate.c (X:=X)
  have w := (Rate.bits (X:=X)).add (c 1)
  have test := ((c 1100).left (w.pow 3)).add (c 30)
  have extra := ((((c 12000).left (w.pow 2)).add (c 12)).add test).add test
  have base := ((c 10010000).add ((c 28).left hd)).left hr
  have fee := (base.add (extra.widen hr.sign)).add ((c 11).widen hr.sign)
  exact (((c 2).left fee).add ((c 0).widen hr.sign)).add ((c 2).widen hr.sign)

theorem field_rate (hd : Rate 0 d) (hr : Rate a r) :
    Rate a (fun N x => Field.charge N (d N x) (r N x)) := by
  have c := Rate.c (X:=X)
  have body := (((c 100).left hr).add ((c 3).widen hr.sign)).add (answer_rate hd hr)
  exact (((c 2).left body).add ((c 0).widen hr.sign)).add ((c 2).widen hr.sign)

theorem bodies_rate (late : 15≤k) : Rate (base k) (fun N (x : Focus k N) => (bodies x).length) := by
  have w := ((Rate.bits (X:=Focus k)).size.add (Rate.c 1)).add (Rate.small (BitYBackend.bound_small k))
  have lim := (Rate.c 2).left (w.add (Rate.c 1))
  have ids := (Call.ids_rate late).pull (fun _ (x : Focus k _) => x.call)
  refine (ids.right (lim.add (Rate.c 1))).mono ?_
  filter_upwards [Call.reached late] with N h
  intro x
  apply Pick.Live.packed_le
  intro i
  have u := ((h x.call).2 i).1
  exact (Pick.Content.body_bound _ _).trans (by gcongr)

theorem expansion_rate (late : 15≤k) :
    Rate (base k) (fun N (x : Focus k N) => Expand.price (N.size+1) (bodies x).length) := by
  have s := bodies_rate late
  have c := Rate.c (X:=Focus k)
  have w := (Rate.bits (X:=Focus k)).add (c 1)
  exact ((c 200).left (w.add (c 1))).left (s.add ((c 1).widen s.sign))

theorem rate (late : 15≤k) : Rate (2*base k) (price (k:=k)) := by
  have s := (expansion_rate late).double
  have d : Rate 0 (fun N (x : Focus k N) => x.low.length) := by
    refine Rate.bits.mono ?_
    filter_upwards [Focus.bounds late] with N h
    exact fun x => (h x).1
  exact (s.add ((Rate.c 1).widen s.sign)).add (field_rate d (Focus.run late))

theorem physical_rate (late : 15≤k) : Rate (2*base k) (fun N (x : Focus k N) => 2*price N x) :=
  (Rate.c 2).left (rate late)

end BitTape.Order.Selected
#print axioms BitTape.Order.Selected.physical_rate
