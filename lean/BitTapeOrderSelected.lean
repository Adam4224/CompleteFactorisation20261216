module

public import BitTapeOrderExpand
public import BitTapeOrderSelectedRate

@[expose] public section

/-! Public itinerary callback. Parameters, key and selected rows are
preserved and the expanded temporary point tape is consumed. -/
namespace BitTape.Order.Selected
open BitTape.Order.Lift (Slot Mem put)
open BitYBackend (Focus Rate)
open BitPublicBackendClock (fieldRun)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
variable {k N : ℕ}


def before (l : LiteralPublicOrder.Word) (a : ℤ) (m : ZMod N) (u v : Stream.L) :=
  put (put (Field.input l a m []) 8 u) 9 v

theorem mount (l : LiteralPublicOrder.Word) (a : ℤ) (m : ZMod N) (u v : Stream.L)
    (xs : List MainInternalRequestLoop.Atom) (y : MainInternalChildLoop.Outcome N (ZMod N))
    (n t : ℕ)
    (first : Expand.block.Exec (Add.bank u v []) (Add.bank u v (Field.points xs)) n)
    (last : Field.block.Exec (Field.input l a m xs) (Field.output l a m y) t) :
    block.Exec (before l a m u v) (put (before l a m u v) 5 (Answer.result y)) (n+1+t) := by
  let s := before l a m u v
  have e := Lift.store first 8 9 7 s
  have g := pass.subrun last (m:=put s 7 (Field.points xs)) (s:=put s 5 (Answer.result y))
    (by intro i;fin_cases i <;> rfl) (by intro i;fin_cases i <;> rfl)
    (by
      intro i h
      have e : i ≠ 5 := by intro r;subst i;cases h
      have f : i ≠ 7 := by intro r;subst i;cases h
      simp [put,e,f])
  exact e.seq g

theorem evaluated (x : Focus k N) (big : 1<N)
    (fit : ∀ i∈x.call.ids,∀ r∈x.call.archive.record i,r.1.2≤N.size+1) :
    block.Exec (input x) (output x) (price N x) := by
  let _ := x.call.nz
  have h := Field.exec 0 x.call.archive x.call.F x.call.ids x.slot big
  rw [BitPublicBackendClock.field_value 0 (NeZero.pos N)] at h
  exact mount x.low (x.call.F.proposal x.slot).A (Field.point x.call.F x.slot)
    (Params.key x) (bodies x) x.atoms (result x) _ _
    (Expand.exec x.call.archive x.call.ids x.slot _ fit) h

theorem exec (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Focus k N, block.Exec (input x) (output x) (price N x) := by
  filter_upwards [BitYBackend.Call.reached late,eventually_gt_atTop (1:ℕ)] with N h big
  intro x
  exact evaluated x big fun i _ => ((h x.call).2 i).2

theorem paid (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ x : Focus k N, block.Paid (input x) (output x) (2*price N x) := by
  filter_upwards [exec late] with N h
  exact fun x => (h x).paid

theorem physical (late : 15≤k) :
    Rate (2*base k) (fun N (x : Focus k N) => 2*price N x) ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : Focus k N, block.Paid (input x) (output x) (2*price N x) :=
  ⟨physical_rate late, paid late⟩

end BitTape.Order.Selected
#print axioms BitTape.Order.Selected.physical
