module

public import BitYLastPaid
public import BitYLastRate
public import BitYLastTwo
public import BitYLastLoop
public import BitYFlagReportBind

@[expose] public section

/-! Three remaining visit estimates on the installed implementation.
All post-probe dispatch, early exits, preparation, the public queue
and the sparse solver are included in the reduction. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYResume (Request)
open BitYBackend (Rate Cost)
open BitYDispatch (ceiling)
open Filter

variable {k : ℕ}

noncomputable def stages (k : ℕ) := fun N (z : Record k N) => z.stage
def starts (k : ℕ) := fun N (z : Record k N) => z.s
def scalars (k : ℕ) := fun N (z : Record k N) => z.xs

def Auxiliary (k : ℕ) :=
  ∃ L : Cost (Record k), Rate 0 L ∧ ∀ᶠ N : ℕ in atTop,∀ z : Record k N,
    BitYFlagLaunch.PartsReports z.visit z.stage.g (L N z)

def Work (k : ℕ) :=
  Prices k Private.Price ∧ Auxiliary k ∧
    Backend.TwoCalls (stages k) (starts k) (scalars k)

theorem joined (late : 15≤k) (work : Work k) : Drivers k := by
  obtain ⟨priv,point,recost⟩ := work
  have steps : Stage.Trials (stages k) := BitYFlagLaunch.parts_reached (X:=Record k) late
    (fun _ z=>z.visit) (fun _ z=>z.stage.g) point
  have captured : Prices k PrivateTime := by
    obtain ⟨p,g,hi,fast,h⟩ := priv
    have raw := (BitYPublic.Plan.raw_rate (X:=Request k) k).widen fast.sign
    exact ⟨p,_,hi,((fast.add ((Rate.c 100).widen fast.sign)).add raw).add
      ((Rate.c 500).widen fast.sign),h.mono fun _ run q=>Private.paid q (run q)⟩
  have last := Backend.terminal late (stages k) (starts k) (scalars k)
    (fun _ _=>rfl) (fun _ z=>z.prior) recost
  obtain ⟨a,f,gap,price,run⟩ := Stage.uniform (Y:=Request k) (stages k) late steps last
  have left := overhead_rate late (quota_rate late)
  have lt : LateAuxiliarySchedule.base k < ceiling k :=
    lt_trans (lt_add_of_pos_right _ (BitYPivot.charge_pos late)) (slack late)
  let b := LateAuxiliarySchedule.base k
  refine ⟨captured,max b a,_,max_lt lt gap,
    (left.widen (le_max_left b a)).add (price.widen (le_max_right b a)),?_⟩
  filter_upwards [run] with N paid
  intro q
  exact all_exits q paid

theorem from_work (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (work : ∃ᶠ k : ℕ in atTop, Work k) :
    ∃ᶠ k : ℕ in atTop, BitYRate.Rate BitYMachine.code k rh grh :=
  sufficient rh grh ((work.and_eventually (eventually_ge_atTop 15)).mono fun _ h=>joined h.2 h.1)

end
end BitYLast
#print axioms BitYLast.joined
#print axioms BitYLast.from_work
