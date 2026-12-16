module

public import BitYPublicPlanAdapter
public import BitYBackendRate

@[expose] public section

/-! For each fixed dovetail index the complete prepared integer schedule
and the physical slot cutoff take polynomially many visits. -/
noncomputable section
namespace BitYPublic.Plan
open BitYBackend
set_option maxHeartbeats 1800000
variable {X : ℕ → Type}

theorem price_rate (k : ℕ) (t : Coeff) :
    Rate 0 (fun N (_ : X N) => price k N t) :=
  (((Rate.c (k+mass t)).add Rate.bits).add (Rate.c 2)).pow exp
theorem row_rate (k : ℕ) (t : Line) :
    Rate 0 (fun N (_ : X N) => rowCost k N t) :=
  (((price_rate k t.1).add (price_rate k t.2.1)).add (price_rate k t.2.2)).add (Rate.c 22)
theorem rows_rate (k : ℕ) (ts : List Line) :
    Rate 0 (fun N (_ : X N) => rowsCost k N ts) := by
  induction ts with
  | nil => exact Rate.c 6
  | cons t ts ih => exact ((row_rate k t).add ih).add (Rate.c 65)
theorem schedule_rate (k : ℕ) (p : Plan) :
    Rate 0 (fun N (_ : X N) => scheduleCost k N p) := by
  have s := Rate.bits (X:=X)
  have a := (((Rate.c k).add s).add (Rate.c 2)).pow (BitYSeed.exp BitYSeed.fast_auxiliaryHeight)
  have d := (a.add (price_rate k p.2.1)).add (price_rate k p.2.2.1)
  exact ((d.add (row_rate k p.2.2.2.1)).add (rows_rate k p.2.2.2.2)).add (Rate.c 160)
theorem mount_rate (k : ℕ) : Rate 0 (fun N (_ : X N) => mountCost k N) :=
  ((Rate.c (fee k)).add (schedule_rate k (prepare k))).add (Rate.c 12)
theorem raw_rate (k : ℕ) : Rate 0 (fun N (_ : X N) => rawCost k N) :=
  ((Rate.c (fee k)).add (price_rate k (prepare k).1)).add (Rate.c 30)

end BitYPublic.Plan
#print axioms BitYPublic.Plan.raw_rate
#print axioms BitYPublic.Plan.mount_rate
