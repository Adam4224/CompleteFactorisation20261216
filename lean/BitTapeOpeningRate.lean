module

public import BitTapeOpeningRun

@[expose] public section

noncomputable section
namespace BitTape.Opening
open BitXCode (T num)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open BitYPre (reportedTree)
open BitPublicAttempt (Ready)
open MainInternalChildLoop (Outcome)
open TreeIO (width tape)
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 23000
variable {k N : ℕ} {w t u : List Bool}

open Filter
open BitYBackend (Rate)
variable {X : ℕ → Type}

theorem poly {q : ℕ → ℕ} (s : BitYFeasible.Small Nat.size q) :
    Rate (X:=X) 0 (fun N _ => q N) := by
  obtain ⟨j,h⟩ := s
  exact (((Rate.bits (X:=X)).add (.c 2)).pow j).mono (Eventually.of_forall fun _ _ => h _)

theorem bill_rate (late : 15≤k) : Rate (X:=X) 0 (fun N _ => bill k N) :=
  (((BitYSeedBuild.total_rate X late).add (poly (BitYDispatch.small_setup k))).add
    (poly (BitYReaders.total_small k))).add (.c 200)

theorem work_rate (late : 15≤k) : Rate (X:=X) 0 (fun N _ => work k N) := by
  have b := bill_rate (X:=X) late
  have d : Rate (X:=X) 0 (fun N _ => limit k N) := ((Rate.c 10).left b).add (.c 1)
  have r : Rate (X:=X) 0 (fun N _ => room k N) :=
    ((Rate.c 20).left (((d.add (.c k.size)).add .bits).add (.c 1))).add
      ((b.add ((Rate.c 24).left d)).add (.c 70))
  have f := (r.add (.c 2)).pow (TreeIO.each code).choose
  exact (f.add (.c 1)).add ((d.left (f.add (.c 9))).add (.c 1))

theorem rate (late : 15≤k) : Rate (X:=X) 0 (fun N _ => cost k N) :=
  ((work_rate late).add (.c 1)).add (((Rate.c 5).left .bits).add (.c 10))

end BitTape.Opening
#print axioms BitTape.Opening.work_rate
