module

public import BitTapeRationalTrialPhysical
public import BitTapePickFair

@[expose] public section

/-! The solver failure law survives all later processing of the sample.
The bound here is for the sparse status, separate from the other two. -/
noncomputable section
namespace BitTape.Rational.Trial
open BitYBackend (Call Final Rate)
open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open _root_.Filter
open BitTape.Pick
open BitTape.Pick.Live (actual)
open BitTape.Pick.Finish (m n packet sample)
open SparseSolverField (Seed width)
open BitTape.Law (seeds)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 200000
variable {k N : ℕ}
variable (x : Call k N) (s : Seed (width (Fintype.card (Fin x.rows)))) (i : Fin x.rows)
variable (xs : Stage.Log N)

theorem movement (late : 15≤k) {X : ℕ → Type} (call : ∀ N, X N → Call k N)
    (log : ∀ N, X N → Stage.Log N)
    (order : ∀ N z, ((log N z).map Prod.fst).Pairwise (·<·))
    (fit : ∀ N z, ∀ a∈log N z, a.1 < raw k N) :
    Rate (2*base k) (fun N z=>time (call N z) (log N z)) := by
  have h := Finish.movement late call log order fit
  have g := (Build.Flat.rate late).pull call
  exact (h.add ((Rate.c 2).widen h.sign)).add ((Rate.c 2).left g.double)

theorem final_rate (late : 15≤k) :
    Rate (2*base k) (fun N (z : Final k N)=>time z.call z.scalars) := by
  have h := Finish.final_rate late
  have g := (Build.Flat.rate late).pull fun N (z : Final k N)=>z.call
  exact (h.add ((Rate.c 2).widen h.sign)).add ((Rate.c 2).left g.double)

theorem eventual (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ x : Call k N,
    ∀ (s : Seed (width (m x))) (i : Fin x.rows) (xs : Stage.Log N),
    (xs.map Prod.fst).Pairwise (·<·) → (∀ a∈xs,a.1<raw k N) →
    ∀ (clock start p : ℕ) (r : Stream),
    machine.Halts r (fromInput x s i xs start p) (stoppedState x s i xs clock start p r)
      (time x xs) := by
  filter_upwards [Build.Live.eventual late,eventually_gt_atTop 1] with N h big
  intro z s i xs ord fit
  exact halts z s i xs big (h z) ord fit

def failed (start p : ℕ) : Set Stream :=
  Pipeline.negative machine (fromInput x s i xs start p) (time x xs) statusPort

variable (big : 1<N) (good : Build.Live.Ready x)
  (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs,a.1 < raw k N)
  (start : ℕ)
include big good order fit

theorem failed_eq (p : ℕ) : failed x s i xs start p = Fair.failed s (actual x) i p := by
  apply Set.ext
  intro r
  have h := physical x s i xs big good order fit 0 start p r
  exact Pipeline.negative_iff h.1 h.2.2.1

open BitZFair (law)
open MeasureTheory

theorem tail (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    let bits := Law.size (m x) (n x) (width (m x))
    law.real (failed x s i xs start p ∩ Fair.drop (p+bits) ⁻¹' S) =
      law.real (failed x s i xs start p) * law.real S := by
  rw [failed_eq x s i xs big good order fit start]
  exact Fair.failed_tail s (actual x) i p hs

theorem failure
    (feasible : RetainedPivotMarkCore.Feasible (Pick.Live.matrix x.chart.2) i) (p : ℕ) :
    (16*m x:ℝ) * law.real (failed x s i xs start p) ≤ 1 := by
  rw [failed_eq x s i xs big good order fit start]
  exact Fair.failure s (actual x) i feasible p

end BitTape.Rational.Trial
#print axioms BitTape.Rational.Trial.eventual
#print axioms BitTape.Rational.Trial.final_rate
#print axioms BitTape.Rational.Trial.failure
#print axioms BitTape.Rational.Trial.tail
