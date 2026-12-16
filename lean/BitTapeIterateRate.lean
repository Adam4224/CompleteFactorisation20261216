module

public import BitTapeIterate
public import BitYBackendRate

@[expose] public section

/-! The product budget uses linear growth in the incidence count
and iteration count separately. This is a bound on actual transitions
on all bit streams, including resets, for a prepared iteration. -/
namespace BitTape
open BitYBackend (Cost Rate)
open Filter

namespace Rates
variable {X : ℕ → Type} {a : ℝ} {u b w k t : Cost X}

/-- Local simulation with a polynomial workspace charge per visit,
plus all other movement, including remote fetches. -/
theorem local_work (visits : Rate a u) (small : Rate 0 w) (other : Rate a b)
    (p : ℕ) {cost : Cost X}
    (bound : ∀ᶠ N : ℕ in atTop, ∀ z, cost N z ≤ u N z * (w N z + 2)^p + b N z) :
    Rate a cost :=
  ((visits.right ((small.add (Rate.c 2)).pow p)).add other).mono bound

/-- The two charged factors are the iteration count and the number
of records. Widths enter only through a fixed power. -/
theorem repeated (passes : Rate a t) (records : Rate a u)
    (key : Rate 0 w) (scalar : Rate 0 k) (c p : ℕ) :
    Rate (2*a) (fun N z => c*(t N z+1)*(u N z+1)*(w N z+k N z+3)^p) := by
  have one := (Rate.c (X:=X) 1).widen passes.sign
  exact (((Rate.c c).left (passes.add one)).times (records.add one)).right
    (((key.add scalar).add (Rate.c 3)).pow p)

end Rates

namespace Iterate
open SparseSolverField (Seed)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitTape.Pass (vector weight)
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 5000000
set_option maxRecDepth 27000

structure Job where
  m : ℕ
  n : ℕ
  k : ℕ
  w : ℕ
  t : ℕ
  hm : m ≤ 2^w
  hn : n ≤ 2^w
  field : Seed k
  fw : Table m (List (Fin n))
  bw : Table n (List (Fin m))
  d : Table m (Code k)
  e : Table n (Code k)
  x : Table m (Code k)

def Job.records (j : Job) := weight j.fw + weight j.bw + j.m + j.n

def Job.time (j : Job) := 204*(j.t+1)*(j.records+1)*(j.w+j.k+3)^2

def Job.paid (j : Job) : Prop :=
  let a := Advance.prepared j.field j.fw j.bw j.d j.e j.w
  ∀ (p : ℕ) (r : Stream), (compile rule Repeat.done).Halts r
    (enter Repeat.start
      (Repeat.pair (List.replicate j.t Cell.mark) (Advance.setup a (vector j.w j.x))) p)
    (enter Repeat.done (Repeat.pair []
      (Advance.setup a (vector j.w ((step j.field j.fw j.bw j.d j.e)^[j.t] j.x)))) p)
    j.time

theorem Job.run (j : Job) : j.paid :=
  halts j.field j.fw j.bw j.d j.e j.hm j.hn j.t j.x

theorem family {X : ℕ → Type} {a : ℝ} (job : ∀ N, X N → Job)
    (passes : Rate a (fun N z => (job N z).t))
    (records : Rate a (fun N z => (job N z).records))
    (key : Rate 0 (fun N z => (job N z).w))
    (scalar : Rate 0 (fun N z => (job N z).k)) :
    Rate (2*a) (fun N z => (job N z).time) ∧ ∀ N z, (job N z).paid :=
  ⟨Rates.repeated passes records key scalar 204 2,fun N z => (job N z).run⟩

end Iterate
end BitTape
#print axioms BitTape.Rates.local_work
#print axioms BitTape.Iterate.family
