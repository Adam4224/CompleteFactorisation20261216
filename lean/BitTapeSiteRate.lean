module

public import BitTapeSiteRun
public import BitTapeIterateRate
public import BitYSparseCoreRate

@[expose] public section

/-! Apply the same rate calculus as the charged proof to the full
physical controller, including setup, at the solver's literal sample
count 2m and field width. The number of columns is unrestricted. -/
namespace BitTape.Site
open BitYBackend (Rate Cost)
open SparseSupportTranspose (Table)
open SparseSolverField (Seed width)
open SparseRecoveryCodec (Code)
open BitTape.Pass (weight)
open Filter
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
attribute [local instance] eqSample eqObserve eqMask

def keyWidth (m n : ℕ) := (m+n).size

theorem key_fit (m n : ℕ) : m ≤ 2^keyWidth m n ∧ n ≤ 2^keyWidth m n := by
  have h := (Nat.lt_size_self (m+n)).le
  exact ⟨(Nat.le_add_right m n).trans h,(Nat.le_add_left n m).trans h⟩

def trialBound (i m n : ℕ) := bound i m n (keyWidth m n) (width m) (2*m)

theorem trial_rate {X : ℕ → Type} {a : ℝ} {i m n : Cost X}
    (inc : Rate a i) (rows : Rate a m) (cols : Rate a n) :
    Rate (2*a) (fun N z => trialBound (i N z) (m N z) (n N z)) := by
  have widthK := BitYSparseCore.width_rate rows
  have widthW := (rows.add cols).size
  have t := (Rate.c 2).left rows
  have size := (inc.add rows).add cols
  have p := (widthW.add widthK).add (Rate.c 3)
  have initial := ((Rate.c 1000).left (size.add ((Rate.c 1).widen inc.sign))).right (p.pow 3)
  exact initial.double.add (Rates.repeated t size widthW widthK 500 2)

structure Trial where
  m : ℕ
  n : ℕ
  s : Seed (width m)
  support : Table m (List (Fin n))
  distinct : ∀ i,(support.get i).Nodup
  d : Table m (Code (width m))
  e : Table n (Code (width m))
  u : Table m (Code (width m))
  x : Table m (Code (width m))

def Trial.time (j : Trial) := trialBound (weight j.support) j.m j.n

def Trial.paid (j : Trial) : Prop :=
  let w := keyWidth j.m j.n
  let t := 2*j.m
  ∀ p r, (compile rule done).Halts r
    (enter start (bank (initial j.s j.support j.d j.e j.u t j.x w)) p)
    (enter done (bank (finalLayout j.s j.support j.d j.e j.u t j.x w)) p)
    j.time

theorem Trial.run (j : Trial) : j.paid :=
  halts j.s j.support j.d j.e j.u _ j.x (key_fit j.m j.n).1 (key_fit j.m j.n).2 j.distinct

/-- Uniform over all reached instances, with no dependence on the
iteration history or on the tape of future random bits. -/
theorem observation_rate {X : ℕ → Type} {a : ℝ} (j : ∀ N,X N → Trial)
    (inc : Rate a (fun N z => weight (j N z).support))
    (rows : Rate a (fun N z => (j N z).m))
    (cols : Rate a (fun N z => (j N z).n)) :
    Rate (2*a) (fun N z => (j N z).time) ∧ ∀ N z,(j N z).paid :=
  ⟨trial_rate inc rows cols, fun N z => (j N z).run⟩

end BitTape.Site
#print axioms BitTape.Site.trial_rate
#print axioms BitTape.Site.observation_rate
