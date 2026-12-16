module

public import BitProbeDenseForest
public import NativeLiteralPrimeTest

@[expose] public section

/-! The executable proposal tests the literal prime address and sorts
only the roots just returned. Arithmetic instructions use a square
schoolbook price on padded words. The bit clock for the primality
test is separate. -/
namespace BitProbeDensePaid
open NativeProbeLiteralProposal (Guard RootTape Tape index)
open NativeProbePrimeAddress (Choice value)
open NativeSampledPolynomial (ofForm)
open SignedCertificates (Probe)
open NativeLiteralPrimeTest (constant test)
open NativePrimeInstructionClock (meteredTest test_value bitClock bitClock_bound)
open BitProbeDenseForest (field field_value field_bound fieldCap)
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 23000

variable {α : ℕ} (F : FieldIncidences.Form α) (x d b : ℕ)

def orderCharge (count b : ℕ) := 128*((count+1)^2+(b+1))

def roots (a : Choice x) (hp : (value a).Prime) (H : Guard (ofForm F) x d)
    (t : RootTape x d b) : Option (List (Probe (ofForm F))) × ℕ :=
  let r := field F x d b (α+d+2) a hp t
  match seen : r.1 with
  | none => (none,r.2+1)
  | some rs =>
    let h := (NativeProbeOperationalRoots.fieldRun_eq (ofForm F) x d b a hp H t).symm.trans
      ((BitProbeDenseProposal.fieldRun_value F x d b a hp t).symm.trans
        ((field_value F x d b (α+d+2) a hp t).symm.trans seen))
    let probes : List (Probe (ofForm F)) := rs.pmap (fun z hz => ⟨value a,hp,z,hz⟩)
      (NativeProbeLiteralProposal.fieldRun_valid (ofForm F) x d b a hp H t h)
    (some (probes.mergeSort (fun u v => Nat.pair u.r.val u.p ≤ Nat.pair v.r.val v.p)),
      r.2+orderCharge rs.length b)

theorem roots_value (a : Choice x) (hp : (value a).Prime) (H : Guard (ofForm F) x d)
    (t : RootTape x d b) :
    (roots F x d b a hp H t).1 = BitProbeDenseProposal.rootList F x d b a hp H t := by
  have h := field_value F x d b (α+d+2) a hp t
  unfold roots BitProbeDenseProposal.rootList
  dsimp only
  split <;> split
  · rfl
  · next ha rs hb => exact False.elim (Option.some_ne_none _ (hb.symm.trans (h.symm.trans ha)))
  · next rs ha hb => exact False.elim (Option.some_ne_none _ (ha.symm.trans (h.trans hb)))
  · next a' ha b' hb =>
    have eq : a'=b' := Option.some.inj (ha.symm.trans (h.trans hb))
    subst b'
    rfl

def rootsCap (α x d b : ℕ) := fieldCap d b (α+d+2) x.size+orderCharge d b

theorem roots_bound (a : Choice x) (hp : (value a).Prime) (H : Guard (ofForm F) x d)
    (t : RootTape x d b) :
    (roots F x d b a hp H t).2 ≤ rootsCap α x d b := by
  let _ : Fact (value a).Prime := ⟨hp⟩
  have hw := Nat.size_le_size (Finset.mem_Ioc.mp (NativeProbePrimeAddress.member a)).2
  have w := field_bound F x d b (α+d+2) x.size a hp t H (by omega) (by omega) hw
  unfold roots rootsCap
  dsimp only
  split
  · exact Nat.add_le_add w (by unfold orderCharge; omega)
  next rs seen =>
    have h := (NativeProbeOperationalRoots.fieldRun_eq (ofForm F) x d b a hp H t).symm.trans
      ((BitProbeDenseProposal.fieldRun_value F x d b a hp t).symm.trans
        ((field_value F x d b (α+d+2) a hp t).symm.trans seen))
    have good := NativeProbeLiteralProposal.fieldRun_sound (ofForm F) x d b a hp H t h
    let g := normalize (NativeProbeOrderedRoots.reduced (ofForm F) (value a))
    have small : rs.length ≤ d := by
      change Multiset.card (rs : Multiset (ZMod (value a))) ≤ d
      rw [good]
      apply (Polynomial.card_roots' _).trans
      apply (NativeProbeSplitCore.start_degree g (Polynomial.monic_normalize (H.good a))).trans
      unfold g NativeProbeOrderedRoots.reduced
      rw [Polynomial.natDegree_normalize]
      exact Polynomial.natDegree_map_le.trans H.degree
    exact Nat.add_le_add w (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) 2) _))

def width (F : FieldIncidences.Form α) : ℕ :=
  (List.ofFn fun i => (F i).natAbs.size).foldl max 1

/-- The padded width includes the ambient address, signed coefficients,
bounded counters and a quadratic allowance for extended Euclid. -/
def unitCost (A c x d b : ℕ) :=
  (64*(A+c+x.size+d+b.size+2)^2)^2

def primeCap (x : ℕ) := 128*(constant+1)*(8+constant.size)^2*(x.size+1)^8

def cap (A α c x d b : ℕ) :=
  primeCap x+(rootsCap α x d b+32*(α+1))*unitCost A c x d b

variable (correct : ∀ p, test p=true ↔ p.Prime)
def paid (A : ℕ) (H : Guard (ofForm F) x d) (t : Tape x d b) : Option (Probe (ofForm F)) × ℕ :=
  let p := value t.1
  let u := unitCost A (width F) x d b
  let q := meteredTest constant p
  let bill := q.2*(8*(p.size+1)+constant.size)^2
  if hp : q.1=true then
    let prime := (correct p).mp ((test_value constant p).symm.trans hp)
    let result := roots F x d b t.1 prime H t.2.2
    let pick := do
      let list ← result.1
      let i ← index x d b t.2.1
      list[i.val]?
    (pick,bill+(result.2+32*(α+1))*u)
  else (none,bill+32*(α+1)*u)

theorem paid_value (A : ℕ) (H : Guard (ofForm F) x d) (t : Tape x d b) :
    (paid F x d b correct A H t).1 =
    BitProbeDenseProposal.withPrime F x d b test correct H t := by
  unfold paid BitProbeDenseProposal.withPrime
  dsimp only
  have e : (meteredTest constant (value t.1)).1 = test (value t.1) := test_value _ _
  split <;> split
  · simp only [roots_value]
  · rename_i h k
    exact (k (e.symm.trans h)).elim
  · rename_i h k
    exact (h (e.trans k)).elim
  · rfl

theorem paid_bound (A : ℕ) (H : Guard (ofForm F) x d) (t : Tape x d b) :
    (paid F x d b correct A H t).2 ≤ cap A α (width F) x d b := by
  have h := Nat.size_le_size (Finset.mem_Ioc.mp (NativeProbePrimeAddress.member t.1)).2
  have p : bitClock constant (value t.1) ≤ primeCap x :=
    (bitClock_bound _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 8))
  unfold paid cap
  dsimp only
  split
  · exact Nat.add_le_add p (Nat.mul_le_mul_right _ (Nat.add_le_add_right (roots_bound _ _ _ _ _ _ _ _) _))
  · exact Nat.add_le_add p (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end BitProbeDensePaid

set_option linter.hashCommand false in
#print axioms BitProbeDensePaid.paid_value
set_option linter.hashCommand false in
#print axioms BitProbeDensePaid.paid_bound
