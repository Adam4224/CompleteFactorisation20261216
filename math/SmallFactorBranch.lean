module

public import GuardedCantorRecognition

@[expose] public section

/-! Astra 6.2. The first verified divisor actually returned by the bounded
genus-two loop, on the same fair blocks used for its arithmetic count. -/
noncomputable section
namespace SmallFactorBranch
open Filter GuardedCantorArithmetic GuardedCantorSpecialize
open GuardedCantorRecognition GenusTwoCompositeDraw
open scoped Classical Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev Divisor (a : ℕ) := {d : ℕ // proper a d}

def checked (a z : ℕ) [NeZero a] [Fact (1<a)] (b : Bits a) : Option (Divisor a) :=
  if inRange b then
    match GuardedCantorEndpoint.trial GuardedCantorSetup.setup (primeStages a z) (fromBits b) with
    | .factor d => if h : proper a d then some ⟨d,h⟩ else none
    | _ => none
  else none

theorem checked_none (a z : ℕ) [NeZero a] [Fact (1<a)] (b : Bits a) :
    checked a z b=none ↔ ¬(inRange b ∧ verifiedSplit (primeStages a z) (fromBits b)) := by
  classical
  unfold checked verifiedSplit
  by_cases range : inRange b
  · rw [if_pos range]
    cases GuardedCantorEndpoint.trial GuardedCantorSetup.setup (primeStages a z) (fromBits b) with
    | invalid => simp
    | ok _ => simp
    | factor d =>
      by_cases dgood : proper a d
      · simp [dgood,range]
      · simp [dgood,range]
  · simp [range]

/-- Read consecutive blocks in increasing order. Stop on the first
successful test, returning its value and proper-divisibility proof. -/
def first {α β : Type*} (test : α → Option β) : (n : ℕ) → (Fin n→α) → Option β
  | 0, _ => none
  | n+1, bits =>
    match test (bits 0) with
    | some b => some b
    | none => first test n (fun i => bits i.succ)

theorem first_none {α β : Type*} (test : α → Option β) (n : ℕ) (bits : Fin n→α) :
    first test n bits=none ↔ ∀i,test (bits i)=none := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    cases b : test (bits 0) with
    | some x =>
      simp only [first,b,Option.some_ne_none,false_iff]
      exact fun h => Option.some_ne_none x (b.symm.trans (h 0))
    | none =>
      simp only [first,b,ih]
      exact ⟨fun h i => Fin.cases b (fun j => h j) i,fun h i => h i.succ⟩

abbrev Blocks (a y L : ℕ) := Fin (SmallPart.trials (cutoffBits y) L)→Bits a

def split (a y L : ℕ) [NeZero a] [Fact (1<a)] (bits : Blocks a y L) : Option (Divisor a) :=
  first (checked a (cutoff y)) _ bits

theorem failedCount (a y L : ℕ) [NeZero a] [Fact (1<a)] :
    Nat.card {bits : Blocks a y L // split a y L bits=none}=
      (badBlock a (cutoff y))^(SmallPart.trials (cutoffBits y) L) := by
  have eq : (fun bits : Blocks a y L => split a y L bits=none)=
      (fun bits => ∀i, ¬(inRange (bits i) ∧ verifiedSplit (primeStages a (cutoff y)) (fromBits (bits i)))) := by
    funext bits
    simp only [split,first_none,checked_none]
  simpa only [eq] using
    (show Nat.card (Subtype (fun bits : Blocks a y L => split a y L bits=none))=_
      from eq ▸ failureTapesCard a (cutoff y) _)

theorem blockCard (a y L : ℕ) :
    Fintype.card (Blocks a y L)=(bitPopulation a)^(SmallPart.trials (cutoffBits y) L) := by
  simp [Blocks,bitPopulation,Bits]

theorem returnedFailure (rh : RiemannHypothesis) (lpp : PublishedFibres) :
    ∀ᶠ y : ℕ in atTop, ∀ (a p L : ℕ) [NeZero a] [Fact (1<a)],
      p.Prime → cutoff y<p → p≤y → p∣a → ¬a.Prime → (∀ k≥2,a≠p^k) →
      (Nat.card {bits : Blocks a y L // split a y L bits=none}:ℝ) /
      (Fintype.card (Blocks a y L):ℝ) ≤ Real.exp (-64*(L:ℝ)) := by
  filter_upwards [unresolvedFailure rh lpp] with y price
  intro a p L _ _ hp hz hy hpa ha hpow
  rw [failedCount,blockCard,Nat.cast_pow,Nat.cast_pow]
  exact price a p L hp hz hy hpa ha hpow

end SmallFactorBranch
#print axioms SmallFactorBranch.returnedFailure
