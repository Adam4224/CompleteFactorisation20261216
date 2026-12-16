module

public import GuardedEllipticArithmetic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! Astra 6.2. The actual bounded scalar chain in the elliptic trial,
including the use of every intermediate prime-power prefix. -/

namespace GuardedEllipticStages
open GenusTwoCompositeDraw GuardedCantorArithmetic GuardedEllipticArithmetic
open WeierstrassCurve.Affine

variable {n p q : ℕ}

def multiply (A : ZMod n) (P : RawPoint (ZMod n)) (k : ℕ) :
    Result (RawPoint (ZMod n)) :=
  if k=0 then .ok .infinity
  else (multiply A P k.div2).bind fun half =>
    (add A half half).bind fun twice =>
      if k.bodd then add A twice P else .ok twice
termination_by k
decreasing_by exact Nat.binaryRec_decreasing ‹k≠0›

theorem multiplySound [NeZero n] [Fact p.Prime] (hp : p∣n)
    (A B : ZMod n) (P : RawPoint (ZMod n))
    (Pp : (model (red hp A) (red hp B)).toAffine.Point)
    (point : P.map (red hp)=coordinates Pp) (k : ℕ) :
    sound n (fun Z => Z.map (red hp)=coordinates (k • Pp)) (multiply A P k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [multiply]
    by_cases zero : k=0
    · rw [if_pos zero, zero, zero_nsmul]
      rfl
    rw [if_neg zero]
    apply bindSound (ih k.div2 (Nat.binaryRec_decreasing zero))
    intro half halfEq
    apply bindSound (addSound hp A B half half _ _ halfEq halfEq)
    intro twice twiceEq
    rw [←add_nsmul, ←two_mul] at twiceEq
    have split := Nat.bodd_add_div2 k
    cases bit : k.bodd with
    | false =>
      simp only [bit, Bool.false_eq_true, if_false]
      rw [bit] at split
      have key : 2*k.div2=k := by simpa using split
      simpa only [sound, key] using twiceEq
    | true =>
      simp only [bit, if_true]
      rw [bit] at split
      have key : 2*k.div2+1=k := (Nat.add_comm _ _).trans split
      have result := addSound hp A B twice P _ _ twiceEq point
      have sum : (2*k.div2) • Pp + Pp = k • Pp := calc
        _ = (2*k.div2) • Pp + (1:ℕ) • Pp := by rw [one_nsmul]
        _ = k • Pp := by rw [←add_nsmul, key]
      simpa only [sum] using result

def stages (A : ZMod n) : List ℕ → RawPoint (ZMod n) → Result (RawPoint (ZMod n))
  | [], P => .ok P
  | k::ks, P => (multiply A P k).bind (stages A ks)

theorem stagesSound [NeZero n] [Fact p.Prime] (hp : p∣n)
    (A B : ZMod n) (P : RawPoint (ZMod n))
    (Pp : (model (red hp A) (red hp B)).toAffine.Point)
    (point : P.map (red hp)=coordinates Pp) (ks : List ℕ) :
    sound n (fun Z => Z.map (red hp)=coordinates (ks.prod • Pp)) (stages A ks P) := by
  induction ks generalizing P Pp with
  | nil => simpa only [stages, sound, List.prod_nil, one_nsmul] using point
  | cons k ks ih =>
    rw [stages]
    apply bindSound (multiplySound hp A B P Pp point k)
    intro next ne
    have exponent : (k::ks).prod • Pp = ks.prod • (k • Pp) := by
      rw [List.prod_cons]
      exact mul_nsmul Pp k ks.prod
    simpa only [exponent] using ih next (k • Pp) ne

theorem stagesAppend (A : ZMod n) (pre post : List ℕ) (P : RawPoint (ZMod n)) :
    stages A (pre++post) P=(stages A pre P).bind (stages A post) := by
  induction pre generalizing P with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, stages]
    cases multiply A P k <;> simp [Result.bind, ih]

/-- A disagreement at any retained prefix forces the checked routine to
return a proper divisor, even when either prime is repeated in the modulus. -/
theorem factorAtPrefix [NeZero n] [Fact p.Prime] [Fact q.Prime]
    (hp : p∣n) (hq : q∣n) (A B : ZMod n) (P : RawPoint (ZMod n))
    (Pp : (model (red hp A) (red hp B)).toAffine.Point)
    (Pq : (model (red hq A) (red hq B)).toAffine.Point)
    (ep : P.map (red hp)=coordinates Pp) (eq : P.map (red hq)=coordinates Pq)
    (pre post : List ℕ) (discord : (pre.prod • Pp=0) ≠ (pre.prod • Pq=0)) :
    ∃ d, proper n d ∧ stages A (pre++post) P=.factor d := by
  have first := stagesSound hp A B P Pp ep pre
  have second := stagesSound hq A B P Pq eq pre
  rw [stagesAppend]
  cases e : stages A pre P with
  | invalid =>
    rw [e] at first
    exact first.elim
  | factor d =>
    rw [e] at first
    exact ⟨d,first,rfl⟩
  | ok Z =>
    rw [e] at first second
    change Z.map (red hp)=coordinates (pre.prod • Pp) at first
    change Z.map (red hq)=coordinates (pre.prod • Pq) at second
    have checkp := congrArg RawPoint.isInfinity first
    have checkq := congrArg RawPoint.isInfinity second
    rw [mapInfinity] at checkp checkq
    apply (discord (propext ?_)).elim
    rw [←infinity_iff, ←infinity_iff, ←checkp, ←checkq]

def upper (y : ℕ) := y+1+Nat.sqrt (4*y)

/-- Enumerate the primes in increasing order, including two, and
apply each prime repeatedly rather than replacing the block by an
arbitrary chain for its prime power. -/
def cutoffPrimes (w : ℕ) : List ℕ :=
  (List.range (w+1)).filter fun r => decide r.Prime

def printedStages (y w : ℕ) : List ℕ :=
  (cutoffPrimes w).flatMap
    (fun r => List.replicate (Nat.log r (upper y)) r)

theorem memCutoffPrimes {w r : ℕ} : r∈cutoffPrimes w ↔ r≤w ∧ r.Prime := by
  simp [cutoffPrimes, List.mem_filter, Nat.lt_succ_iff]

theorem printedStagePrime {y w r : ℕ} (mem : r∈printedStages y w) : r.Prime := by
  rcases List.mem_flatMap.mp mem with ⟨s, hs, hr⟩
  have eq : r=s := (List.mem_replicate.mp hr).2
  rw [eq]
  exact (memCutoffPrimes.mp hs).2

/-- The repeated exponent is exactly the maximal allowed exponent. -/
theorem printedExponent (y r j : ℕ) (prime : r.Prime) :
    r^j≤upper y ↔ j≤Nat.log r (upper y) := by
  exact (Nat.le_log_iff_pow_le prime.one_lt (by unfold upper; omega)).symm

private theorem blockDivides {y w r : ℕ} (mem : r∈cutoffPrimes w) :
    r^Nat.log r (upper y) ∣ (printedStages y w).prod := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  unfold printedStages
  rw [split, List.flatMap_append, List.flatMap_cons, List.prod_append,
    List.prod_append, List.prod_replicate]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Smoothness concerns the prime support. Their full powers are paid
up to the Hasse bound even when the powers exceed the smoothness cutoff. -/
theorem printedDivisible (y w m : ℕ) (positive : m≠0) (bound : m≤upper y)
    (smooth : ∀ r∈m.primeFactors, r≤w) : m ∣ (printedStages y w).prod := by
  have product : (printedStages y w).prod≠0 := List.prod_ne_zero
    (fun mem => Nat.not_prime_zero (printedStagePrime mem))
  apply (Nat.factorization_le_iff_dvd positive product).mp
  intro r
  by_cases zero : m.factorization r=0
  · rw [zero]; exact Nat.zero_le _
  have active : r∈m.primeFactors := Finsupp.mem_support_iff.mpr zero
  have pp := Nat.prime_of_mem_primeFactors active
  have power : r^m.factorization r ∣ m :=
    (pp.pow_dvd_iff_le_factorization positive).mpr le_rfl
  have expBound : m.factorization r≤Nat.log r (upper y) :=
    (printedExponent y r _ pp).mp ((Nat.le_of_dvd (Nat.pos_of_ne_zero positive) power).trans bound)
  apply (pp.pow_dvd_iff_le_factorization product).mp
  exact (pow_dvd_pow r expBound).trans (blockDivides (memCutoffPrimes.mpr ⟨smooth r active,pp⟩))

/-- An annihilated nonidentity point has a first zero among the
uncompressed prefixes, with the stage responsible for the change. -/
theorem transition {G : Type*} [AddMonoid G] (ks : List ℕ) (P : G)
    (start : P≠0) (finish : ks.prod • P=0) :
    ∃ pre r post, ks=pre++r::post ∧ pre.prod • P≠0 ∧ (pre++[r]).prod • P=0 := by
  induction ks generalizing P with
  | nil => exact (start (by simpa using finish)).elim
  | cons k ks ih =>
    by_cases hit : k • P=0
    · exact ⟨[],k,ks,rfl,by simpa,by simpa using hit⟩
    have final : ks.prod • (k • P)=0 := by
      rw [←mul_nsmul]
      simpa only [List.prod_cons] using finish
    obtain ⟨pre,r,post,split,before,after⟩ := ih (k • P) hit final
    refine ⟨k::pre,r,post,by rw [split]; rfl,?_,?_⟩
    · rwa [List.prod_cons, mul_nsmul]
    · rwa [List.cons_append, List.prod_cons, mul_nsmul]

/-- If a stage is coprime to the order of the second curve group, its
zero flag is unchanged even when the target group changes flag. -/
theorem fixedFlag {G : Type*} [AddGroup G] (Q : G) (pre : List ℕ)
    (r : ℕ) (cop : (Nat.card G).Coprime r) :
    ((pre++[r]).prod • Q=0) ↔ (pre.prod • Q=0) := by
  rw [List.prod_append, List.prod_singleton, mul_nsmul]
  constructor
  · intro h
    apply (nsmulCoprime cop).injective
    exact h.trans (nsmulCoprime_zero cop).symm
  · intro h
    rw [h, nsmul_zero]

end GuardedEllipticStages
