module

public import KalaiHenselRoot
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Astra 6.2. The printed Tonelli--Shanks repeated-square scan and updates. -/

namespace KalaiTonelli
variable {F : Type*} [Field F] [DecidableEq F]

/-- The least index i≤fuel for which the ith repeated square is one. -/
def squareIndex : ℕ → F → Option ℕ
  | 0, x => if x = 1 then some 0 else none
  | k + 1, x => if x = 1 then some 0 else (squareIndex k (x * x)).map Nat.succ

private theorem nextSquare (x : F) (j : ℕ) :
    (x * x) ^ (2 ^ j) = x ^ (2 ^ (j + 1)) := by
  rw [← pow_two, ← pow_mul, pow_succ' (2 : ℕ) j]

theorem square_index (x : F) (fuel : ℕ) (hx : x ^ (2 ^ fuel) = 1) :
    ∃ j, squareIndex fuel x = some j ∧ j ≤ fuel ∧ x ^ (2 ^ j) = 1 ∧
      ∀ i < j, x ^ (2 ^ i) ≠ 1 := by
  induction fuel generalizing x with
  | zero =>
    have h : x = 1 := by simpa using hx
    exact ⟨0, by simp [squareIndex, h], le_rfl, hx, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    by_cases h : x = 1
    · exact ⟨0, by simp [squareIndex, h], Nat.zero_le _, by simp [h],
        fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · obtain ⟨j, hj, hle, hpow, hmin⟩ := ih (x*x) ((nextSquare x k).trans hx)
      refine ⟨j+1, ?_, Nat.succ_le_succ hle, (nextSquare x j).symm.trans hpow, ?_⟩
      · simp [squareIndex, h, hj]
      · intro i hi
        cases i with
        | zero => simpa using h
        | succ i =>
          rw [← nextSquare x i]
          exact hmin i (Nat.lt_of_succ_lt_succ hi)

/-- Repeated squaring used to form b=c^(2^(m-i-1)). -/
def squareTimes : ℕ → F → F
  | 0, x => x
  | k + 1, x => squareTimes k (x * x)

theorem square_times (x : F) (k : ℕ) : squareTimes k x = x ^ (2 ^ k) := by
  induction k generalizing x with
  | zero => simp [squareTimes]
  | succ k ih =>
    rw [squareTimes, ih, nextSquare]

/-- The three printed algebraic invariants, using the half-order
equation for c. It gives c exact order 2^m in odd characteristic. -/
structure Invariant (a : F) (m : ℕ) (c t r : F) : Prop where
  positive : 0 < m
  cHalf : c ^ (2 ^ (m - 1)) = -1
  tHalf : t ^ (2 ^ (m - 1)) = 1
  root : r ^ 2 = a * t

theorem update_invariant {a c t r : F} {m i : ℕ}
    (hs : Invariant a m c t r)
    (hi : 0 < i) (him : i ≤ m - 1)
    (hti : t ^ (2 ^ i) = 1) (ht0 : t ^ (2 ^ (i - 1)) ≠ 1) :
    let b := squareTimes (m-i-1) c
    Invariant a i (b*b) (t*(b*b)) (r*b) := by
  let b := squareTimes (m-i-1) c
  have he : 2 ^ (i-1) * 2 = 2 ^ i := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
  have htHalf : t ^ (2 ^ (i-1)) = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left ht0
    rw [← pow_mul, he, hti]
  have hcHalf : (b*b) ^ (2 ^ (i-1)) = -1 := by
    have hexp : m-i-1+1+(i-1) = m-1 := by omega
    calc
      (b*b) ^ (2 ^ (i-1)) = c ^ (2 ^ (m-i-1) * 2 * 2 ^ (i-1)) := by
        dsimp only [b]
        rw [square_times, pow_mul, pow_mul, pow_two (c ^ (2 ^ (m-i-1)))]
      _ = c ^ (2 ^ (m-1)) := by rw [← pow_succ, ← pow_add, hexp]
      _ = -1 := hs.cHalf
  refine ⟨hi, hcHalf, ?_, ?_⟩
  · rw [mul_pow, htHalf, hcHalf]
    simp
  · rw [mul_pow, hs.root, pow_two b, mul_assoc]

/-- The actual loop updates r, t, c and m with the least successful
square index. Fuel counts outer iterations. -/
def loop : ℕ → ℕ → F → F → F → Option F
  | 0, _, _, t, r => if t = 1 then some r else none
  | fuel + 1, m, c, t, r =>
    if t = 1 then some r else
      match squareIndex (m-1) t with
      | none => none
      | some i =>
        let b := squareTimes (m-i-1) c
        loop fuel i (b*b) (t*(b*b)) (r*b)

theorem loop_root {a c t r : F} {m fuel : ℕ} (hs : Invariant a m c t r)
    (enough : m ≤ fuel) : ∃ w, loop fuel m c t r = some w ∧ w ^ 2 = a := by
  induction fuel generalizing m c t r with
  | zero => exact (Nat.not_lt_zero 0 (hs.positive.trans_le enough)).elim
  | succ fuel ih =>
    by_cases h : t = 1
    · refine ⟨r, by simp [loop, h], ?_⟩
      simpa [h] using hs.root
    · obtain ⟨i, hi, hb, hp, hmin⟩ := square_index t (m-1) hs.tHalf
      have hip : 0 < i := by
        by_contra! hi0
        have hi0' : i = 0 := by omega
        subst i
        exact h (by simpa using hp)
      have ht0 := hmin (i-1) (by omega)
      obtain ⟨w, hw, hroot⟩ := ih (update_invariant hs hip hb hp ht0) (by omega)
      exact ⟨w, by simpa only [loop, if_neg h, hi] using hw, hroot⟩

/-- Binary powering used in the three initial modular powers and in
both Euler tests. -/
def fastPow (x : F) : ℕ → F :=
  Nat.binaryRec 1 (fun bit _ y => if bit then y*y*x else y*y)

theorem fast_pow (x : F) (n : ℕ) : fastPow x n = x ^ n := by
  induction' n using Nat.binaryRec with bit n ih
  · simp [fastPow, Nat.binaryRec_zero]
  · rw [fastPow, Nat.binaryRec_eq]
    · change (if bit then fastPow x n * fastPow x n * x else fastPow x n * fastPow x n) =
        x ^ Nat.bit bit n
      rw [ih]
      cases bit
      · simp [Nat.bit_val, two_mul, pow_add]
      · simp [Nat.bit_val, two_mul, pow_add]
    · simp

/-- Divide by two while the positive input is even. -/
def splitTwos (n : ℕ) : ℕ × ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then
    let next := splitTwos (n / 2)
    (next.1 + 1, next.2)
  else (0, n)
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

theorem split_twos (n : ℕ) (hn : 0 < n) :
    n = 2 ^ (splitTwos n).1 * (splitTwos n).2 ∧
      0 < (splitTwos n).2 ∧ (splitTwos n).2 % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hd : 0 < n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      obtain ⟨hp, hqp, hq⟩ := ih (n / 2) hlt hd
      rw [splitTwos, dif_pos (show 0 < n ∧ n % 2 = 0 from ⟨hn, he⟩)]
      refine ⟨?_, hqp, hq⟩
      dsimp
      rw [pow_succ', mul_assoc, ← hp]
      omega
    · rw [splitTwos, dif_neg (fun h => he h.2)]
      simp only [pow_zero, one_mul, true_and]
      exact ⟨hn, by omega⟩


/-- beginRoot the printed Tonelli--Shanks state with p-1=2^s q. -/
def beginRoot (a z : F) (s q : ℕ) : Option F :=
  loop s s (fastPow z q) (fastPow a q) (fastPow a ((q+1)/2))

private theorem prime_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p - 1 = 2 * (p / 2) := by
  have hu := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2
  omega

theorem initialized_root {p s q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs : 0 < s) (hq : q % 2 = 1) (decomp : p - 1 = 2 ^ s * q)
    {a z : ZMod p} (ha : fastPow a (p / 2) = 1) (hz : fastPow z (p / 2) = -1) :
    ∃ w, beginRoot a z s q = some w ∧ w ^ 2 = a := by
  have hhalf : q * 2 ^ (s - 1) = p / 2 := by
    have hpiece : 2 ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hs]
    have he : 2 * (q * 2 ^ (s - 1)) = 2 * (p / 2) := by
      rw [← prime_half hp2, decomp, hpiece]
      ring
    omega
  have hpow : (q + 1) / 2 * 2 = q + 1 := by omega
  apply loop_root
  · refine ⟨hs, ?_, ?_, ?_⟩
    · rw [fast_pow, ← pow_mul, hhalf, ← fast_pow]
      exact hz
    · rw [fast_pow, ← pow_mul, hhalf, ← fast_pow]
      exact ha
    · rw [fast_pow, ← pow_mul, hpow, fast_pow, pow_succ']
  · exact le_rfl

/-- Euler's test followed by the native initialized solver. The explicit
candidate z is supplied by the independent nonresidue search. -/
def root {p : ℕ} [Fact p.Prime] (a z : ZMod p) : Option (ZMod p) :=
  if fastPow a (p / 2) = 1 ∧ fastPow z (p / 2) = -1 then
    let sq := splitTwos (p - 1)
    beginRoot a z sq.1 sq.2
  else none

theorem root_success {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a z : ZMod p}
    (ha : fastPow a (p / 2) = 1) (hz : fastPow z (p / 2) = -1) :
    ∃ w, root a z = some w ∧ w ^ 2 = a := by
  have hn : 0 < p - 1 := by have hh := (Fact.out : p.Prime).two_le; omega
  obtain ⟨hd, _, hq⟩ := split_twos (p-1) hn
  have hs : 0 < (splitTwos (p-1)).1 := by
    by_contra! hz'
    have he : (splitTwos (p-1)).1 = 0 := by omega
    have heq : p - 1 = (splitTwos (p - 1)).2 := by simpa [he] using hd
    have hp := prime_half hp2
    omega
  unfold root
  rw [if_pos (show fastPow a (p / 2) = 1 ∧ fastPow z (p / 2) = -1 from ⟨ha, hz⟩)]
  exact initialized_root hp2 hs hq hd ha hz


/-- The executable Euler test of a unit right-hand side. -/
theorem euler_unit {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    fastPow a (p/2) = 1 ↔ IsSquare a := by
  rw [fast_pow]
  exact (ZMod.euler_criterion p ha).symm

theorem nonresidue_euler {p : ℕ} [Fact p.Prime] {z : ZMod p}
    (hn : z ≠ 0) (hz : ¬IsSquare z) : fastPow z (p/2) = -1 := by
  rw [fast_pow]
  exact (ZMod.pow_div_two_eq_neg_one_or_one p hn).resolve_left
    (fun h => hz ((ZMod.euler_criterion p hn).mpr h))

/-- Produce a certified physical base root, checking the arithmetic
result before using it as an input to Hensel lifting. -/
def baseRoot (p : ℕ) [Fact p.Prime] (D : ℤ) (z : ZMod p) :
    Option (KalaiRootCRT.ModularRoot D p) :=
  (root (D : ZMod p) z).bind fun w =>
    if h : w ^ 2 = (D : ZMod p) then some ⟨w, h⟩ else none

theorem base_root_success (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ) (z : ZMod p)
    (hD : ¬(p : ℤ) ∣ D) (ha : IsSquare (D : ZMod p))
    (hn : z ≠ 0) (hz : ¬IsSquare z) :
    ∃ w, baseRoot p D z = some w := by
  have hD' : (D : ZMod p) ≠ 0 := fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  obtain ⟨w, hw, hs⟩ := root_success hp2 ((euler_unit hD').mpr ha) (nonresidue_euler hn hz)
  refine ⟨⟨w, hs⟩, ?_⟩
  simp [baseRoot, hw, hs]

theorem base_root_rejects_nonsquare (p : ℕ) [Fact p.Prime] (D : ℤ) (z : ZMod p)
    (hD : ¬(p : ℤ) ∣ D) (ha : ¬IsSquare (D : ZMod p)) :
    baseRoot p D z = none ∧
      ∀ e : ℕ, 0 < e → KalaiRootCRT.count D (p ^ e) = 0 := by
  have hD' : (D : ZMod p) ≠ 0 := fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  have he : ¬fastPow (D : ZMod p) (p/2) = 1 := fun h => ha ((euler_unit hD').mp h)
  refine ⟨by simp [baseRoot, root, he], fun e he' => ?_⟩
  apply KalaiHenselRoot.local_empty_of_base_empty he'
  rintro ⟨w⟩
  exact ha ⟨w.val, by simpa [pow_two] using w.property.symm⟩

/-- The odd-prime unit branch, with the nonresidue already drawn,
including the actual Hensel computation and the final fair sign. -/
def sampleUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ)
    (hD : ¬(p : ℤ) ∣ D) (z : ZMod p) (k : ℕ) (sign : Bool) :
    Option (KalaiRootCRT.ModularRoot D (p ^ (k + 1))) :=
  (baseRoot p D z).map fun w => KalaiHenselRoot.localRoot hp2 hD w k sign

/-- Every actual nonresidue output yields a bijective two-way local
sampler, with values in the physical CRT source type. -/
theorem sample_unit_bijective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ)
    (hD : ¬(p : ℤ) ∣ D) (z : ZMod p) (k : ℕ)
    (ha : IsSquare (D : ZMod p)) (hn : z ≠ 0) (hz : ¬IsSquare z) :
    ∃ f : Bool → KalaiRootCRT.ModularRoot D (p ^ (k+1)),
      Function.Bijective f ∧ ∀ b, sampleUnit p hp2 D hD z k b = some (f b) := by
  obtain ⟨w, hw⟩ := base_root_success p hp2 D z hD ha hn hz
  refine ⟨_, KalaiHenselRoot.local_root_bijective hp2 hD w k, fun b => ?_⟩
  simp [sampleUnit, hw]

section Example
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

example : root (13 : ZMod 17) 3 = some 8 := by decide +kernel
example : (sampleUnit 17 (by decide) 13 (by decide) 3 1 false).map
    (fun w => w.val.val) = some 59 := by decide +kernel
example : (sampleUnit 17 (by decide) 13 (by decide) 3 1 true).map
    (fun w => w.val.val) = some 230 := by decide +kernel
end Example


end KalaiTonelli

#print axioms KalaiTonelli.square_index
#print axioms KalaiTonelli.update_invariant
#print axioms KalaiTonelli.loop_root

#print axioms KalaiTonelli.fast_pow
#print axioms KalaiTonelli.split_twos
#print axioms KalaiTonelli.root_success
#print axioms KalaiTonelli.sample_unit_bijective
#print axioms KalaiTonelli.base_root_rejects_nonsquare
