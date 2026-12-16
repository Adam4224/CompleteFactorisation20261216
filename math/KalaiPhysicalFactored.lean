module

public import KalaiVisitLaw
public import KalaiCappedDraw
public import KalaiExactCoin

@[expose] public section

/-! Astra 6.2. The bounded Kalai recurrence is the output law of the
actual decreasing integer histories with factor appends and early cap. -/

namespace KalaiPhysicalFactored
open Finset KalaiVisitLaw
open scoped BigOperators

abbrev Next (m : ℕ) := ↥(Icc 2 m)

/-- One fresh uniform choice in [1,m], with the terminal choice one
represented separately. There is no terminal history when fuel is zero. -/
def History : ℕ → ℕ → Type
  | 0, _ => Empty
  | fuel + 1, m => Unit ⊕ (Σ j : Next m, History fuel j.val)

instance historyFintype : (t m : ℕ) → Fintype (History t m)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | t + 1, m =>
    letI (j : Next m) := historyFintype t j.val
    inferInstanceAs (Fintype (Unit ⊕ (Σ j : Next m, History t j.val)))

def historyVisits : (t m : ℕ) → History t m → List ℕ
  | 0, _, h => nomatch h
  | _ + 1, _, .inl _ => []
  | t + 1, _, .inr ⟨j, h⟩ => j.val :: historyVisits t j.val h

theorem history_valid (t m : ℕ) (h : History t m) : valid m (historyVisits t m h) := by
  induction t generalizing m with
  | zero => exact h.elim
  | succ t ih =>
    change Unit ⊕ (Σ j : Next m, History t j.val) at h
    rcases h with _ | ⟨j, h⟩
    · exact True.intro
    · exact ⟨mem_Icc.mp j.property, ih j.val h⟩

/-- Execute the capped product checks and build the returned prime list.
The initial call starts with product one. -/
def execute (M : ℕ) : (t a m : ℕ) → History t m → Option (List ℕ)
  | 0, _, _, h => nomatch h
  | _ + 1, a, _, .inl _ => if a ≤ M then some [] else none
  | t + 1, a, _, .inr ⟨j, h⟩ =>
    if a ≤ M then
      if j.val.Prime then
        if a * j.val ≤ M then (execute M t (a * j.val) j.val h).map (List.cons j.val) else none
      else execute M t a j.val h
    else none

theorem execute_contents (M t a m : ℕ) (h : History t m) {xs : List ℕ}
    (out : execute M t a m h = some xs) :
    xs = appendedPrimes (historyVisits t m h) := by
  induction t generalizing a m xs with
  | zero => exact h.elim
  | succ t ih =>
    change Unit ⊕ (Σ j : Next m, History t j.val) at h
    rcases h with h | ⟨j, h⟩
    · simp only [execute, historyVisits, appendedPrimes, List.filter_nil] at out ⊢
      split_ifs at out
      exact (Option.some.inj out).symm
    · simp only [execute, historyVisits, appendedPrimes, List.filter_cons]
      simp only [execute] at out
      split_ifs at out with ha hp hj
      · cases he : execute M t (a * j.val) j.val h with
        | none => simp [he] at out
        | some tail =>
          have hv : j.val :: tail = xs := Option.some.inj (by simpa only [he, Option.map_some] using out)
          rw [← hv, ih (a * j.val) j.val h he]
          simp [appendedPrimes, hp]
      · simpa [appendedPrimes, hp] using ih a j.val h out

theorem executed_factorization (M t a m : ℕ) (h : History t m) {xs : List ℕ}
    (out : execute M t a m h = some xs) : List.Perm xs xs.prod.primeFactorsList := by
  rw [execute_contents M t a m h out]
  exact appended_factorization _

def returnsProduct (b : ℕ) : Option (List ℕ) → Prop
  | none => False
  | some xs => xs.prod = b

instance returnsDecidable (b : ℕ) (x : Option (List ℕ)) : Decidable (returnsProduct b x) :=
  match x with
  | none => inferInstanceAs (Decidable False)
  | some xs => inferInstanceAs (Decidable (xs.prod = b))

theorem returns_mul (j b : ℕ) (hj : 0 < j) (x : Option (List ℕ)) :
    returnsProduct b (x.map (List.cons j)) ↔ j ∣ b ∧ returnsProduct (b / j) x := by
  cases x with
  | none => simp [returnsProduct]
  | some xs =>
    change (j :: xs).prod = b ↔ j ∣ b ∧ xs.prod = b / j
    rw [List.prod_cons]
    constructor
    · rintro rfl
      exact ⟨dvd_mul_right _ _, (Nat.mul_div_cancel_left _ hj).symm⟩
    · rintro ⟨h, hprod⟩
      rw [hprod, mul_comm, Nat.div_mul_cancel h]

noncomputable section
open scoped Classical

def historyWeight : (t m : ℕ) → History t m → ℝ
  | 0, _, h => nomatch h
  | _ + 1, m, .inl _ => (m : ℝ)⁻¹
  | t + 1, m, .inr ⟨j, h⟩ => (m : ℝ)⁻¹ * historyWeight t j.val h

theorem history_weight (t m : ℕ) (h : History t m) :
    historyWeight t m h = transcriptWeight m (historyVisits t m h) := by
  induction t generalizing m with
  | zero => exact h.elim
  | succ t ih =>
    change Unit ⊕ (Σ j : Next m, History t j.val) at h
    rcases h with h | ⟨j, h⟩
    · rfl
    · have hj := mem_Icc.mp j.property
      simp only [historyWeight, historyVisits, transcriptWeight, if_pos hj, ih j.val h]

/-- Exact finite mass of the prime-list execution, weighted by its
physical histories of successive uniform integer choices. -/
def physicalAttempt (t M a m b : ℕ) : ℝ :=
  ∑ h : History t m, if returnsProduct b (execute M t a m h) then historyWeight t m h else 0

private def nextMass (t M a b j : ℕ) : ℝ :=
  if j.Prime then
    if j ∣ b ∧ a * j ≤ M then physicalAttempt t M (a * j) j (b / j) else 0
  else physicalAttempt t M a j b

private theorem branch_mass {t M a m b : ℕ} (j : Next m) (ha : a ≤ M) :
    (∑ h : History t j.val,
      if returnsProduct b (execute M (t + 1) a m (.inr ⟨j, h⟩)) then
        historyWeight (t + 1) m (.inr ⟨j, h⟩) else 0) =
    (m : ℝ)⁻¹ * nextMass t M a b j.val := by
  have hj : 0 < j.val := (by decide : 0 < (2 : ℕ)).trans_le (mem_Icc.mp j.property).1
  by_cases hp : j.val.Prime
  · by_cases hb : j.val ∣ b
    · by_cases hc : a * j.val ≤ M
      · have hbc : j.val ∣ b ∧ a * j.val ≤ M := ⟨hb, hc⟩
        simp only [execute, if_pos ha, if_pos hp, if_pos hc, returns_mul _ _ hj,
          hb, true_and, if_pos hbc, historyWeight, nextMass, physicalAttempt]
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro h _
        split_ifs <;> simp
      · simp [execute, ha, hp, hc, returnsProduct, nextMass]
    · by_cases hc : a * j.val ≤ M
      · simp only [execute, if_pos ha, if_pos hp, if_pos hc, returns_mul _ _ hj,
          hb, false_and, if_false, sum_const_zero, nextMass, mul_zero]
      · simp [execute, ha, hp, hc, returnsProduct, nextMass]
  · simp only [execute, if_pos ha, if_neg hp, historyWeight, nextMass, physicalAttempt]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp

private theorem physical_attempt_step (t M a m b : ℕ) :
    physicalAttempt (t + 1) M a m b =
      (if a ≤ M then (if b = 1 then 1 else 0) + ∑ j ∈ Icc 2 m, nextMass t M a b j else 0) / m := by
  unfold physicalAttempt
  change (∑ h : Unit ⊕ (Σ j : Next m, History t j.val), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique, ← Finset.univ_sigma_univ,
    Finset.sum_sigma]
  by_cases ha : a ≤ M
  · simp_rw [branch_mass _ ha]
    rw [← Finset.mul_sum]
    have hsum : (∑ j : Next m, nextMass t M a b j.val) = ∑ j ∈ Icc 2 m, nextMass t M a b j := by
      rw [Finset.univ_eq_attach, Finset.sum_attach]
    rw [hsum, if_pos ha, div_eq_mul_inv, add_mul]
    simp only [execute, if_pos ha, returnsProduct, List.prod_nil, historyWeight]
    by_cases hb : b = 1
    · subst b
      simp [mul_comm]
    · have hb' : 1 ≠ b := fun h => hb h.symm
      simp [hb, hb', mul_comm]
  · simp [execute, historyWeight, ha, returnsProduct]

/-- The arithmetic recurrence used for the analytic uniformity proof is
exactly the mass of the concrete bounded prime-list execution. -/
theorem physical_attempt (t M a m b : ℕ) :
    physicalAttempt t M a m b = KalaiCappedDraw.attempt t M a m b := by
  induction t generalizing a m b with
  | zero =>
    unfold physicalAttempt
    change (∑ h : Empty, _) = 0
    exact Fintype.sum_empty _
  | succ t ih =>
    rw [physical_attempt_step, KalaiCappedDraw.attempt]
    simp only [nextMass, ih]


open Filter
open scoped Topology

/-- Apply the real terminal bit coin to the product of the appended
prime list of one capped history. A cap abort never reaches this coin. -/
def retain (M t m blocks : ℕ) (history : History t m) (bits : List Bool) : Option (List ℕ) :=
  match execute M t 1 m history with
  | none => none
  | some xs =>
    match (KalaiExactCoin.execute xs.prod M blocks bits).value with
    | some true => some xs
    | _ => none

theorem retain_history {M t m : ℕ} (history : History t m) {xs : List ℕ}
    (out : execute M t 1 m history = some xs)
    (rejected : List (KalaiExactCoin.Word (Nat.clog 2 M)))
    (h : ∀ w ∈ rejected, M ≤ KalaiExactCoin.value (Nat.clog 2 M) w)
    (w : KalaiExactCoin.Word (Nat.clog 2 M)) (hw : KalaiExactCoin.value (Nat.clog 2 M) w < M)
    (tail : List Bool) (fuel : ℕ) :
    retain M t m (rejected.length + 1 + fuel) history
      (KalaiExactCoin.encodeBlocks (Nat.clog 2 M) rejected ++
        KalaiExactCoin.encode (Nat.clog 2 M) w ++ tail) =
      if KalaiExactCoin.value (Nat.clog 2 M) w < xs.prod then some xs else none := by
  unfold retain
  rw [out]
  dsimp only
  rw [KalaiExactCoin.execute_history xs.prod M rejected h w hw tail fuel]
  by_cases hv : KalaiExactCoin.value (Nat.clog 2 M) w < xs.prod <;> simp [hv]

/-- The success mass after the real p=b/M retention coin. -/
def retainedMass (t M b : ℕ) : ℝ :=
  if b ∈ Icc 1 M then physicalAttempt t M 1 M b * ((b : ℝ) / M) else 0

theorem retained_mass (t M b : ℕ) :
    retainedMass t M b = KalaiCappedDraw.retained t M b := by
  simp only [retainedMass, KalaiCappedDraw.retained, physical_attempt]

def acceptanceMass (t M : ℕ) : ℝ := ∑ b ∈ Icc 1 M, retainedMass t M b

theorem acceptance_mass (t M : ℕ) :
    acceptanceMass t M = KalaiCappedDraw.acceptance t M := by
  simp only [acceptanceMass, KalaiCappedDraw.acceptance, retained_mass]

/-- The output probabilities of the actual capped, thinned factored-integer
execution, normalized on its accepted histories, converge to exact
uniform probability as the chain cap is lifted. -/
theorem physical_normalized_output (M b : ℕ) (hb : b ∈ Icc 1 M) :
    Tendsto (fun t => retainedMass t M b / acceptanceMass t M) atTop (𝓝 (1 / (M : ℝ))) := by
  simp only [retained_mass, acceptance_mass]
  exact KalaiCappedDraw.normalized_output_converges M b hb

/-- The terminal bit coin attached to a physical factored output has
the intended exact real retention probability. -/
theorem retained_coin (M b : ℕ) (hb : b ∈ Icc 1 M) :
    HasSum (fun n : ℕ => KalaiExactCoin.reject M ^ n * ((b : ℝ) / (KalaiExactCoin.block M : ℝ)))
      ((b : ℝ) / M) :=
  KalaiExactCoin.exact_coin b M ((mem_Icc.mp hb).1.trans (mem_Icc.mp hb).2) (mem_Icc.mp hb).2


/-- The limiting acceptance and point masses of the executed chain,
followed by a fresh attempt after every rejection, give the factored draw
used in an indexed rectangle. -/
theorem physical_completed_output (M b : ℕ) (hb : b ∈ Icc 1 M) :
    let p := KalaiProductLaw.constant M
    let q := p / (M : ℝ)
    Tendsto (fun t => acceptanceMass t M) atTop (𝓝 p) ∧
      Tendsto (fun t => retainedMass t M b) atTop (𝓝 q) ∧
      HasSum (fun k : ℕ => (1 - p) ^ k * q) (KalaiDyadicProposal.factoredMass M b) := by
  dsimp only
  have hM : 0 < M := (mem_Icc.mp hb).1.trans (mem_Icc.mp hb).2
  simp only [acceptance_mass, retained_mass, KalaiDyadicProposal.factored_mass hb]
  exact ⟨KalaiCappedDraw.acceptance_converges M hM, KalaiCappedDraw.retained_converges M b hb,
    KalaiCappedDraw.eventual_output M b hb⟩


end

private def repeatedExample : History 5 5 :=
  .inr ⟨⟨5, by decide⟩, .inr ⟨⟨5, by decide⟩, .inr ⟨⟨4, by decide⟩,
    .inr ⟨⟨2, by decide⟩, .inl ()⟩⟩⟩⟩

example : execute 50 5 1 5 repeatedExample = some [5, 5, 2] := by decide
example : execute 49 5 1 5 repeatedExample = none := by decide
example : retain 50 5 5 1 repeatedExample [false, false, false, false, false, false] =
    some [5, 5, 2] := by decide


end KalaiPhysicalFactored

#print axioms KalaiPhysicalFactored.executed_factorization
#print axioms KalaiPhysicalFactored.history_weight

#print axioms KalaiPhysicalFactored.physical_attempt
#print axioms KalaiPhysicalFactored.retain_history
#print axioms KalaiPhysicalFactored.physical_normalized_output
#print axioms KalaiPhysicalFactored.physical_completed_output
