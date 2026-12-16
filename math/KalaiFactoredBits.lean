module

public import KalaiPhysicalFactored

@[expose] public section

/-! Astra 6.2. Real fair-bit transition choices for the capped Kalai
chain, reusing the printed exact coin's block reader. -/

namespace KalaiFactoredBits
open KalaiExactCoin KalaiPhysicalFactored

structure IndexRead where
  value : Option ℕ
  remaining : List Bool
  charged : ℕ

/-- Read the actual zero-based index in a finite range. Blocks whose value
is at least the range size are read and rejected. -/
def readIndex (m : ℕ) : ℕ → List Bool → IndexRead
  | 0, bits => ⟨none, bits, 0⟩
  | fuel + 1, bits =>
    let k := Nat.clog 2 m
    match readWord k bits with
    | none => ⟨none, bits, 0⟩
    | some (w, tail) =>
      let n := KalaiExactCoin.value k w
      if n < m then ⟨some n, tail, k⟩
      else
        let next := readIndex m fuel tail
        ⟨next.value, next.remaining, next.charged + k⟩

def asCoin (s : ℕ) (r : IndexRead) : KalaiExactCoin.Execution :=
  ⟨r.value.map (fun v => decide (v < s)), r.remaining, r.charged⟩

/-- The earlier executable coin is the threshold of exactly this
integer reader, on every tape and with exactly the same charged blocks. -/
theorem readIndex_asCoin (s m fuel : ℕ) (bits : List Bool) :
    asCoin s (readIndex m fuel bits) = KalaiExactCoin.execute s m fuel bits := by
  induction fuel generalizing bits with
  | zero => rfl
  | succ fuel ih =>
    cases hread : readWord (Nat.clog 2 m) bits with
    | none => simp [readIndex, KalaiExactCoin.execute, asCoin, hread]
    | some result =>
      obtain ⟨w, tail⟩ := result
      by_cases hv : KalaiExactCoin.value (Nat.clog 2 m) w < m
      · simp [readIndex, KalaiExactCoin.execute, asCoin, hread, hv]
      · rw [readIndex, KalaiExactCoin.execute]
        simp only [hread, if_neg hv]
        rw [← ih tail]
        rfl

theorem readIndex_charge (m fuel : ℕ) (bits : List Bool) :
    let r := readIndex m fuel bits
    r.remaining.length + r.charged = bits.length ∧ r.charged ≤ fuel * Nat.clog 2 m := by
  have h := KalaiExactCoin.execute_charge 0 m fuel bits
  rw [← readIndex_asCoin] at h
  exact h

theorem readIndex_lt (m fuel : ℕ) (bits : List Bool) {j : ℕ}
    (h : (readIndex m fuel bits).value = some j) : j < m := by
  induction fuel generalizing bits with
  | zero => simp [readIndex] at h
  | succ fuel ih =>
    cases he : readWord (Nat.clog 2 m) bits with
    | none => simp [readIndex, he] at h
    | some answer =>
      obtain ⟨w, tail⟩ := answer
      by_cases hv : KalaiExactCoin.value (Nat.clog 2 m) w < m
      · simp only [readIndex, he, if_pos hv, Option.some.injEq] at h
        exact h ▸ hv
      · apply ih tail
        simpa only [readIndex, he, if_neg hv] using h

theorem readIndex_history (m : ℕ) (rejected : List (Word (Nat.clog 2 m)))
    (h : ∀ w ∈ rejected, m ≤ KalaiExactCoin.value (Nat.clog 2 m) w)
    (w : Word (Nat.clog 2 m)) (hw : KalaiExactCoin.value (Nat.clog 2 m) w < m)
    (tail : List Bool) (fuel : ℕ) :
    readIndex m (rejected.length + 1 + fuel)
      (encodeBlocks (Nat.clog 2 m) rejected ++ encode (Nat.clog 2 m) w ++ tail) =
      ⟨some (KalaiExactCoin.value (Nat.clog 2 m) w), tail,
        (rejected.length + 1) * Nat.clog 2 m⟩ := by
  let n := KalaiExactCoin.value (Nat.clog 2 m) w
  let bits := encodeBlocks (Nat.clog 2 m) rejected ++ encode (Nat.clog 2 m) w ++ tail
  let run := readIndex m (rejected.length + 1 + fuel) bits
  have ht : asCoin (n+1) run =
      ⟨some true, tail, (rejected.length + 1) * Nat.clog 2 m⟩ := by
    rw [readIndex_asCoin, KalaiExactCoin.execute_history (n+1) m rejected h w hw tail fuel]
    simp [n]
  have hf : asCoin n run =
      ⟨some false, tail, (rejected.length + 1) * Nat.clog 2 m⟩ := by
    rw [readIndex_asCoin, KalaiExactCoin.execute_history n m rejected h w hw tail fuel]
    simp [n]
  change run = _
  obtain ⟨o, t, c⟩ := run
  cases o with
  | none => simp [asCoin] at ht
  | some z =>
    simp [asCoin] at ht hf
    have hz : z = n := by omega
    subst z
    rw [ht.2.1, ht.2.2]

/-- For each in-range index there is exactly one valid terminal word,
and the number of preceding rejected blocks has the geometric series
of the exact coin. -/
theorem index_atom (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : n < m) :
    (∃! w : Word (Nat.clog 2 m), KalaiExactCoin.value (Nat.clog 2 m) w = n) ∧
    HasSum (fun j : ℕ => reject m ^ j * (1 / (block m : ℝ))) (1 / (m : ℝ)) := by
  refine ⟨?_, ?_⟩
  · let v : Fin (2 ^ Nat.clog 2 m) := ⟨n, hn.trans_le (block_bounds m hm).1⟩
    let w := (binaryDecode (Nat.clog 2 m)).symm v
    have he : KalaiExactCoin.value (Nat.clog 2 m) w = n :=
      congrArg Fin.val ((binaryDecode (Nat.clog 2 m)).apply_symm_apply v)
    exact ⟨w, he, fun z hz => value_injective _ (hz.trans he.symm)⟩
  · simpa only [Nat.cast_one] using exact_coin 1 m hm hm

/-- The capped factored-integer trial on actual binary blocks. Its
cursor stops at the first product-cap violation or terminal one. -/
def executeTape (M blocks : ℕ) : ℕ → ℕ → ℕ → List Bool → Option (List ℕ) × List Bool
  | 0, _, _, bits => (none, bits)
  | t + 1, a, m, bits =>
    if a ≤ M then
      let r := readIndex m blocks bits
      match r.value with
      | none => (none, r.remaining)
      | some k =>
        if k = 0 then (some [], r.remaining)
        else
          let j := k + 1
          if j.Prime then
            if a * j ≤ M then
              let next := executeTape M blocks t (a * j) j r.remaining
              (next.1.map (List.cons j), next.2)
            else (none, r.remaining)
          else executeTape M blocks t a j r.remaining
    else (none, bits)

/-- Each edge of a history is the actual result of reading the next
valid word, after any rejected blocks. -/
inductive Realizes (blocks : ℕ) :
    {t m : ℕ} → History t m → List Bool → List Bool → Prop
  | stop {t m charge : ℕ} {bits tail : List Bool} :
    readIndex m blocks bits = ⟨some 0, tail, charge⟩ →
    Realizes blocks (t := t + 1) (m := m) (.inl ()) bits tail
  | step {t m charge : ℕ} {j : Next m} {h : History t j.val} {bits cursor tail : List Bool} :
    readIndex m blocks bits = ⟨some (j.val - 1), cursor, charge⟩ →
    Realizes blocks h cursor tail →
    Realizes blocks (t := t + 1) (m := m) (.inr ⟨j, h⟩) bits tail

/-- On any realized history the literal capped bit program agrees with
the executed finite history. A successful program leaves exactly the
suffix after the terminal draw. A cap abort may stop earlier. -/
theorem executeTape_history {blocks t m : ℕ} {history : History t m} {bits tail : List Bool}
    (real : Realizes blocks history bits tail) (M a : ℕ) :
    (executeTape M blocks t a m bits).1 = KalaiPhysicalFactored.execute M t a m history ∧
    ((KalaiPhysicalFactored.execute M t a m history).isSome →
      (executeTape M blocks t a m bits).2 = tail) := by
  induction real generalizing a with
  | stop hr =>
    by_cases ha : a ≤ M <;> simp [executeTape, KalaiPhysicalFactored.execute, ha, hr]
  | @step t m charge j h bits cursor tail hr _ ih =>
    have hj : 2 ≤ j.val := (Finset.mem_Icc.mp j.property).1
    have hj0 : j.val - 1 ≠ 0 := by omega
    have hj1 : j.val - 1 + 1 = j.val := by omega
    by_cases ha : a ≤ M
    · simp only [executeTape, KalaiPhysicalFactored.execute, if_pos ha, hr, if_neg hj0, hj1]
      by_cases hp : j.val.Prime
      · simp only [if_pos hp]
        by_cases hc : a * j.val ≤ M
        · simp only [if_pos hc]
          obtain ⟨ho, ht⟩ := ih (a * j.val)
          rw [ho]
          cases he : KalaiPhysicalFactored.execute M t (a * j.val) j.val h with
          | none => simp
          | some factors => simp [ht (by simp [he])]
        · simp [hc]
      · simp only [if_neg hp]
        exact ih a
    · simp [executeTape, KalaiPhysicalFactored.execute, ha]


/-- An output on any bit tape comes from a legal bounded history,
with the very same prime list. Hence the finite history model neither
adds nor loses successfully completed tapes. -/
theorem executeTape_complete (M blocks t a m : ℕ) (bits : List Bool) {xs : List ℕ}
    (out : (executeTape M blocks t a m bits).1 = some xs) :
    ∃ h : History t m, Realizes blocks h bits (executeTape M blocks t a m bits).2 ∧
      KalaiPhysicalFactored.execute M t a m h = some xs := by
  induction t generalizing a m bits xs with
  | zero => simp [executeTape] at out
  | succ t ih =>
    by_cases ha : a ≤ M
    · cases hr : readIndex m blocks bits with
      | mk choice cursor charge =>
        cases choice with
        | none => simp [executeTape, ha, hr] at out
        | some k =>
          by_cases hk : k = 0
          · subst k
            have hx : xs = [] := by
              simpa [executeTape, ha, hr] using out.symm
            refine ⟨.inl (), ?_, ?_⟩
            · simpa [executeTape, ha, hr] using
                (Realizes.stop (t := t) (m := m) hr)
            · simp [KalaiPhysicalFactored.execute, ha, hx]
          · have hn : k < m := readIndex_lt m blocks bits (by rw [hr])
            let j : Next m := ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            have hrj : readIndex m blocks bits = ⟨some (j.val - 1), cursor, charge⟩ := by
              simpa [j] using hr
            by_cases hp : (k + 1).Prime
            · by_cases hc : a * (k + 1) ≤ M
              · cases ht : (executeTape M blocks t (a * (k + 1)) (k + 1) cursor).1 with
                | none => simp [executeTape, ha, hr, hk, hp, hc, ht] at out
                | some ys =>
                  have hx : (k + 1) :: ys = xs := by
                    simpa [executeTape, ha, hr, hk, hp, hc, ht] using out
                  obtain ⟨y, hy, hoy⟩ := ih _ _ cursor ht
                  refine ⟨.inr ⟨j, y⟩, ?_, ?_⟩
                  · simpa [executeTape, ha, hr, hk, hp, hc, j] using Realizes.step hrj hy
                  · simpa [KalaiPhysicalFactored.execute, ha, hp, hc, j, hoy] using
                      congrArg some hx
              · simp [executeTape, ha, hr, hk, hp, hc] at out
            · have hx : (executeTape M blocks t a (k + 1) cursor).1 = some xs := by
                simpa [executeTape, ha, hr, hk, hp] using out
              obtain ⟨y, hy, hoy⟩ := ih _ _ cursor hx
              refine ⟨.inr ⟨j, y⟩, ?_, ?_⟩
              · simpa [executeTape, ha, hr, hk, hp, j] using Realizes.step hrj hy
              · simpa [KalaiPhysicalFactored.execute, ha, hp, j] using hoy
    · simp [executeTape, ha] at out

theorem executeTape_factorization (M blocks t a m : ℕ) (bits : List Bool) {xs : List ℕ}
    (out : (executeTape M blocks t a m bits).1 = some xs) : List.Perm xs xs.prod.primeFactorsList := by
  obtain ⟨h, _, ho⟩ := executeTape_complete M blocks t a m bits out
  exact executed_factorization M t a m h ho


/-- The uncut mass of an individual index is the sum over all possible
numbers of rejected blocks before its unique terminal word. -/
noncomputable def indexMass (m : ℕ) : ℝ :=
  ∑' j : ℕ, reject m ^ j * (1 / (block m : ℝ))

theorem index_mass {m n : ℕ} (hn : n < m) : indexMass m = (m : ℝ)⁻¹ :=
  (index_atom m (Nat.zero_le n |>.trans_lt hn) n hn).2.tsum_eq.trans (one_div _)

noncomputable def bitHistoryMass : (t m : ℕ) → History t m → ℝ
  | 0, _, h => nomatch h
  | _ + 1, m, .inl _ => indexMass m
  | t + 1, m, .inr ⟨j, h⟩ => indexMass m * bitHistoryMass t j.val h

/-- The product of the exact fair-bit cylinder masses is the existing
weight of the finite history. Independence uses fresh continuation bits,
which the executable block reader leaves intact. -/
theorem bit_history_mass (t m : ℕ) (hm : 0 < m) (h : History t m) :
    bitHistoryMass t m h = historyWeight t m h := by
  induction t generalizing m with
  | zero => exact h.elim
  | succ t ih =>
    change Unit ⊕ (Σ j : Next m, History t j.val) at h
    rcases h with _ | ⟨j, h⟩
    · exact index_mass hm
    · have hj := Finset.mem_Icc.mp j.property
      have hp : 0 < j.val := by omega
      simp only [bitHistoryMass, index_mass hm, historyWeight, ih j.val hp h]

open Finset Filter
open scoped BigOperators Topology Classical

/-- Mass of one given in-range index using at most the indicated number
of blocks, including its terminal word. -/
noncomputable def cappedIndexMass (m blocks : ℕ) : ℝ :=
  ∑ i ∈ range blocks, reject m ^ i * (1 / (block m : ℝ))

theorem capped_index_converges (m : ℕ) (hm : 0 < m) :
    Tendsto (cappedIndexMass m) atTop (𝓝 (m : ℝ)⁻¹) := by
  unfold cappedIndexMass
  simpa only [one_div] using (index_atom m hm 0 hm).2.tendsto_sum_nat

noncomputable def cappedBitHistoryMass (blocks : ℕ) : (t m : ℕ) → History t m → ℝ
  | 0, _, h => nomatch h
  | _ + 1, m, .inl _ => cappedIndexMass m blocks
  | t + 1, m, .inr ⟨j, h⟩ => cappedIndexMass m blocks * cappedBitHistoryMass blocks t j.val h

theorem capped_history_converges (t m : ℕ) (hm : 0 < m) (h : History t m) :
    Tendsto (fun blocks => cappedBitHistoryMass blocks t m h) atTop (𝓝 (historyWeight t m h)) := by
  induction t generalizing m with
  | zero => exact h.elim
  | succ t ih =>
    change Unit ⊕ (Σ j : Next m, History t j.val) at h
    rcases h with _ | ⟨j, h⟩
    · exact capped_index_converges m hm
    · have hj : 2 ≤ j.val := (mem_Icc.mp j.property).1
      exact (capped_index_converges m hm).mul (ih j.val (by omega) h)

noncomputable def cappedBitAttemptMass (blocks t M a m b : ℕ) : ℝ :=
  ∑ h : History t m, if returnsProduct b (KalaiPhysicalFactored.execute M t a m h) then
    cappedBitHistoryMass blocks t m h else 0

/-- At each fixed visit cap, lifting the binary block cap gives the
arithmetic recurrence for the executed tape's prime product. -/
theorem capped_attempt_converges (t M a m b : ℕ) (hm : 0 < m) :
    Tendsto (fun blocks => cappedBitAttemptMass blocks t M a m b) atTop
      (𝓝 (KalaiCappedDraw.attempt t M a m b)) := by
  rw [← physical_attempt]
  exact tendsto_finsetSum _ (fun h _ => by
    by_cases hp : returnsProduct b (KalaiPhysicalFactored.execute M t a m h)
    · simpa only [if_pos hp] using capped_history_converges t m hm h
    · simp only [if_neg hp]
      exact tendsto_const_nhds)


/-- One real factor-and-retain attempt from a single cursor. The
retention coin consumes only the tail after the terminal integer. -/
def retainTape (M blocks t : ℕ) (bits : List Bool) : Option (List ℕ) × List Bool :=
  let r := executeTape M blocks t 1 M bits
  match r.1 with
  | none => r
  | some xs =>
    let e := KalaiExactCoin.execute xs.prod M blocks r.2
    (if e.value = some true then some xs else none, e.remaining)

theorem retainTape_history {M blocks t : ℕ} {history : History t M} {bits tail : List Bool}
    (real : Realizes blocks history bits tail) {xs : List ℕ}
    (out : KalaiPhysicalFactored.execute M t 1 M history = some xs) :
    (retainTape M blocks t bits).1 = retain M t M blocks history tail := by
  obtain ⟨ho, ht⟩ := executeTape_history real M 1
  have hs := ht (by simp [out])
  rw [out] at ho
  unfold retainTape retain
  dsimp only
  rw [ho, hs, out]
  cases hv : (KalaiExactCoin.execute xs.prod M blocks tail).value with
  | none => simp [hv]
  | some b => cases b <;> simp [hv]

private def repeatedTape : List Bool :=
  [true,true,true, true,false,false, true,false,false, false,true,true, false,true, false, true,true]

-- Initial forbidden word 7 in range size 5, then indices for visits
-- 5, 5, 4, 2, 1. The terminal suffix is preserved on acceptance.
example : executeTape 50 2 5 1 5 repeatedTape = (some [5, 5, 2], [true,true]) := by decide
example : executeTape 49 2 5 1 5 repeatedTape = (none, [false,true,true]) := by decide


end KalaiFactoredBits

#print axioms KalaiFactoredBits.readIndex_asCoin
#print axioms KalaiFactoredBits.readIndex_history
#print axioms KalaiFactoredBits.index_atom

#print axioms KalaiFactoredBits.executeTape_history

#print axioms KalaiFactoredBits.executeTape_complete
#print axioms KalaiFactoredBits.executeTape_factorization

#print axioms KalaiFactoredBits.bit_history_mass
#print axioms KalaiFactoredBits.retainTape_history

#print axioms KalaiFactoredBits.capped_attempt_converges
