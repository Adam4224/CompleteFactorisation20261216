module

public import KalaiRootBound

@[expose] public section

/-! Astra 6.2. The printed binary block rejection coin, including the
zero-bit case and the exact root-count thinning ratio. -/

noncomputable section
namespace KalaiExactCoin
open scoped Classical

def Word : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × Word k

instance (k : ℕ) : Fintype (Word k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Bool × Word k))

def value : (k : ℕ) → Word k → ℕ
  | 0, _ => 0
  | k + 1, (true, low) => 2 ^ k + value k low
  | k + 1, (false, low) => value k low

theorem value_lt (k : ℕ) (w : Word k) : value k w < 2 ^ k := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    obtain ⟨b, w⟩ := w
    have h := ih w
    cases b <;> simp only [value, pow_succ] <;> omega

theorem value_injective (k : ℕ) : Function.Injective (value k) := by
  induction k with
  | zero =>
    intro v w _
    exact Subsingleton.elim (α := Unit) v w
  | succ k ih =>
    intro v w e
    obtain ⟨b, v⟩ := v
    obtain ⟨c, w⟩ := w
    have hv := value_lt k v
    have hw := value_lt k w
    cases b <;> cases c <;> simp only [value] at e
    · exact congrArg (Prod.mk false) (ih e)
    · omega
    · omega
    · exact congrArg (Prod.mk true) (ih (Nat.add_left_cancel e))

theorem word_card (k : ℕ) : Fintype.card (Word k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Bool × Word k) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

def binaryDecode (k : ℕ) : Word k ≃ Fin (2 ^ k) :=
  Equiv.ofBijective (fun w => ⟨value k w, value_lt k w⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => value_injective k (congrArg Fin.val h),
        (word_card k).trans (Fintype.card_fin _).symm⟩)

def prefixEquiv (k s : ℕ) (hs : s ≤ 2 ^ k) :
    {w : Word k // value k w < s} ≃ Fin s where
  toFun w := ⟨value k w.val, w.property⟩
  invFun i := by
    let v : Fin (2 ^ k) := ⟨i.val, i.isLt.trans_le hs⟩
    refine ⟨(binaryDecode k).symm v, ?_⟩
    have h := congrArg Fin.val ((binaryDecode k).apply_symm_apply v)
    change value k ((binaryDecode k).symm v) = i.val at h
    exact h.trans_lt i.isLt
  left_inv w := by
    apply Subtype.ext
    apply (binaryDecode k).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext rfl
  right_inv i := by
    apply Fin.ext
    change value k ((binaryDecode k).symm ⟨i.val, i.isLt.trans_le hs⟩) = i.val
    exact congrArg (fun z : Fin (2 ^ k) => z.val)
      ((binaryDecode k).apply_symm_apply ⟨i.val, i.isLt.trans_le hs⟩)

theorem prefix_count (k s : ℕ) (hs : s ≤ 2 ^ k) :
    Nat.card {w : Word k // value k w < s} = s := by
  rw [Nat.card_congr (prefixEquiv k s hs), Nat.card_eq_fintype_card, Fintype.card_fin]

def block (t : ℕ) : ℕ := 2 ^ Nat.clog 2 t

theorem block_bounds (t : ℕ) (ht : 0 < t) : t ≤ block t ∧ block t < 2 * t := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  by_cases h : t = 1
  · simp [h, block]
  · have ht1 : 1 < t := by omega
    have hlt := Nat.pow_pred_clog_lt_self 2 ht1
    have hp : 0 < Nat.clog 2 t := (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2 : ℕ))).mpr ht1
    have he : Nat.clog 2 t - 1 + 1 = Nat.clog 2 t := Nat.sub_add_cancel hp
    unfold block
    rw [← he, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hlt (by decide)

def reject (t : ℕ) : ℝ := 1 - (t : ℝ) / (block t : ℝ)

private theorem reject_bounds (t : ℕ) (ht : 0 < t) : 0 ≤ reject t ∧ reject t < 1 := by
  have hb : 0 < (block t : ℝ) := Nat.cast_pos.mpr (ht.trans_le (block_bounds t ht).1)
  exact ⟨sub_nonneg.mpr ((div_le_one hb).mpr (Nat.cast_le.mpr (block_bounds t ht).1)),
    sub_lt_self _ (div_pos (Nat.cast_pos.mpr ht) hb)⟩

/-- Of the equally weighted decoded words, exactly the initial segment
of size s represents a keep result. The geometric series accounts for
the binary draws outside the initial segment of size t. -/
theorem exact_coin (s t : ℕ) (ht : 0 < t) (_hs : s ≤ t) :
    HasSum (fun n : ℕ => reject t ^ n * ((s : ℝ) / (block t : ℝ)))
      ((s : ℝ) / (t : ℝ)) := by
  obtain ⟨hl, hu⟩ := reject_bounds t ht
  have hb : (block t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (ht.trans_le (block_bounds t ht).1).ne'
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have h := (hasSum_geometric_of_lt_one hl hu).mul_right ((s : ℝ) / (block t : ℝ))
  have he : (1 - reject t)⁻¹ * ((s : ℝ) / (block t : ℝ)) = (s : ℝ) / (t : ℝ) := by
    rw [reject, sub_sub_cancel, inv_div]
    field_simp [hb, htR] <;> ring
  rwa [he] at h

theorem mean_blocks (t : ℕ) (ht : 0 < t) :
    HasSum (fun n : ℕ => reject t ^ n) ((block t : ℝ) / (t : ℝ)) ∧
      (block t : ℝ) / (t : ℝ) < 2 := by
  have h := hasSum_geometric_of_lt_one (reject_bounds t ht).1 (reject_bounds t ht).2
  rw [show 1 - reject t = (t : ℝ) / (block t : ℝ) by rw [reject, sub_sub_cancel],
    inv_div] at h
  refine ⟨h, (div_lt_iff₀ (Nat.cast_pos.mpr ht)).mpr ?_⟩
  exact_mod_cast (block_bounds t ht).2

theorem exact_thinning (D : ℤ) (a : ℕ) (ha : 0 < a) :
    let s := KalaiRootCRT.count D a
    let t := 4 * KalaiDyadicProposal.multiplicity a
    HasSum (fun n : ℕ => reject t ^ n * ((s : ℝ) / (block t : ℝ)))
      ((s : ℝ) / (t : ℝ)) :=
  exact_coin _ _ (Nat.mul_pos (by decide) (KalaiRootBound.weight_pos ha))
    (KalaiRootBound.all_coefficient_root_count D a ha)

/-- Read one fixed-length block from an ordinary left-to-right bit tape.
A failed read leaves the incomplete block available to its caller. -/
def readWord : (k : ℕ) → List Bool → Option (Word k × List Bool)
  | 0, bits => some ((), bits)
  | _ + 1, [] => none
  | k + 1, b :: bits => (readWord k bits).map fun (w, tail) => ((b, w), tail)

theorem read_word_length {k : ℕ} {bits tail : List Bool} {w : Word k}
    (h : readWord k bits = some (w, tail)) : tail.length + k = bits.length := by
  induction k generalizing bits tail with
  | zero =>
    simp only [readWord, Option.some.injEq] at h
    rw [Nat.add_zero]
    exact congrArg (fun pair : Word 0 × List Bool => pair.2.length) h.symm
  | succ k ih =>
    cases bits with
    | nil => simp [readWord] at h
    | cons b bits =>
      cases hread : readWord k bits with
      | none => simp [readWord, hread] at h
      | some pair =>
        obtain ⟨z, tail'⟩ := pair
        have he := ih hread
        have ht : tail' = tail := by
          simp only [readWord, hread, Option.map_some, Option.some.injEq] at h
          exact congrArg (fun pair : Word (k + 1) × List Bool => pair.2) h
        rw [ht] at he
        simp only [List.length_cons]
        omega

structure Execution where
  value : Option Bool
  remaining : List Bool
  charged : ℕ

/-- Executable fixed-block rejection with a block cap. Outcomes above the
denominator are retried; a smaller word is compared with the numerator. -/
def execute (s t : ℕ) : ℕ → List Bool → Execution
  | 0, bits => ⟨none, bits, 0⟩
  | fuel + 1, bits =>
    let k := Nat.clog 2 t
    match readWord k bits with
    | none => ⟨none, bits, 0⟩
    | some (w, tail) =>
      let n := value k w
      if n < t then ⟨some (decide (n < s)), tail, k⟩
      else
        let next := execute s t fuel tail
        ⟨next.value, next.remaining, next.charged + k⟩

theorem execute_charge (s t fuel : ℕ) (bits : List Bool) :
    let e := execute s t fuel bits
    e.remaining.length + e.charged = bits.length ∧ e.charged ≤ fuel * Nat.clog 2 t := by
  induction fuel generalizing bits with
  | zero => simp [execute]
  | succ fuel ih =>
    cases hread : readWord (Nat.clog 2 t) bits with
    | none => simp [execute, hread]
    | some result =>
      obtain ⟨w, tail⟩ := result
      have hlen := read_word_length hread
      by_cases h : value (Nat.clog 2 t) w < t
      · simp only [execute, hread, if_pos h]
        refine ⟨hlen, ?_⟩
        rw [Nat.succ_mul]
        exact Nat.le_add_left _ _
      · obtain ⟨hs, hb⟩ := ih tail
        simp only [execute, hread, if_neg h]
        rw [Nat.succ_mul]
        exact ⟨by omega, Nat.add_le_add_right hb _⟩

def encode : (k : ℕ) → Word k → List Bool
  | 0, _ => []
  | k + 1, (b, w) => b :: encode k w

theorem read_word_encode (k : ℕ) (w : Word k) (tail : List Bool) :
    readWord k (encode k w ++ tail) = some (w, tail) := by
  induction k with
  | zero => cases w; rfl
  | succ k ih =>
    obtain ⟨b, w⟩ := w
    simp only [encode, List.cons_append, readWord]
    change (readWord k (encode k w ++ tail)).map (fun x => ((b, x.1), x.2)) = _
    rw [ih]
    rfl

def encodeBlocks (k : ℕ) : List (Word k) → List Bool
  | [] => []
  | w :: ws => encode k w ++ encodeBlocks k ws

/-- The executable coin consumes exactly the rejected blocks followed by
the first in-range word. In particular the geometric-series event is
the event computed by the bit reader on this prefix. -/
theorem execute_history (s t : ℕ) (rejected : List (Word (Nat.clog 2 t)))
    (h : ∀ w ∈ rejected, t ≤ value (Nat.clog 2 t) w)
    (w : Word (Nat.clog 2 t)) (hw : value (Nat.clog 2 t) w < t)
    (tail : List Bool) (fuel : ℕ) :
    execute s t (rejected.length + 1 + fuel)
      (encodeBlocks (Nat.clog 2 t) rejected ++ encode (Nat.clog 2 t) w ++ tail) =
      ⟨some (decide (value (Nat.clog 2 t) w < s)), tail,
        (rejected.length + 1) * Nat.clog 2 t⟩ := by
  induction rejected with
  | nil =>
    rw [show ([] : List (Word (Nat.clog 2 t))).length + 1 + fuel = fuel + 1 by simp [add_comm]]
    simp [encodeBlocks, execute, read_word_encode, hw]
  | cons v vs ih =>
    have hv : ¬value (Nat.clog 2 t) v < t := not_lt.mpr (h v (by simp))
    have hvs : ∀ z ∈ vs, t ≤ value (Nat.clog 2 t) z :=
      fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [show (v :: vs).length + 1 + fuel = (vs.length + 1 + fuel) + 1 by simp; omega]
    rw [encodeBlocks, List.append_assoc, List.append_assoc, execute]
    dsimp only
    rw [read_word_encode]
    dsimp only
    rw [if_neg hv, ← List.append_assoc, ih hvs]
    simp only [List.length_cons, Nat.succ_mul]

end KalaiExactCoin

#print axioms KalaiExactCoin.binaryDecode
#print axioms KalaiExactCoin.prefix_count
#print axioms KalaiExactCoin.exact_coin
#print axioms KalaiExactCoin.mean_blocks
#print axioms KalaiExactCoin.exact_thinning
#print axioms KalaiExactCoin.execute_charge
#print axioms KalaiExactCoin.execute_history
