module

public import BitYSparseAuxFrame
public import BitYSparseMain

@[expose] public section

/-! The auxiliary itinerary is fixed at a given precision. We bound
every mounted exponent using its actual rational entry. -/
namespace BitYSparse
open Filter BitAuxiliaryNumberSchedule
open BitSeedSelection.IntegerSchedule (auxiliaryDegree mainDegree auxiliaryHeight_eq
  auxiliaryDegree_eq mainDegree_eq)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def entry (k : ℕ) (r : Row) : ℕ :=
  ⌈r.width / du k⌉₊+⌈r.parent / du k⌉₊+⌈r.parent / (83/100)⌉₊

def auxScale (k : ℕ) := ((table k).map (entry k)).sum

def auxBits (k N : ℕ) := auxScale k * (N.size * N.size) + 1 + 3*N.size

def auxWord (k N : ℕ) := budget N (auxBits k N) (table k).length

theorem entry_le (k : ℕ) (r : Row) (hr : r∈table k) : entry k r≤auxScale k := by
  have aux (xs : List ℕ) (h : entry k r ∈ xs) : entry k r ≤ xs.sum := by
    induction xs with
    | nil => simp at h
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with eq|mem
      · exact eq.le.trans (Nat.le_add_right _ _)
      · exact (ih mem).trans (Nat.le_add_left _ _)
  exact aux _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem alpha_bits {k N d : ℕ} {δ E : ℚ} (hd : d≤N.size) (he : ⌈E/δ⌉₊≤auxScale k) :
    (alphabet N d δ E).size ≤ auxBits k N := by
  have c : ⌈E * ((d*N.size.size:ℕ):ℚ)/δ⌉₊ ≤ ⌈E/δ⌉₊*(d*N.size.size) := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul ⌈E/δ⌉₊ (d*N.size.size),mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil (E/δ)) (Nat.cast_nonneg _)
  rw [alphabet,Nat.size_pow]
  exact (Nat.add_le_add_right (c.trans (Nat.mul_le_mul he (Nat.mul_le_mul hd (self_size _)))) 1).trans
    (Nat.le_add_right _ _)

theorem mount_fits {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ Q r : ℕ, Q∈FifthIncoming.fieldPrimes (LateAuxiliarySchedule.fieldHeight k N) →
      r∈FifthIncoming.offsets (LateAuxiliarySchedule.fieldHeight k N) →
      AuxFits (mount k N) Q r (auxBits k N) ((mount k N).first::(mount k N).tail) := by
  have dk := (LateAuxiliaryExecutionArithmetic.auxDegree (by omega : 12≤k)).1
  filter_upwards [(AuxiliaryFieldGeometry.heightTop _ dk).eventually_ge_atTop 16,
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually dk.le,eventually_gt_atTop 0] with N tall dm da pos
  have main : mainDegree N ≤ N.size := by
    rw [mainDegree_eq pos]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans dm
  have aux : auxiliaryDegree k N ≤ N.size := by
    rw [auxiliaryDegree_eq pos]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans da
  have h : (mount k N).height=LateAuxiliarySchedule.fieldHeight k N := auxiliaryHeight_eq pos
  intro Q r q o R hit
  change R∈(table k).map (frame k N) at hit
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
  have room := entry_le k e he
  unfold entry at room
  constructor
  · rw [h]
    exact ⟨q,o,le_trans tall (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))),
      alpha_bits (δ:=du k) (E:=e.width) aux (by omega)⟩
  · simp only [frame]
    split
    · exact alpha_bits main (by omega)
    · exact alpha_bits aux (by omega)

theorem aux_length (k N : ℕ) : (mount k N).tail.length+1=(table k).length := by
  simp only [mount,table,List.length_map,List.length_cons]

theorem Small.aux (k : ℕ) : Small (auxWord k) := by
  have bits : Small (auxBits k) :=
    (((Small.const (auxScale k)).mul (Small.size.mul Small.size)).add (Small.const 1)).add
      ((Small.const 3).mul Small.size)
  exact ((Small.size.add (Small.const 2)).pow (table k).length).mul bits.localFee

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.mount_fits
set_option linter.hashCommand false in
#print axioms BitYSparse.Small.aux
