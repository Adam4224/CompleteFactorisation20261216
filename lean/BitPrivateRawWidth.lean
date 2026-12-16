module

public import BitPrivateInternalInput
public import BitPrivateRawPrice
public import NativeProbeDeterminantHeight

@[expose] public section

/-! Operand sizes on the actual stripped point, before either cofactor
range guard. In particular rejected large norms still have bounded width. -/
namespace BitPrivateRawWidth

open FifthIncoming (fieldPrimes offsets)
open scoped BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

theorem coordinates {q M V Q r rank : ℕ} (s : ZMod q)
    (qp : 0 < q) (hq : Q ∈ fieldPrimes M) (hr : r ∈ offsets M)
    (fit : PhysicalStripFibres.low M V ≤ PhysicalStripFibres.high M V) (v : ℕ × ℕ)
    (hit : PhysicalStripRank.decode q M V Q r s.val rank = some v) : v.1 < V ∧ v.2 ≤ V := by
  unfold PhysicalStripRank.decode at hit
  by_cases here : rank < PhysicalStripPrefix.count q M V Q r s.val (PhysicalStripPrefix.length V)
  · rw [if_pos here,Option.some.injEq] at hit
    have counted := PhysicalStripRank.fullCount s qp hq hr fit
    rw [counted] at here
    have inside := hit ▸ PhysicalStripRank.pointMem s qp hq hr fit here
    obtain ⟨lf,rt⟩ := Finset.mem_product.mp (Finset.mem_filter.mp inside).1
    exact ⟨Finset.mem_range.mp lf,(Finset.mem_Ioc.mp rt).2.trans (by omega)⟩
  · rw [if_neg here] at hit
    cases hit

theorem term_bound {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ × ℕ) (C A : ℕ)
    (co : ∀ i, (F i).natAbs ≤ C) (v1 : v.1 ≤ A) (v2 : v.2 ≤ A) (i : Fin (d+1)) :
    (F i * (v.1:ℤ)^i.val * (v.2:ℤ)^(d-i.val)).natAbs ≤ C*A^d := by
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  calc
    _ ≤ C*A^i.val*A^(d-i.val) := Nat.mul_le_mul (Nat.mul_le_mul (co i) (Nat.pow_le_pow_left v1 _))
      (Nat.pow_le_pow_left v2 _)
    _ = _ := by
      rw [Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le (show i.val≤d by omega)]

theorem norm_bound {d : ℕ} (F : FieldIncidences.Form d) (v : ℕ × ℕ) (C A : ℕ)
    (co : ∀ i, (F i).natAbs ≤ C) (v1 : v.1 ≤ A) (v2 : v.2 ≤ A) :
    BitPrivateInternalInput.norm F v ≤ (d+1)*C*A^d := by
  rw [BitPrivateInternalInput.norm_eq, FieldIncidences.norm, FieldIncidences.evaluation,
    ProjectiveRoots.homogeneous]
  refine (Int.natAbs_sum_le Finset.univ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (d+1), C*A^d := Finset.sum_le_sum fun i _ => term_bound F v C A co v1 v2 i
    _ = _ := by simp [Nat.mul_assoc]

theorem norm_input_width {N d : ℕ} (pos : 0 < N) (F : FieldIncidences.Form d) (v : ℕ × ℕ)
    (degree : d ≤ N.size) (co : ∀ i, (F i).natAbs ≤ N) (v1 : v.1 ≤ N) (v2 : v.2 ≤ N) :
    (BitPrivateInternalInput.norm F v).size ≤ (N.size+1)*(N.size+2) := by
  let w := N.size
  have linear : w+1 ≤ 2^(w+1) := by
    induction w with
    | zero => decide
    | succ w ih =>
      rw [pow_succ]
      omega
  have bytes := Nat.lt_size_self N
  have eq : (w+1)*N*N^d = (w+1)*N^(d+1) := by rw [pow_succ]; ac_rfl
  have cap := norm_bound F v N N co v1 v2
  apply Nat.size_le.mpr
  calc
    _ ≤ (w+1)*N*N^d := cap.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ degree)))
    _ = (w+1)*N^(d+1) := eq
    _ ≤ (w+1)*N^(w+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))
    _ < (2^(w+1))*((2^w)^(w+1)) := by
      exact Nat.mul_lt_mul_of_le_of_lt linear (Nat.pow_lt_pow_left bytes (by omega))
        (Nat.pow_pos (by decide))
    _ = 2^((w+1)^2) := by rw [←pow_mul, ←pow_add]; congr 1; ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      simpa only [pow_two,w] using Nat.mul_le_mul_left (w+1) (Nat.le_succ (w+1))

theorem raw_clock {N : ℕ} (v : ℕ × ℕ) (v1 : v.1 ≤ N) (v2 : v.2 ≤ N) :
    (BitPrivateRawPrice.decideRaw v).2 ≤
      128*(NativeLiteralPrimeTest.constant+1)*(8+NativeLiteralPrimeTest.constant.size)^2*(N.size+1)^8+
      64*(N.size+1)^3 := by
  have b1 := Nat.size_le_size v1
  have b2 := Nat.size_le_size v2
  have prime := (NativePrimeInstructionClock.bitClock_bound NativeLiteralPrimeTest.constant v.2).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ b2) 8))
  have gcd := NativePrimeInstructionClock.gcd_count v.1 v.2
  have g : (NativePrimeInstructionClock.gcdMeter v.1 v.2).2 ≤ 2*(N.size+1) := by omega
  have w : v.1.size+v.2.size+2 ≤ 2*(N.size+1) := by omega
  refine (BitPrivateRawPrice.raw_within v).trans (Nat.add_le_add prime ?_)
  unfold BitPrivateRawPrice.gcdClock
  calc
    _ ≤ 8*(2*(N.size+1))*(2*(N.size+1))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ g) (Nat.pow_le_pow_left w 2)
    _ = _ := by ring

end BitPrivateRawWidth

set_option linter.hashCommand false in
#print axioms BitPrivateRawWidth.norm_input_width
set_option linter.hashCommand false in
#print axioms BitPrivateRawWidth.raw_clock
