module

public import BitSparsePaidEnvelope

@[expose] public section

/-! Address widths in the actual tagged layout. Even the explicit array
of binary-field seed candidates needs only linearly many address bits
in the lengths of the reached dimensions and the mark width. -/
namespace BitYSparse
open BitSparseResidentLayout
open BitSparseLiveReserve (Mounted ceiling)
open BitSparseCoreMounted (area)
open SparseSolverField (width)
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem add_size (x y : ℕ) : (x+y).size ≤ x.size+y.size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have hx := (Nat.lt_size_self x).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right x.size y.size))
  have hy := (Nat.lt_size_self y).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left y.size x.size))
  omega

theorem mul_size (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right y (Nat.lt_size_self x).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self y) (by positivity))

theorem cube_size (x : ℕ) : (x^3).size ≤ 3*x.size := by
  rw [pow_succ,sq]
  have a := mul_size x x
  have b := mul_size (x*x) x
  omega

theorem self_size (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

theorem word_width (m : ℕ) : width m ≤ 7+2*m.size := by
  apply Nat.clog_le_of_le_pow
  apply (Nat.lt_size_self _).le.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [sq]
  have h := mul_size 64 (m*m)
  have h' := mul_size m m
  have : Nat.size 64 = 7 := by decide
  omega

theorem stride_width {m c : ℕ} (L : Frame m c) :
    (stride L).size ≤ 200*(m.size+c.size+L.visits.size+L.markWidth+1) := by
  have w : L.w ≤ 7+2*m.size := word_width m
  have v : (vectorCells m c).size ≤ 28 + 2*m.size+c.size := by
    unfold vectorCells
    have a := mul_size (16*(3*m+4)) (m+c+1)
    have b := mul_size 16 (3*m+4)
    have d := add_size (3*m) 4
    have e := mul_size 3 m
    have f := add_size (m+c) 1
    have g := add_size m c
    have := self_size 16
    have := self_size 3
    have := self_size 4
    have := self_size 1
    omega
  have p : (packetCells L).size ≤ L.markWidth + 3*m.size + c.size + 15 := by
    unfold packetCells
    have := add_size (L.markWidth+(3*m+c)*L.w) 1
    have := add_size L.markWidth ((3*m+c)*L.w)
    have := mul_size (3*m+c) L.w
    have := add_size (3*m) c
    have := mul_size 3 m
    have := self_size L.markWidth
    have := self_size L.w
    have := self_size 3
    have := self_size 1
    omega
  have s : (seedCells L).size ≤ 4*m.size+18 := by
    unfold seedCells
    have h := mul_size (2^(L.w+1)) (L.w+2)
    rw [Nat.size_pow] at h
    have := self_size (L.w+2)
    omega
  have r : (recoveryCells L).size ≤ 3*m.size+35 := by
    unfold recoveryCells Frame.W
    have := mul_size 16 ((2*m+1+1)^3)
    have := cube_size (2*m+1+1)
    have := add_size (2*m+1) 1
    have := add_size (2*m) 1
    have := mul_size 2 m
    have := self_size 16
    have := self_size 2
    have := self_size 1
    omega
  have t : (scalarCells L).size ≤ 6*m.size+43 := by
    unfold scalarCells
    have := mul_size 16 ((L.w+2)^3)
    have := cube_size (L.w+2)
    have := self_size (L.w+2)
    have := self_size 16
    omega
  let x := m+c+L.visits
  have xh : x.size ≤ m.size+c.size+L.visits.size+2 := by
    unfold x
    have := add_size m c
    have := add_size (m+c) L.visits
    omega
  change (x+vectorCells m c+packetCells L+seedCells L+recoveryCells L+scalarCells L).size ≤ _
  have := add_size x (vectorCells m c)
  have := add_size (x+vectorCells m c) (packetCells L)
  have := add_size (x+vectorCells m c+packetCells L) (seedCells L)
  have := add_size (x+vectorCells m c+packetCells L+seedCells L) (recoveryCells L)
  have := add_size (x+vectorCells m c+packetCells L+seedCells L+recoveryCells L) (scalarCells L)
  omega

theorem address_width {m c : ℕ} (L : Frame m c) :
    addressWidth L+1 ≤ 512*(m.size+c.size+L.visits.size+L.markWidth+1) := by
  unfold addressWidth BitSparseResidentAddress.width slots
  have := mul_size 8 (stride L)
  have := self_size 8
  have := stride_width L
  have : L.w ≤ 7+2*m.size := word_width m
  omega

theorem mounted_bound {m c : ℕ} (M : Mounted m c) (j : ℕ) :
    ceiling M j (addressWidth (reachedFrame M j)) ≤
      409654*(512*(m.size+c.size+M.visits.size+j+1))^5*area m c M.visits j :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (address_width (reachedFrame M j)) 5))

theorem solve_bound {m c : ℕ} (M : Mounted m c) (j : ℕ) (bits : List Bool) :
    (addressWidth (reachedFrame M j)+1)*(BitSparsePaidMounted.solve M j bits).work ≤
      409654*(512*(m.size+c.size+M.visits.size+j+1))^5*area m c M.visits j :=
  (BitSparsePaidEnvelope.reached M j 0 bits).2.trans (mounted_bound M j)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.solve_bound
