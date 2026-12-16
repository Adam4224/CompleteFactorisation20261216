module

public import BitSparsePaidMounted
public import BitSparseResidentLayout

@[expose] public section

/-! Astra 6.2. The actual paid solve fits the existing pre-execution
reservation, with its original constant and logarithmic power. -/
namespace BitSparsePaidEnvelope
open BitSparseLiveReserve (Mounted ceiling)
open BitSparseCoreMounted (area)
open SparseSolverField (width)
set_option autoImplicit false
set_option maxHeartbeats 6500000

private theorem widen (m c S j w A : ℕ) (hj : j≤A) (hw : w≤A) :
    BitSparsePaidMounted.bill m c S j w≤BitSparsePaidMounted.bill m c S A A := by
  dsimp only [BitSparsePaidMounted.bill,BitSparsePackedPacket.budget,BitSparsePackedInput.cost,
    BitSparsePaidMounted.coreBudget,BitSparsePackedPacket.loadCost,BitSparsePaidTrial.budget,
    BitSparsePaidDivision.frame,BitSparsePaidPoly.unit,BitSparsePaidKrylov.step,
    BitSparsePaidKrylov.dotBudget,BitSparsePaidKrylov.combineBudget,BitSparsePaidCheck.Budget]
  gcongr

private theorem polynomial (m c S A : ℕ) :
    BitSparsePaidMounted.bill m c S A A≤409654*(A+1)^4*((m+1)*(S+c)+(m+1)^2+1) := by
  -- Each displayed coefficient is the difference after expanding the two prices.
  -- The kernel checks this identity exactly, including all constant and zero-width terms.
  let surplus := 665043+(2814820)*A+(4453488)*A^2+(3123112)*A^3+(819308)*A^4+(460104+(2200099)*A+(3838959)*A^2+(2918320)*A^3+(819308)*A^4)*m+(122174+(695268)*A+(1351404)*A^2+(1106136)*A^3+(327734)*A^4)*m^2+(409551+(1638481)*A+(2457873)*A^2+(1638616)*A^3+(409654)*A^4+(409410+(1638212)*A+(2457724)*A^2+(1638616)*A^3+(409654)*A^4)*m)*c+(409626+(1638600)*A+(2457924)*A^2+(1638616)*A^3+(409654)*A^4+(409610+(1638584)*A+(2457924)*A^2+(1638616)*A^3+(409654)*A^4)*m)*S
  apply (Nat.le_add_right _ surplus).trans_eq
  dsimp only [surplus,BitSparsePaidMounted.bill,BitSparsePackedPacket.budget,BitSparsePackedInput.cost,
    BitSparsePaidMounted.coreBudget,BitSparsePackedPacket.loadCost,BitSparsePaidTrial.budget,
    BitSparsePaidDivision.frame,BitSparsePaidPoly.unit,BitSparsePaidKrylov.step,
    BitSparsePaidKrylov.dotBudget,BitSparsePaidKrylov.combineBudget,BitSparsePaidCheck.Budget]
  ring

theorem paid {m c : ℕ} (M : Mounted m c) (j A : ℕ) (bits : List Bool)
    (hj : j≤A) (hw : width m≤A) :
    (A+1)*(BitSparsePaidMounted.solve M j bits).work≤ceiling M j A := by
  have slots := ((BitSparsePaidMounted.solve M j bits).fits.trans
    (widen m c M.visits j (width m) A hj hw)).trans (polynomial m c M.visits A)
  calc
    _ ≤ (A+1)*(409654*(A+1)^4*((m+1)*(M.visits+c)+(m+1)^2+1)) := Nat.mul_le_mul_left _ slots
    _ = 409654*(A+1)^5*((m+1)*(M.visits+c)+(m+1)^2+1) := by ring
    _ ≤ ceiling M j A := by
      unfold ceiling area
      apply Nat.mul_le_mul_left
      omega

def reserve {m c : ℕ} (M : Mounted m c) (j remaining : ℕ) (bits : List Bool) :=
  let A := BitSparseResidentLayout.addressWidth (BitSparseResidentLayout.reachedFrame M j)
  let cap := ceiling M j A
  if cap≤remaining then
    (BitSparsePaidMounted.solve M j bits).value.map (fun out=>(out,remaining-cap))
  else none

theorem reached {m c : ℕ} (M : Mounted m c) (j remaining : ℕ) (bits : List Bool) :
    let L := BitSparseResidentLayout.reachedFrame M j
    let A := BitSparseResidentLayout.addressWidth L
    reserve M j remaining bits=BitSparseResidentLayout.reserve M j remaining bits ∧
      (A+1)*(BitSparsePaidMounted.solve M j bits).work≤ceiling M j A := by
  intro L A
  constructor
  · simp only [reserve,BitSparseResidentLayout.reserve,BitSparseLiveReserve.reserve,
      (BitSparsePaidMounted.solve M j bits).agrees]
  · have operand := BitSparseResidentAddress.operand_width (BitSparseResidentLayout.slots L) j (width m)
    exact paid M j A bits operand.1 operand.2

end BitSparsePaidEnvelope
set_option linter.hashCommand false in
#print axioms BitSparsePaidEnvelope.reached
