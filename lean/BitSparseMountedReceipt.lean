module

public import BitSparseDirectCursor
public import BitSparsePacketReadClock

@[expose] public section

/-! Astra 6.2. Attach the reached mark and actual resident support arrays
to the charged sparse packet and its unchanged stopped outcome. -/
namespace BitSparseMountedReceipt

open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open SparseSolverField (width)
open BitSparseCoreMounted (area reachedSlots)
open BitSparseCorePrice (bitPrice)
open MainInternalChildLoop (Outcome)
open NativeMixedLedger NativeObservedArchive
open BitSparseIndexed (tabulate)

set_option maxHeartbeats 4000000
set_option maxRecDepth 22000

structure Receipt (A : Type) where
  result : Option (A×List Bool)
  work : ℕ

def resident {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (input : List Bool) : Receipt (Option (List (ℕ×ZMod 2))) :=
  let q := j+(3*m+c)*width m
  let packedRead := BitSparsePacketReadClock.word q input
  match packedRead.1 with
  | none => ⟨none,bitPrice A (packedRead.2+1)⟩
  | some (word,tail) =>
    let replay := KalaiExactCoin.encode q word
    let out := BitSparseCoreMounted.run fw bw j replay
    ⟨some (out.1,tail),bitPrice A (packedRead.2+q+2)+bitPrice A (reachedSlots fw bw j replay)⟩

theorem resident_value {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (input : List Bool) :
    (resident fw bw j A input).result=
      (KalaiExactCoin.readWord (j+(3*m+c)*width m) input).map
        (fun (w,tail)=>
          ((BitSparseCoreMounted.run fw bw j (KalaiExactCoin.encode (j+(3*m+c)*width m) w)).1,tail)) := by
  simp only [resident,BitSparsePacketReadClock.word_value]
  cases KalaiExactCoin.readWord (j+(3*m+c)*width m) input with
  | none => rfl
  | some p => cases p; rfl

theorem resident_price {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (input : List Bool) (hj : j≤A) (hw : width m≤A) :
    let S := (edges fw.get).length+(edges bw.get).length
    (resident fw bw j A input).work ≤ 327734*(A+1)^5*area m c S j := by
  intro S
  let P := area m c S j
  let q := j+(3*m+c)*width m
  have m2 : m≤(m+1)^2 := by nlinarith
  have cP : c≤(m+1)*(S+c) := by
    calc c ≤ S+c := by omega
         _ = 1*(S+c) := by rw [one_mul]
         _ ≤ (m+1)*(S+c) := Nat.mul_le_mul_right _ (by omega)
  have linear : 3*m+c+1≤3*P := by dsimp [P,area]; omega
  have pack : q+1≤3*P*(A+1) := by
    calc
      q+1 = (j+1)+(3*m+c)*width m := by dsimp [q]; ring
      _ ≤ (A+1)+(3*m+c)*(A+1) :=
        Nat.add_le_add (Nat.add_le_add_right hj 1) (Nat.mul_le_mul_left _ (hw.trans (Nat.le_succ _)))
      _ = (3*m+c+1)*(A+1) := by ring
      _ ≤ 3*P*(A+1) := Nat.mul_le_mul_right _ linear
  have copy : bitPrice A (2*(q+1))≤6*(A+1)^5*P := by
    have p2 : (A+1)^2≤(A+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      bitPrice A (2*(q+1)) ≤ (A+1)*(2*(3*P*(A+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pack)
      _ = 6*(A+1)^2*P := by ring
      _ ≤ 6*(A+1)^5*P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
  have reads : (BitSparsePacketReadClock.word q input).2≤q := BitSparsePacketReadClock.word_slots q input
  unfold resident
  dsimp only
  cases parse : (BitSparsePacketReadClock.word q input).1 with
  | none =>
    change bitPrice A ((BitSparsePacketReadClock.word q input).2+1) ≤ _
    exact (Nat.mul_le_mul_left (A+1) (show (BitSparsePacketReadClock.word q input).2+1≤2*(q+1) by omega)).trans
      (copy.trans (Nat.mul_le_mul_right P (Nat.mul_le_mul_right ((A+1)^5) (by decide))))
  | some p =>
    obtain ⟨word,tail⟩ := p
    change bitPrice A ((BitSparsePacketReadClock.word q input).2+q+2)+
      bitPrice A (reachedSlots fw bw j (KalaiExactCoin.encode q word)) ≤ _
    have core := BitSparseCoreMounted.polylog_price fw bw j A (KalaiExactCoin.encode q word) hj hw
    have read := (Nat.mul_le_mul_left (A+1)
      (show (BitSparsePacketReadClock.word q input).2+q+2≤2*(q+1) by omega)).trans copy
    calc
      _ ≤ 6*(A+1)^5*P+(A+1)*(327728*(A+1)^4)*P := Nat.add_le_add read core
      _ = 327734*(A+1)^5*P := by ring

def archive {N raw s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j A : ℕ) (input : List Bool) :
    Receipt (ReachedPublicCursor.Public N s) :=
  let m := rows.length+pivots.length
  let flags := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)
  let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) flags m
  let out := resident (tabulate rs) (columns rs) j A input
  ⟨out.result.map (fun (r,tail)=>((match r with
      | none => .failed
      | some payload => .row (F,pivots,payload)),tail)),out.work⟩

private def attach {N s : ℕ} (F : Family N s) :
    Outcome N (LiteralReachedArchive.Payload s)×List Bool → ReachedPublicCursor.Public N s×List Bool
  | (.failed,tail) => (.failed,tail)
  | (.factor d h,tail) => (.factor d h,tail)
  | (.row x,tail) => (.row (F,x),tail)

private theorem promote {N s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (run : Option (List (ℕ×ZMod 2))×List Bool) :
    (attach F ((match run.1 with
      | none => .failed
      | some payload => .row (pivots,payload)),run.2)).1 =
      (match run.1 with | none=>.failed | some payload=>.row (F,pivots,payload)) := by
  rcases run with ⟨r,tail⟩
  cases r <;> rfl

theorem archive_value {N raw s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j A : ℕ) (input : List Bool) :
    (archive F pivots rows j A input).result =
      BitSparseDirectCursor.solve F id rows j (.row pivots) input := by
  simp only [archive,resident_value,BitSparseDirectCursor.solve,ReachedNativePublicReader.quota,
    ReachedActualSparseWidth.size,id,BitSparseCoreMounted.afterPivot,BitSparseCoreMounted.archive]
  generalize KalaiExactCoin.readWord (j+(3*(rows.length+pivots.length)+
      (LatePublicSparseErasure.keys (RetainedColumnCodes.code F.probeCount)
        (LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s))).length)*
      width (rows.length+pivots.length)) input = packet
  cases packet with
  | none => rfl
  | some result =>
    obtain ⟨front,tail⟩ := result
    let m := rows.length+pivots.length
    let flags := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)
    let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) flags m
    let q := j+(3*m+(LatePublicSparseErasure.keys (RetainedColumnCodes.code F.probeCount) flags).length)*width m
    exact congrArg (fun x=>some (x,tail))
      (promote F pivots (BitSparseCoreMounted.run (tabulate rs) (columns rs) j
        (KalaiExactCoin.encode q front))).symm

end BitSparseMountedReceipt

set_option linter.hashCommand false in
#print axioms BitSparseMountedReceipt.archive_value
set_option linter.hashCommand false in
#print axioms BitSparseMountedReceipt.resident_price
