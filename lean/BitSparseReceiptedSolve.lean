module

public import BitSparseMountedReceipt
public import BitSparseSeedClock

@[expose] public section

/-! Astra 6.2. The same mounted sparse execution returns its packet and
seed receipts. A short prefix ends before field search or core solving. -/
namespace BitSparseReceiptedSolve

open SparseSupportTranspose (Table columns)
open SparseSolverField (width)
open LiteralLatePivotPhase (Packet)
open BitSparseCoreMounted (load field packetSlots reachedSlots)
open BitSparseCorePrice (seedSlots bitPrice)
open BitSparseMountedReceipt (Receipt)
open NativeMixedLedger NativeObservedArchive
open BitSparseIndexed (tabulate)

set_option maxHeartbeats 7200000
set_option maxRecDepth 25500

abbrev Dependency := List (ℕ×ZMod 2)

def coreBill {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (p : Packet (width m)) : Option Dependency×ℕ :=
  if mark : p.mark<m then
    let seed := BitSparseSeedClock.seed m
    match seed.1 with
    | none => (none,seed.2)
    | some f =>
      let d := load m p.left
      let e := load c p.right
      let v := load m p.vector
      let u := load m p.test
      let i : Fin m := ⟨p.mark,mark⟩
      let out := BitSparseCorePrice.trial f fw bw i d e v u
      let bill := BitSparseCorePrice.residentSlots f fw bw i d e v u j
      (out.reply,seed.2+(bill-seedSlots (width m)))
  else (none,0)

theorem core_value {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (p : Packet (width m)) :
    (coreBill fw bw j p).1=BitSparseCoreMounted.solvePacket fw bw p := by
  by_cases mark : p.mark<m
  · simp only [coreBill,BitSparseCoreMounted.solvePacket,dif_pos mark,BitSparseSeedClock.seed_value,field]
    cases h : SparseBitSeed.search (width m) (SparseBitSeed.candidates (width m)) <;> simp [h]
  · simp only [coreBill,BitSparseCoreMounted.solvePacket,dif_neg mark]

def coreLimit {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (p : Packet (width m)) : ℕ :=
  if mark : p.mark<m then
    match field m with
    | none => seedSlots (width m)
    | some f => BitSparseCorePrice.residentSlots f fw bw ⟨p.mark,mark⟩
        (load m p.left) (load c p.right) (load m p.vector) (load m p.test) j
  else 0

def seedBudget (m : ℕ) : ℕ := 128*m^2*(640*(width m+1)^4)

theorem core_bound {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (p : Packet (width m)) :
    (coreBill fw bw j p).2≤coreLimit fw bw j p+seedBudget m := by
  by_cases mark : p.mark<m
  · have pos : 0<m := Nat.zero_lt_of_lt mark
    have cap : (BitSparseSeedClock.seed m).2≤seedBudget m := BitSparseSeedClock.seed_slots m pos
    have same : (BitSparseSeedClock.seed m).1=field m := BitSparseSeedClock.seed_value m
    simp only [coreBill,coreLimit,dif_pos mark,same]
    cases field m with
    | none => exact cap.trans (Nat.le_add_left _ _)
    | some f =>
      exact (Nat.add_le_add cap (Nat.sub_le _ _)).trans_eq (Nat.add_comm _ _)
  · simp only [coreBill,coreLimit,dif_neg mark,Prod.snd,zero_add,Nat.zero_le]

private theorem width_paid (m c j w : ℕ) : j+(3*m+c)*w≤packetSlots m c j w := by
  have ww : w≤(w+1)^2 := by nlinarith
  have jj : j≤(j+1)^3 := by nlinarith only [Nat.zero_le (j*j),Nat.zero_le (j*j*j)]
  have vw := Nat.mul_le_mul_left (3*m+c) ww
  unfold packetSlots
  calc
    _ ≤ (j+1)^3+(3*m+c)*(w+1)^2 := Nat.add_le_add jj vw
    _ ≤ _ := ((Nat.le_add_right _ 1).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<8))).trans_eq (by ring)

def replay {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (input : List Bool) : (Option Dependency×List Bool)×ℕ :=
  let w := width m
  let q := j+(3*m+c)*w
  let parse := BitSparsePacketReadClock.packet j m c w input
  let decoding := packetSlots m c j w - q
  match parse.1 with
  | none => ((none,input),parse.2+decoding)
  | some (p,tail) =>
    let solve := coreBill fw bw j p
    ((solve.1,tail),parse.2+decoding+solve.2)

theorem replay_value {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (input : List Bool) :
    (replay fw bw j input).1=BitSparseCoreMounted.run fw bw j input := by
  simp only [replay,BitSparsePacketReadClock.packet_value,BitSparseCoreMounted.run]
  cases LiteralSparsePacket.read j m c (width m) input with
  | none => rfl
  | some pair => obtain ⟨p,tail⟩ := pair; simp only [core_value]

theorem replay_bound {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j : ℕ) (input : List Bool) : (replay fw bw j input).2≤reachedSlots fw bw j input+seedBudget m := by
  have parsed := BitSparsePacketReadClock.packet_slots j m c (width m) input
  have decode := width_paid m c j (width m)
  have pay : (BitSparsePacketReadClock.packet j m c (width m) input).2+
      (packetSlots m c j (width m)-(j+(3*m+c)*width m))≤packetSlots m c j (width m) := by omega
  simp only [replay,BitSparsePacketReadClock.packet_value,reachedSlots]
  cases LiteralSparsePacket.read j m c (width m) input with
  | none => exact pay.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | some pair =>
    obtain ⟨p,tail⟩ := pair
    exact (Nat.add_le_add pay (core_bound fw bw j p)).trans_eq (Nat.add_assoc _ _ _).symm

def resident {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (input : List Bool) : Receipt (Option Dependency) :=
  let q := j+(3*m+c)*width m
  let parsed := BitSparsePacketReadClock.word q input
  match parsed.1 with
  | none => ⟨none,bitPrice A (parsed.2+1)⟩
  | some (w,tail) =>
    let played := replay fw bw j (KalaiExactCoin.encode q w)
    ⟨some (played.1.1,tail),bitPrice A (parsed.2+q+2)+bitPrice A played.2⟩

theorem resident_value {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (input : List Bool) :
    (resident fw bw j A input).result=(BitSparseMountedReceipt.resident fw bw j A input).result := by
  simp only [resident,BitSparseMountedReceipt.resident]
  cases got : (BitSparsePacketReadClock.word (j+(3*m+c)*width m) input).1 with
  | none => simp only [got]
  | some p => obtain ⟨w,t⟩ := p; simp only [got,replay_value]

theorem resident_bound {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (input : List Bool) :
    (resident fw bw j A input).work≤(BitSparseMountedReceipt.resident fw bw j A input).work+
      bitPrice A (seedBudget m) := by
  simp only [resident,BitSparseMountedReceipt.resident]
  cases got : (BitSparsePacketReadClock.word (j+(3*m+c)*width m) input).1 with
  | none => simp only [got]; exact Nat.le_add_right _ _
  | some p =>
    obtain ⟨w,t⟩ := p
    simp only [got]
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left (A+1) (replay_bound fw bw j _)) _).trans_eq ?_
    simp only [bitPrice,Nat.mul_add,Nat.add_assoc]

theorem resident_price {m c : ℕ} (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (j A : ℕ) (input : List Bool) (hj : j≤A) (hw : width m≤A) :
    let S := (SparseSequentialProducts.edges fw.get).length+(SparseSequentialProducts.edges bw.get).length
    (resident fw bw j A input).work≤409654*(A+1)^5*BitSparseCoreMounted.area m c S j := by
  intro S
  let P := BitSparseCoreMounted.area m c S j
  have rows : m^2≤P := by
    dsimp only [P,BitSparseCoreMounted.area]
    nlinarith only [Nat.zero_le (m*(S+c))]
  have seed : bitPrice A (seedBudget m)≤81920*(A+1)^5*P := by
    calc
      _ = 81920*(A+1)*(m^2*(width m+1)^4) := by unfold seedBudget bitPrice; ring
      _ ≤ 81920*(A+1)*(P*(A+1)^4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul rows (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) _))
      _ = _ := by ring
  calc
    _ ≤ (BitSparseMountedReceipt.resident fw bw j A input).work+bitPrice A (seedBudget m) :=
      resident_bound fw bw j A input
    _ ≤ 327734*(A+1)^5*P+81920*(A+1)^5*P :=
      Nat.add_le_add (BitSparseMountedReceipt.resident_price fw bw j A input hj hw) seed
    _ = _ := by ring

def indexSlot {n slots : ℕ} (base : ℕ) (fit : base+n≤slots) (i : Fin n) : Fin slots :=
  ⟨base+i.val,(Nat.add_lt_add_left i.isLt base).trans_le fit⟩

theorem indexed_address {n slots j w : ℕ} (base : ℕ) (fit : base+n≤slots)
    (i : Fin n) (digit : Fin (BitSparseResidentAddress.width slots j w+1)) :
    BitSparseResidentAddress.address (BitSparseResidentAddress.width slots j w)
      (indexSlot base fit i) digit < 2^(BitSparseResidentAddress.width slots j w) :=
  BitSparseResidentAddress.address_fit (indexSlot base fit i) digit

def readRows {n : ℕ} (addr : Fin n→List ℕ) : List (Fin n)→ℕ
  | [] => 0
  | i::is => BitEpochCostPrimitive.readPrice (addr i)+readRows addr is

/-- Apply the bit address width separately to each actual support lookup. -/
theorem row_reads {n w slots j : ℕ} (v : BitSparseCorePrice.Vector n w) (is : List (Fin n))
    (base : ℕ) (fit : base+n≤slots) :
    let A := BitSparseResidentAddress.width slots j w
    let addr := fun i : Fin n=>List.ofFn (fun digit : Fin (w+1) =>
      BitSparseResidentAddress.address A (indexSlot base fit i)
        (Fin.castLE (Nat.add_le_add_right (BitSparseResidentAddress.operand_width slots j w).2 1) digit))
    readRows addr is≤
      (BitSparseCorePrice.row v is).2*(w+1)*(A+1) := by
  intro A addr
  have one (i : Fin n) : BitEpochCostPrimitive.readPrice (addr i)≤(w+1)*(A+1) := by
    have len : (addr i).length=w+1 := List.length_ofFn
    rw [←len]
    apply BitEpochCostPrimitive.read_price
    intro x mem
    obtain ⟨j,hit⟩ := List.mem_ofFn.mp mem
    subst x
    exact indexed_address base fit i _
  induction is with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    simp only [readRows]
    calc
      _ ≤ (w+1)*(A+1)+(BitSparseCorePrice.row v is).2*(w+1)*(A+1) :=
        Nat.add_le_add (one i) ih
      _ = _ := by simp only [BitSparseCorePrice.row]; ring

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

theorem archive_value {N raw s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j A : ℕ) (input : List Bool) :
    (archive F pivots rows j A input).result=BitSparseDirectCursor.solve F id rows j (.row pivots) input := by
  exact (show (archive F pivots rows j A input).result=
    (BitSparseMountedReceipt.archive F pivots rows j A input).result from by
      simp only [archive,BitSparseMountedReceipt.archive,resident_value]
      rfl).trans
        (BitSparseMountedReceipt.archive_value F pivots rows j A input)

theorem archive_price {N raw s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j A : ℕ) (input : List Bool)
    (hj : j≤A) (hw : width (rows.length+pivots.length)≤A) :
    let m := rows.length+pivots.length
    let flags := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)
    let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) flags m
    let S := (SparseSequentialProducts.edges (tabulate rs).get).length+
      (SparseSequentialProducts.edges (columns rs).get).length
    (archive F pivots rows j A input).work≤409654*(A+1)^5*
      BitSparseCoreMounted.area m (LatePublicSparseErasure.keys (RetainedColumnCodes.code F.probeCount) flags).length S j := by
  exact resident_price _ _ j A input hj hw

end BitSparseReceiptedSolve

set_option linter.hashCommand false in
#print axioms BitSparseReceiptedSolve.resident_value
set_option linter.hashCommand false in
#print axioms BitSparseReceiptedSolve.resident_price
set_option linter.hashCommand false in
#print axioms BitSparseReceiptedSolve.row_reads
set_option linter.hashCommand false in
#print axioms BitSparseReceiptedSolve.archive_value
set_option linter.hashCommand false in
#print axioms BitSparseReceiptedSolve.archive_price
