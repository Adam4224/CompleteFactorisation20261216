module

public import BitSparseLiveReserve

@[expose] public section

/-! Astra 6.2. Tagged resident address regions for the exact sparse invocation. -/
namespace BitSparseResidentLayout

open SparseSolverField (width)
open SparseSupportTranspose (Table)
open SparseBitField (seedWord)
open BitSparseLiveReserve (Mounted)
open BitSparseCorePrice.Recovery
open NativeMixedLedger NativeObservedArchive
open SparseSupportTranspose (columns)
open BitSparseIndexed (tabulate)

set_option maxHeartbeats 6200000
set_option maxRecDepth 20000

structure Frame (m c : ℕ) where
  visits : ℕ
  markWidth : ℕ

abbrev Frame.w {m c : ℕ} (_ : Frame m c) : ℕ := width m
abbrev Frame.W {m c : ℕ} (_ : Frame m c) : ℕ := 2*m+1

def packetCells {m c : ℕ} (L : Frame m c) : ℕ := L.markWidth+(3*m+c)*L.w+1
def vectorCells (m c : ℕ) : ℕ := 16*(3*m+4)*(m+c+1)
def seedCells {m c : ℕ} (L : Frame m c) : ℕ := 2^(L.w+1)*(L.w+2)
def recoveryCells {m c : ℕ} (L : Frame m c) : ℕ := 16*(L.W+1)^3
def scalarCells {m c : ℕ} (L : Frame m c) : ℕ := 16*(L.w+2)^3

def region {m c : ℕ} (L : Frame m c) : Fin 8→ℕ :=
  ![m,c,L.visits,vectorCells m c,packetCells L,seedCells L,recoveryCells L,scalarCells L]

def stride {m c : ℕ} (L : Frame m c) : ℕ :=
  m+c+L.visits+vectorCells m c+packetCells L+seedCells L+recoveryCells L+scalarCells L

theorem region_fit {m c : ℕ} (L : Frame m c) (i : Fin 8) : region L i≤stride L := by
  fin_cases i
  · change m≤stride L; unfold stride; omega
  · change c≤stride L; unfold stride; omega
  · change L.visits≤stride L; unfold stride; omega
  · change vectorCells m c≤stride L; unfold stride; omega
  · change packetCells L≤stride L; unfold stride; omega
  · change seedCells L≤stride L; unfold stride; omega
  · change recoveryCells L≤stride L; unfold stride; omega
  · change scalarCells L≤stride L; unfold stride; omega

def slots {m c : ℕ} (L : Frame m c) : ℕ := 8*stride L
def addressWidth {m c : ℕ} (L : Frame m c) : ℕ :=
  BitSparseResidentAddress.width (slots L) L.markWidth L.w

def slot {m c : ℕ} (L : Frame m c) (tag : Fin 8) (i : Fin (region L tag)) :
    Fin (slots L) :=
  ⟨tag.val*stride L+i.val,by
    have localFit : i.val<stride L := i.isLt.trans_le (region_fit L tag)
    have upper := Nat.mul_le_mul_right (stride L) tag.isLt
    unfold slots
    rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at upper
    omega⟩

theorem tagged_address {m c : ℕ} (L : Frame m c) (tag : Fin 8) (i : Fin (region L tag))
    (digit : Fin (addressWidth L+1)) :
    BitSparseResidentAddress.address (addressWidth L) (slot L tag i) digit<2^addressWidth L :=
  BitSparseResidentAddress.address_fit (slot L tag i) digit

theorem slot_injective {m c : ℕ} (L : Frame m c) :
    Function.Injective (fun x : Σ tag : Fin 8,Fin (region L tag)=>slot L x.1 x.2) := by
  intro a b h
  obtain ⟨t,i⟩ := a
  obtain ⟨u,j⟩ := b
  have equality : t.val*stride L+i.val=u.val*stride L+j.val := congrArg Fin.val h
  have separate (r s : Fin 8) (x : Fin (region L r)) (y : Fin (region L s))
      (lt : r.val<s.val) : r.val*stride L+x.val<s.val*stride L+y.val := by
    have fit := x.isLt.trans_le (region_fit L r)
    have before := Nat.mul_le_mul_right (stride L) lt
    rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at before
    omega
  have same : t=u := Fin.ext ((lt_trichotomy t.val u.val).resolve_left
    (fun lt=>(Nat.ne_of_lt (separate t u i j lt)) equality) |>.resolve_right
      (fun lt=>(Nat.ne_of_lt (separate u t j i lt)) equality.symm))
  subst u
  have equalIndex : i=j := Fin.ext (Nat.add_left_cancel equality)
  subst j
  rfl

theorem tagged_index {m c n : ℕ} (L : Frame m c) (tag : Fin 8) (fit : n≤region L tag)
    (i : Fin n) (digit : Fin (addressWidth L+1)) :
    BitSparseResidentAddress.address (addressWidth L) (slot L tag (Fin.castLE fit i)) digit<2^addressWidth L :=
  tagged_address L tag (Fin.castLE fit i) digit

theorem support_addresses {m c : ℕ} (L : Frame m c) (i : Fin m) (j : Fin c)
    (digit : Fin (addressWidth L+1)) :
    BitSparseResidentAddress.address (addressWidth L) (slot L 0 i) digit<2^addressWidth L ∧
    BitSparseResidentAddress.address (addressWidth L) (slot L 1 j) digit<2^addressWidth L :=
  ⟨tagged_address L 0 i digit,tagged_address L 1 j digit⟩

theorem packet_address {m c : ℕ} (L : Frame m c) (i : Fin (packetCells L))
    (digit : Fin (addressWidth L+1)) :
    BitSparseResidentAddress.address (addressWidth L) (slot L 4 i) digit<2^addressWidth L :=
  tagged_address L 4 i digit

theorem vector_index {m c : ℕ} (f : Fin (3*m+4)) (block : Fin 16)
    (coord : Fin (m+c+1)) :
    ((block.val*(3*m+4)+f.val)*(m+c+1)+coord.val)<vectorCells m c := by
  unfold vectorCells
  have i := Nat.mul_le_mul_right (3*m+4) block.isLt
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at i
  have frame : block.val*(3*m+4)+f.val<16*(3*m+4) := by have j := f.isLt; omega
  have j := Nat.mul_le_mul_right (m+c+1) frame
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at j
  have k := coord.isLt
  omega

theorem candidate_index {m c : ℕ} (L : Frame m c)
    (i : Fin (SparseBitSeed.candidates L.w).length) (j : Fin (L.w+2)) :
    i.val*(L.w+2)+j.val<seedCells L := by
  unfold seedCells
  have small : i.val<2^L.w := by simpa only [SparseBitSeed.candidate_length] using i.isLt
  have before := Nat.mul_le_mul_right (L.w+2) small
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at before
  have upper := Nat.mul_le_mul_right (L.w+2) (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ L.w))
  change 2^L.w*(L.w+2)≤2^(L.w+1)*(L.w+2) at upper
  have ji := j.isLt
  omega

theorem recovery_bounds {m c : ℕ} (L : Frame m c) (s : SparseSolverField.Seed L.w)
    (positive : 0<m) (reads : List (BitSparseCorePrice.Packed L.w)) (length : reads.length=2*m)
    (z : BitSparseCorePrice.Recovery.Row L.w)
    (reached : z∈BitSparseCorePrice.Recovery.reached (seedWord s) m (2*m)
      (BitSparseCorePrice.Recovery.first L.w m) (BitSparseCorePrice.Recovery.second reads.reverse)) :
    z.rem.length≤L.W ∧ z.num.length≤L.W ∧ z.den.length≤L.W := by
  have len : (decode reads).length=2*m := by simpa only [List.length_map] using length
  have frame := BitSparseRecovery.actual_frame s (SparseSolverField.width_pos positive) m positive (decode reads) len
  have zIn : decodeRow z∈BitSparseRecovery.reachedRows (seedWord s) m (2*m)
      (SparseRecoveryEuclid.first L.w m) (SparseRecoveryEuclid.second (decode reads).reverse) := by
    rw [←first_decode,←show decode reads.reverse=(decode reads).reverse from List.map_reverse,
      ←second_decode,←reached_decode]
    exact List.mem_map.mpr ⟨z,reached,rfl⟩
  simpa only [BitSparseRecovery.fits,decodeRow,List.length_map] using frame.2 _ zIn

theorem recovery_index {m c : ℕ} (L : Frame m c) (row : Fin (L.W+1))
    (form : Fin 3) (coeff : Fin L.W) :
    ((row.val*3+form.val)*L.W+coeff.val)<recoveryCells L := by
  have ht := Nat.mul_le_mul_right 3 row.isLt
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at ht
  have hf := form.isLt
  have h : row.val*3+form.val<3*(L.W+1) := by omega
  have bound := Nat.mul_le_mul_right L.W h
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at bound
  have hc := coeff.isLt
  have cap : 3*(L.W+1)*L.W≤16*(L.W+1)^3 := by
    nlinarith only [Nat.zero_le L.W,Nat.zero_le (L.W*L.W),Nat.zero_le (L.W*L.W*L.W)]
  unfold recoveryCells
  omega

def reachedFrame {m c : ℕ} (M : Mounted m c) (j : ℕ) : Frame m c := ⟨M.visits,j⟩

theorem vector_row_price {m c n : ℕ} (L : Frame m c)
    (v : BitSparseCorePrice.Vector n L.w) (coords : List (Fin n)) (nFit : n≤m+c+1) :
    let A := addressWidth L
    let base := 3*stride L
    let fit : base+n≤slots L := by
      have sz : m+c+1≤vectorCells m c := by
        unfold vectorCells
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have vFit : vectorCells m c≤stride L := region_fit L 3
      have needed := nFit.trans (sz.trans vFit)
      unfold slots
      omega
    let addr := fun x : Fin n=>List.ofFn (fun digit : Fin (L.w+1)=>
      BitSparseResidentAddress.address A (BitSparseReceiptedSolve.indexSlot base fit x)
        (Fin.castLE (Nat.add_le_add_right
          (BitSparseResidentAddress.operand_width (slots L) L.markWidth L.w).2 1) digit))
    BitSparseReceiptedSolve.readRows addr coords≤(BitSparseCorePrice.row v coords).2*(L.w+1)*(A+1) := by
  intro A base fit _addr
  exact BitSparseReceiptedSolve.row_reads v coords base fit

theorem reached_price {m c : ℕ} (M : Mounted m c) (j : ℕ) (bits : List Bool) :
    let A := addressWidth (reachedFrame M j)
    (BitSparseReceiptedSolve.resident M.forward M.backward j A bits).work≤
      BitSparseLiveReserve.ceiling M j A := by
  intro A
  exact BitSparseLiveReserve.reserved_price M j A bits
    (BitSparseResidentAddress.operand_width (slots (reachedFrame M j)) j (width m)).1
    (BitSparseResidentAddress.operand_width (slots (reachedFrame M j)) j (width m)).2

def reserve {m c : ℕ} (M : Mounted m c) (j left : ℕ) (bits : List Bool) :=
  BitSparseLiveReserve.reserve M j (addressWidth (reachedFrame M j)) left bits

theorem reserved_value {m c : ℕ} (M : Mounted m c) (j left : ℕ) (bits : List Bool)
    (fit : BitSparseLiveReserve.ceiling M j (addressWidth (reachedFrame M j))≤left) :
    (reserve M j left bits).map Prod.fst=BitSparseLiveReserve.solve M j bits := by
  unfold reserve BitSparseLiveReserve.reserve
  dsimp only
  rw [if_pos fit]
  cases BitSparseLiveReserve.solve M j bits <;> rfl

abbrev archiveFlags {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)

abbrev archiveSupports {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) :=
  LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) (archiveFlags F rows pivots)
    (rows.length+pivots.length)

def archiveBudget {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (j : ℕ) : ℕ :=
  let M := BitSparseLiveReserve.fromSupports (archiveSupports F rows pivots)
  BitSparseLiveReserve.ceiling M j (addressWidth (reachedFrame M j))

def archive {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (j left : ℕ) (bits : List Bool) :
    Option ((ReachedPublicCursor.Public N s×List Bool)×ℕ) :=
  let M := BitSparseLiveReserve.fromSupports (archiveSupports F rows pivots)
  (reserve M j left bits).map fun ((r,tail),left) =>
    (((match r with | none => .failed | some payload => .row (F,pivots,payload)),tail),left)

theorem archive_value {N raw s : ℕ} (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (j left : ℕ) (bits : List Bool)
    (fit : archiveBudget F rows pivots j≤left) :
    (archive F rows pivots j left bits).map Prod.fst=
      BitSparseDirectCursor.solve F id rows j (.row pivots) bits := by
  let M := BitSparseLiveReserve.fromSupports (archiveSupports F rows pivots)
  let A := addressWidth (reachedFrame M j)
  have eq : archive F rows pivots j left bits=BitSparseLiveReserve.archive F pivots rows j A left bits := rfl
  rw [eq]
  exact BitSparseLiveReserve.archive_value F pivots rows j A left bits fit

end BitSparseResidentLayout

set_option linter.hashCommand false in
#print axioms BitSparseResidentLayout.recovery_bounds
set_option linter.hashCommand false in
#print axioms BitSparseResidentLayout.vector_row_price
set_option linter.hashCommand false in
#print axioms BitSparseResidentLayout.reached_price
set_option linter.hashCommand false in
#print axioms BitSparseResidentLayout.reserved_value
set_option linter.hashCommand false in
#print axioms BitSparseResidentLayout.archive_value
