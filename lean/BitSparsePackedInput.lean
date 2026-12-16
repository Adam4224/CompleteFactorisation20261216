module

public import BitSparsePaidFold
public import BitSparseCoreMounted
public import BitSparsePacketReadClock

@[expose] public section

/-! Astra 6.2. Materialize each field word while its bits are in hand.
Future vector loads use already materialized arrays. Incomplete input
visits and charges only the prefix actually read. -/
namespace BitSparsePackedInput
open BitSparsePaidFold
open BitSparseCorePrice (Packed Vector pack unpack)
open BitSparseIndexed (tabulate)
open SparseSupportTranspose (Table)
open BitSparsePacketReadClock (Read)
set_option autoImplicit false
set_option maxHeartbeats 2800000

def packed (w : ℕ) (word : KalaiExactCoin.Word w) :
    Paid (pack (LiteralSparsePacket.readCode w word)) (w*(w+4)) := by
  let p := tab fun i : Fin w=>
    let r := BitSparseCoreMounted.coordinateRun w word i
    have cert := BitSparseCoreMounted.coordinate_run w word i
    (⟨r.1,r.2,congrArg Prod.fst cert,
      (congrArg Prod.snd cert).le.trans i.isLt⟩ : Paid (LiteralSparsePacket.readCode w word i) w)
  apply widen p
  simp
  exact le_of_eq (by ring)

abbrev Words (w : ℕ) := List (ℕ×Packed w)
def codes {w : ℕ} (xs : Words w) : SparseSequentialBits.Tape w :=
  xs.map fun p=>(p.1,unpack p.2)

def vec (w : ℕ) : ℕ→ℕ→List Bool→Read (Words w)
  | 0,_,bits => (some ([],bits),1)
  | n+1,i,bits =>
    let word := BitSparsePacketReadClock.word w bits
    match word.1 with
    | none => (none,word.2+2)
    | some (a,tail) =>
      let p := packed w a
      let r := vec w n (i+1) tail
      (r.1.map (fun z=>((i,p.value)::z.1,z.2)),word.2+p.work+r.2+6)

theorem vec_value (w n i : ℕ) (bits : List Bool) :
    (vec w n i bits).1.map (fun z=>(codes z.1,z.2))=LiteralSparsePacket.readVec w i n bits := by
  induction n generalizing i bits with
  | zero => rfl
  | succ n ih =>
    simp only [vec,LiteralSparsePacket.readVec,BitSparsePacketReadClock.word_value]
    cases read : KalaiExactCoin.readWord w bits with
    | none => rfl
    | some pair =>
      obtain ⟨a,tail⟩ := pair
      dsimp only
      rw [←ih (i+1) tail]
      cases eq : (vec w n (i+1) tail).1 with
      | none => rfl
      | some pair =>
        obtain ⟨xs,rest⟩ := pair
        simp [codes,(packed w a).agrees,BitSparseCorePrice.unpack_pack]

theorem vec_length {w n i : ℕ} {bits rest : List Bool} {xs : Words w}
    (hit : (vec w n i bits).1=some (xs,rest)) : xs.length=n := by
  induction n generalizing i bits xs rest with
  | zero => cases hit; rfl
  | succ n ih =>
    simp only [vec] at hit
    split at hit
    · contradiction
    · rename_i a tail _
      cases eq : (vec w n (i+1) tail).1 with
      | none => simp [eq] at hit
      | some pair =>
        obtain ⟨ys,back⟩ := pair
        rw [eq] at hit
        change some ((i,(packed w a).value)::ys,back)=some (xs,rest) at hit
        cases hit
        exact congrArg Nat.succ (ih eq)

abbrev cost (w n : ℕ) := n*(w+w*(w+4)+6)+1

theorem vec_cost (w n i : ℕ) (bits : List Bool) : (vec w n i bits).2≤cost w n := by
  induction n generalizing i bits with
  | zero => simp [vec,cost]
  | succ n ih =>
    have hw := BitSparsePacketReadClock.word_slots w bits
    simp only [vec]
    split
    · dsimp only [cost]
      nlinarith only [hw,Nat.zero_le (n*(w+w*(w+4)+6)),Nat.zero_le (w*(w+4))]
    · rename_i a tail _
      have hp := (packed w a).fits
      have hr := ih (i+1) tail
      dsimp only [cost] at hr ⊢
      nlinarith only [hw,hp,hr]

end BitSparsePackedInput
set_option linter.hashCommand false in
#print axioms BitSparsePackedInput.vec_value
set_option linter.hashCommand false in
#print axioms BitSparsePackedInput.vec_cost
