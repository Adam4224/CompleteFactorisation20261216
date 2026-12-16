module

public import BitSparsePackedInput

@[expose] public section

/-! Astra 6.2. A sized, materialized packet for the paid sparse trial. -/
namespace BitSparsePackedPacket
open BitSparsePaidFold
open BitSparsePackedInput (Words codes)
open BitSparsePacketReadClock (Read finish bind)
open BitSparseCorePrice (Packed Vector)
open SparseRecoveryCodec (Code)
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Buffer (w n : ℕ) where
  data : Words w
  length_eq : data.length=n

def vector (w n : ℕ) (bits : List Bool) : Read (Buffer w n) :=
  let r := BitSparsePackedInput.vec w n 0 bits
  match eq : r.1 with
  | none => (none,r.2)
  | some (xs,tail) => (some (⟨xs,BitSparsePackedInput.vec_length eq⟩,tail),r.2)

theorem vector_value (w n : ℕ) (bits : List Bool) :
    (vector w n bits).1.map (fun z=>(codes z.1.data,z.2))=LiteralSparsePacket.readVec w 0 n bits := by
  rw [←BitSparsePackedInput.vec_value]
  simp only [vector]
  split <;> rename_i h <;>
    exact (congrArg (Option.map (fun z : Words w×List Bool=>(codes z.1,z.2))) h).symm

theorem vector_cost (w n : ℕ) (bits : List Bool) : (vector w n bits).2≤BitSparsePackedInput.cost w n := by
  simp only [vector]
  split <;> exact BitSparsePackedInput.vec_cost _ _ _ _

abbrev loadCost (n w : ℕ) := n*(w*12+4*w)+4*n+6*(n+1)

def load {n w : ℕ} (xs : Buffer w n) :
    Paid (BitSparseCoreMounted.load n (codes xs.data)) (loadCost n w) := by
  let source := (codes xs.data).toArray
  let p := tab fun i : Fin n=>tab fun j : Fin w=>
    charge (((source[i.val]?.map Prod.snd).getD (0 : Code w)) j) 12
  refine ⟨p.value,p.work+6*(n+1),p.agrees,?_⟩
  have h := p.fits
  simpa [loadCost] using Nat.add_le_add_right h (6*(n+1))

structure Packet (m c w : ℕ) where
  mark : ℕ
  left : Buffer w m
  right : Buffer w c
  vector : Buffer w m
  test : Buffer w m

def forget {m c w : ℕ} (p : Packet m c w) : LiteralLatePivotPhase.Packet w :=
  ⟨p.mark,codes p.left.data,codes p.right.data,codes p.vector.data,codes p.test.data⟩

def read (j m c w : ℕ) (bits : List Bool) : Read (Packet m c w) :=
  bind (BitSparsePacketReadClock.word j bits) fun mark a=>
    bind (vector w m a) fun d b=>bind (vector w c b) fun e v=>
    bind (vector w m v) fun x u=>bind (vector w m u) fun y tail=>
    (some (⟨KalaiExactCoin.value j mark,d,e,x,y⟩,tail),8*(j+1)^3)

theorem value (j m c w : ℕ) (bits : List Bool) :
    (read j m c w bits).1.map (fun z=>(forget z.1,z.2))=LiteralSparsePacket.read j m c w bits := by
  simp only [read,BitSparsePacketReadClock.bind_value,BitSparsePacketReadClock.word_value,LiteralSparsePacket.read]
  cases KalaiExactCoin.readWord j bits with
  | none => rfl
  | some a =>
    obtain ⟨mark,a⟩ := a
    dsimp only [Option.bind,Option.map]
    rw [←vector_value w m a]
    cases (vector w m a).1 with
    | none => rfl
    | some b =>
      obtain ⟨d,b⟩ := b
      dsimp only [Option.bind,Option.map]
      rw [←vector_value w c b]
      cases (vector w c b).1 with
      | none => rfl
      | some k =>
        obtain ⟨e,v⟩ := k
        dsimp only [Option.bind,Option.map]
        rw [←vector_value w m v]
        cases (vector w m v).1 with
        | none => rfl
        | some k =>
          obtain ⟨x,u⟩ := k
          dsimp only [Option.bind,Option.map]
          rw [←vector_value w m u]
          cases (vector w m u).1 with
          | none => rfl
          | some k => cases k; rfl

abbrev budget (j m c w : ℕ) :=
  j+(BitSparsePackedInput.cost w m+(BitSparsePackedInput.cost w c+
    (BitSparsePackedInput.cost w m+(BitSparsePackedInput.cost w m+8*(j+1)^3))))

theorem cost (j m c w : ℕ) (bits : List Bool) : (read j m c w bits).2≤budget j m c w := by
  unfold read budget
  apply (BitSparsePacketReadClock.bind_slots _ _ _ ?_).trans
    (Nat.add_le_add_right (BitSparsePacketReadClock.word_slots j bits) _)
  intro _ a
  apply (BitSparsePacketReadClock.bind_slots _ _ _ ?_).trans (Nat.add_le_add_right (vector_cost w m a) _)
  intro _ b
  apply (BitSparsePacketReadClock.bind_slots _ _ _ ?_).trans (Nat.add_le_add_right (vector_cost w c b) _)
  intro _ v
  apply (BitSparsePacketReadClock.bind_slots _ _ _ ?_).trans (Nat.add_le_add_right (vector_cost w m v) _)
  intro _ u
  apply (BitSparsePacketReadClock.bind_slots _ _ _ ?_).trans (Nat.add_le_add_right (vector_cost w m u) _)
  intro _ _; exact le_rfl

end BitSparsePackedPacket
set_option linter.hashCommand false in
#print axioms BitSparsePackedPacket.value
set_option linter.hashCommand false in
#print axioms BitSparsePackedPacket.cost
