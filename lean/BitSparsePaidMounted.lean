module

public import BitSparsePackedPacket
public import BitSparsePaidTrial
public import BitSparseLiveReserve

@[expose] public section

/-! Astra 6.2. The actual field search supplies the polynomial used by
the paid trial. Its identification with a mathematical field seed is used
only in a proof. All outcomes share one input cursor and one work sum. -/
namespace BitSparsePaidMounted
open BitSparsePaidFold
open BitSparseLiveReserve (Mounted)
open BitSparsePackedPacket (Packet forget)
open BitSparseCoreMounted (field)
open SparseSolverField (width)
open BitSparseReceiptedSolve (Dependency)
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev coreBudget (m c S w : ℕ) :=
  128*m^2*(640*(w+1)^4)+3*BitSparsePackedPacket.loadCost m w+
    BitSparsePackedPacket.loadCost c w+BitSparsePaidTrial.budget m c S w+16

def core {m c : ℕ} (M : Mounted m c) (p : Packet m c (width m)) :
    Paid (BitSparseCoreMounted.solvePacket M.forward M.backward (forget p))
      (coreBudget m c M.visits (width m)) := by
  by_cases marked : p.mark<m
  · have pos := Nat.zero_lt_of_lt marked
    have wp := SparseSolverField.width_pos pos
    let seed := BitSparseSeedClock.seed m
    have hs := BitSparseSeedClock.seed_slots m pos
    have same : seed.1=field m := BitSparseSeedClock.seed_value m
    match eq : seed.1 with
    | none =>
      refine ⟨none,seed.2+4,?_,?_⟩
      · simp [BitSparseCoreMounted.solvePacket,forget,marked,←same,eq]
      · change seed.2≤128*m^2*(640*(width m+1)^4) at hs
        dsimp only [coreBudget]; omega
    | some f =>
      have valid : BitSparsePaidRecover.Good (width m) f := by
        let s := SparseFieldSeedSearch.picked (width m) wp
        exact ⟨s,Option.some.inj ((eq.symm.trans same).trans (SparseBitSeed.exact_word _ _))⟩
      let d := BitSparsePackedPacket.load p.left
      let e := BitSparsePackedPacket.load p.right
      let v := BitSparsePackedPacket.load p.vector
      let u := BitSparsePackedPacket.load p.test
      let r := BitSparsePaidTrial.trial f valid wp M.forward M.backward ⟨p.mark,marked⟩
        d.value e.value v.value u.value
      refine ⟨r.value,seed.2+d.work+e.work+v.work+u.work+r.work+10,?_,?_⟩
      · simp only [r.agrees,d.agrees,e.agrees,v.agrees,u.agrees,BitSparseCoreMounted.solvePacket,
          forget,dif_pos marked,←same,eq,Option.bind_some]
      · change seed.2≤128*m^2*(640*(width m+1)^4) at hs
        have hd := d.fits
        have he := e.fits
        have hv := v.fits
        have hu := u.fits
        have hr := r.fits
        rw [M.counted]
        dsimp only [coreBudget,BitSparsePaidKrylov.edges] at hr ⊢
        omega
  · refine ⟨none,2,?_,?_⟩
    · simp [BitSparseCoreMounted.solvePacket,forget,marked]
    · exact (by decide : 2≤16).trans (Nat.le_add_left 16 _)

abbrev bill (m c S j w : ℕ) :=
  4*(j+(3*m+c)*w+1)+BitSparsePackedPacket.budget j m c w+
    coreBudget m c S w+12

def solve {m c : ℕ} (M : Mounted m c) (j : ℕ) (bits : List Bool) :
    Paid (BitSparseLiveReserve.solve M j bits) (bill m c M.visits j (width m)) := by
  let q := j+(3*m+c)*width m
  let first := BitSparsePacketReadClock.word q bits
  have hf := BitSparsePacketReadClock.word_slots q bits
  change first.2≤q at hf
  have eqw := BitSparsePacketReadClock.word_value q bits
  change first.1=KalaiExactCoin.readWord q bits at eqw
  match read : first.1 with
  | none =>
    refine ⟨none,first.2+2,?_,?_⟩
    · simp [BitSparseLiveReserve.solve,←eqw,read,q]
    · dsimp only [bill,q] at hf ⊢; omega
  | some (word,tail) =>
    let front := KalaiExactCoin.encode q word
    let pkt := BitSparsePackedPacket.read j m c (width m) front
    have truth := BitSparsePackedPacket.value j m c (width m) front
    have hp := BitSparsePackedPacket.cost j m c (width m) front
    change pkt.2≤_ at hp
    change pkt.1.map _=_ at truth
    match got : pkt.1 with
    | none =>
      refine ⟨some (none,tail),first.2+3*q+pkt.2+4,?_,?_⟩
      · simp only [got,Option.map_none] at truth
        simp [BitSparseLiveReserve.solve,←eqw,read,BitSparseCoreMounted.run,←truth,front,q]
      · dsimp only [bill,q] at hf ⊢; omega
    | some (p,rest) =>
      let r := core M p
      refine ⟨some (r.value,tail),first.2+3*q+pkt.2+r.work+8,?_,?_⟩
      · simp only [got,Option.map_some] at truth
        simp [r.agrees,BitSparseLiveReserve.solve,←eqw,read,BitSparseCoreMounted.run,←truth,front,q]
      · have hr := r.fits
        dsimp only [bill,q] at hf ⊢; omega

end BitSparsePaidMounted
set_option linter.hashCommand false in
#print axioms BitSparsePaidMounted.solve
