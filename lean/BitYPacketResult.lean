module

public import BitYPacketMeta

@[expose] public section

/-! The marked packet is always complete after a successful fixed-size
prefix read. On a failed read the exact source charge depends on the
number of bits present. -/
namespace BitYPacket
open BitXCode BitYCost BitYSparseCode
open BitSparsePaidMounted (solve core)
open BitSparseLiveReserve (Mounted)
open BitSparsePacketReadClock (word)
open BitSparsePackedPacket (Packet)
open SparseSolverField (width)
set_option maxHeartbeats 2900000
set_option maxRecDepth 20000

variable {m c j : ℕ} {bits : List Bool}

theorem incomplete (M : Mounted m c) (lt : bits.length < q m c j) :
    (solve M j bits).value = none ∧ (solve M j bits).work = bits.length+2 := by
  have miss := short (q m c j) bits lt
  unfold q count at miss
  simp only [solve]
  split
  next e => simp [miss]
  next a b e => rw [miss] at e; contradiction

theorem complete (M : Mounted m c)
    {a : KalaiExactCoin.Word (q m c j)} {t rest : List Bool}
    {p : Packet m c (width m)}
    (full : word (q m c j) bits = (some (a,t),q m c j))
    (seen : BitSparsePackedPacket.read j m c (width m) (KalaiExactCoin.encode (q m c j) a) =
      (some (p,rest),packetFee j m c (width m))) :
    (solve M j bits).value = some ((core M p).value,t) ∧
    (solve M j bits).work = debit m c j+(core M p).work := by
  unfold debit q count at *
  simp only [solve]
  split
  next e => rw [full] at e; contradiction
  next x tail e =>
    rw [full] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    split
    next e => rw [seen] at e; contradiction
    next z l e =>
      rw [seen] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      simp only [full,seen]
      exact ⟨rfl,Nat.add_right_comm _ _ _⟩

def lengthBody : T := .branch .arg (.literal .nil) (inc (.app .self (.snd .arg)))

theorem length_cost (B : ℕ) (bits : List Bool) (h : bits.length ≤ B) (ρ : T) :
    Within lengthBody (push (.bits bits) lengthBody ρ)
      (num bits.length) (bits.length*(tick B+15)+5) := by
  induction bits with
  | nil =>
    exact (Within.no .arg .literal).mono (by simp)
  | cons b xs ih =>
    rw [List.length_cons] at h ⊢
    have prev := ih (by omega)
    have here : Within .arg (push (.bits (b::xs)) lengthBody ρ) (.pair (.bit b) (.bits xs)) 2 := .arg
    exact (Within.yes here (inc_eval (Within.app .self here.right prev) h)).mono
      (by rw [Nat.succ_mul]; omega)

end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.complete
