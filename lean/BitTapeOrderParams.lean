module

public import BitTapeOrderFieldData
public import BitTapePickContent
public import BitYBackendDegree
public import BitYBackendAtoms
public import BitYBackendFinish

@[expose] public section

/-! Serialize the actual resident field proposals in itinerary order.
Each component is reversed before its separator so a sequential reader
can push it directly into the corresponding field input tape. -/
noncomputable section
namespace BitTape.Order.Params
open BitYBackend (Focus Final Rate coeffBits flat_bound)
open BitArchiveProductCost (mass)
open BitPublicOrderClock (fit_mass width Fits)
open NativeMixedLedger (slotID)
open BitTape.Order.Stream (L word record)
open Filter

variable {k N : ℕ}

def piece (key n m low a : L) :=
  key.reverse++[.sep]++n.reverse++[.sep]++m.reverse++[.sep]++low.reverse++[.sep]++a.reverse++[.sep]

def key (x : Focus k N) := bits (Pick.Content.nat.put (slotID x.slot))

def modulus (N : ℕ) := Height.nat N

def residue (x : Focus k N) : L :=
  let p := x.call.F.proposal x.slot
  Evaluate.enc ((p.A : ZMod N)*p.m)

def leading (x : Focus k N) := Add.term (x.call.F.proposal x.slot).A

def entry (x : Focus k N) := piece (key x) (modulus N) (residue x) (word x.low) (leading x)

def data (N : ℕ) (z : Final k N) := (LiteralArchiveSquare.itinerary N.size).flatMap fun i=>entry ⟨z.call,i⟩

private theorem cleanTerm (a : ℤ) : Cell.sep ∉ Add.term a := by simp [Stream.term_eq,bits]

theorem clean (x : Focus k N) :
    Cell.sep ∉ key x ∧ Cell.sep ∉ modulus N ∧ Cell.sep ∉ residue x ∧
      Cell.sep ∉ word x.low ∧ Cell.sep ∉ leading x := by
  exact ⟨by simp [key,bits],cleanTerm _,cleanTerm _,Stream.no_sep _,cleanTerm _⟩

theorem piece_length (key n m low a : L) :
    (piece key n m low a).length = key.length+n.length+m.length+low.length+a.length+5 := by
  simp only [piece,List.length_append,List.length_reverse,List.length_singleton]
  omega

private theorem key_length (x : Focus k N) : (key x).length≤2*(N.size+1) := by
  have slot : slotID x.slot≤N.size := by
    rcases x.slot with _|i
    · exact Nat.zero_le _
    · exact i.isLt
  have h := Pick.Content.nat_bound (slotID x.slot)
  change (Pick.Content.nat.put (slotID x.slot)).length ≤ 2*((slotID x.slot).size+1) at h
  have size := (Nat.size_le_size slot).trans (BitYSparse.self_size N.size)
  simp only [key,Verify.bits_length]
  omega

private theorem word_length {p : LiteralPublicOrder.Word} {w : ℕ} (h : Fits p w) :
    (word p).length≤p.length*(w+1) := by
  apply flat_bound
  intro a ha
  rw [Stream.record_length]
  exact Nat.add_le_add_right (h a ha) 1

def entryBound (N : ℕ) := N.size*(coeffBits N.size+2)+8*N.size+10

theorem entry_length (x : Focus k N) (h : x.low.length≤N.size) (ha : x.leading≤N.size)
    (hw : (mass x.low).size≤coeffBits N.size) : (entry x).length≤entryBound N := by
  letI := x.call.nz
  have a := key_length x
  have b : (modulus N).length=N.size+1 := Height.len N
  have c : (residue x).length≤N.size+1 := Evaluate.len _
  have d : (word x.low).length≤N.size*(coeffBits N.size+2) :=
    (word_length (fit_mass x.low hw)).trans (Nat.mul_le_mul_right _ h)
  have e : (leading x).length≤N.size+1 := by
    unfold leading
    rw [Add.term_length]
    exact Nat.add_le_add_right ha 1
  rw [entry,piece_length]
  unfold entryBound
  omega

theorem data_length (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ z : Final k N,
    (data N z).length≤(N.size+1)*entryBound N := by
  filter_upwards [Focus.bounds late] with N h
  intro z
  have g := flat_bound (fun i=>entry (k:=k) ⟨z.call,i⟩) (LiteralArchiveSquare.itinerary N.size) (entryBound N)
    (fun i _=>let x : Focus k N := ⟨z.call,i⟩; entry_length x (h x).1 (h x).2.1 (h x).2.2)
  simpa [data,LiteralArchiveSquare.itinerary,Nat.add_comm] using g

theorem data_rate (late : 15≤k) : Rate 0 (fun N (z : Final k N)=>(data N z).length) := by
  have b := Rate.bits (X:=Final k)
  have c := Rate.c (X:=Final k)
  have coeff : Rate (X:=Final k) 0 (fun N _=>coeffBits N.size) :=
    b.add (b.add ((b.left b).add (c 1)))
  have row : Rate (X:=Final k) 0 (fun N _=>entryBound N) :=
    (((b.left (coeff.add (c 2))).add ((c 8).left b)).add (c 10))
  exact ((b.add (c 1)).left row).mono (data_length late)

end BitTape.Order.Params
#print axioms BitTape.Order.Params.data_rate
