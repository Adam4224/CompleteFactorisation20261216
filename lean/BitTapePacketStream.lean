module

public import BitTapePacket

@[expose] public section

/-! Exact sampling at arbitrary stream offsets. The cursor passed to the
next routine is independent of every answer. -/
namespace BitTape.Packet
open SparseRecoveryCodec (Code)
open LiteralSparsePacket (readCode writeCode writeVec write)
open Draw (Covers covers_append)
variable {j m n k : ℕ}

def wordAt (w : Stream) : (j : ℕ) → ℕ → KalaiExactCoin.Word j
  | 0,_ => ()
  | j+1,p => (w p,wordAt w j (p+1))

theorem covers_word (w : Stream) (p : ℕ) (x : KalaiExactCoin.Word j) :
    Covers w p (KalaiExactCoin.encode j x) ↔ wordAt w j p=x := by
  induction j generalizing p with
  | zero => cases x; exact iff_of_true True.intro rfl
  | succ j ih =>
    obtain ⟨a,x⟩ := x
    rw [KalaiExactCoin.encode,Covers,ih,wordAt]
    change _ ↔ ((w p,wordAt w j (p+1)) : Bool × KalaiExactCoin.Word j)=(a,x)
    rw [Prod.mk.injEq]

def vecAt (w : Stream) (p n k : ℕ) (i : Fin n) : Code k :=
  readCode k (wordAt w k (p+i.val*k))

theorem covers_vec (w : Stream) (p : ℕ) (x : Fin n → Code k) :
    Covers w p (writeVec x) ↔ vecAt w p n k=x := by
  induction n generalizing p with
  | zero =>
    constructor
    · intro;funext i;exact i.elim0
    · intro;exact True.intro
  | succ n ih =>
    rw [write_cons,covers_append,Sparse.length_encode,←write_encode,covers_word,ih]
    have head : vecAt w p (n+1) k 0 = readCode k (wordAt w k p) := by
      simp [vecAt]
    have tail (i : Fin n) : vecAt w p (n+1) k i.succ = vecAt w (p+k) n k i := by
      simp only [vecAt,Fin.val_succ,Nat.succ_mul]
      rw [show p+(i.val*k+k)=p+k+i.val*k by omega]
    constructor
    · rintro ⟨a,b⟩
      funext i
      refine Fin.cases ?_ (fun t => ?_) i
      · rw [head,a,LiteralSparsePacket.read_code]
      · rw [tail,b]; rfl
    · rintro rfl
      constructor
      · rw [head,LiteralSparsePacket.write_code]
      · exact funext fun i => (tail i).symm

def sample (j m n k : ℕ) (w : Stream) (p : ℕ) : Data j m n k :=
  (wordAt w j p,((vecAt w (p+j) m k,vecAt w (p+j+m*k) n k),
    (vecAt w (p+j+m*k+n*k) m k,vecAt w (p+j+m*k+n*k+m*k) m k)))

theorem covers_write (w : Stream) (p : ℕ) (t : Data j m n k) :
    Covers w p (write t) ↔ sample j m n k w p=t := by
  obtain ⟨x,⟨d,e⟩,v,u⟩ := t
  simp only [write,List.append_assoc,covers_append,covers_word,covers_vec,
    LiteralSparsePacket.encode_length,LiteralSparsePacket.write_vec_length,
    sample,Prod.mk.injEq,and_assoc]

theorem sampled (j m n k : ℕ) (w : Stream) (p : ℕ) :
    (Draw.compile rule done).Halts w (enter start (setup j m n k [] [] [] [] []) p)
      (enter done (result (sample j m n k w p)) (p+(j+(3*m+n)*k))) (2*price j m n k) :=
  halts _ p w ((covers_write w p _).mpr rfl)

theorem literal_read (j m n k : ℕ) (w : Stream) (p : ℕ) (suffix : List Bool) :
    let t := sample j m n k w p
    LiteralSparsePacket.read j m n k (write t++suffix) =
      some (LiteralSparsePacket.packet t,suffix) :=
  LiteralSparsePacket.roundtrip _ _

theorem write_injective : Function.Injective (write (j:=j) (r:=m) (c:=n) (w:=k)) := by
  intro a b eq
  let w : Stream := fun i => (write a).getD i false
  have prefix_read (xs : List Bool) :
      Covers (fun i => xs.getD i false) 0 xs := by
    suffices ∀ (u : Stream) (p : ℕ), (∀ i : ℕ, u (p+i) = xs.getD i false) →
        Covers u p xs by
      apply this
      simp
    induction xs with
    | nil => intro u p h; exact True.intro
    | cons z xs ih =>
      intro u p h
      rw [Covers]
      exact ⟨h 0,ih u (p+1) (fun i => by rw [show p+1+i=p+(i+1) by omega]; exact h (i+1))⟩
  have h : Covers w 0 (write a) := prefix_read (write a)
  have same : Covers w 0 (write b) := by rw [←eq];exact h
  exact ((covers_write w 0 a).mp h).symm.trans ((covers_write w 0 b).mp same)

end BitTape.Packet
#print axioms BitTape.Packet.sampled
#print axioms BitTape.Packet.write_injective
