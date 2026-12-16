module

public import BitTapePackPush
public import BitTapeRank

@[expose] public section

/-! Turn the high-padded, low-first sorted labels into short canonical
tree records. Scan backwards to expose the high padding first. -/
namespace BitTape.Packing.Demand.Strip
open BitXCode (T num)
open TreeIO (tape)
open Push (Port bank)
open BitXHeap (encode value_encode)
set_option autoImplicit false
set_option maxHeartbeats 560000

inductive State where | rewind | front | leaf | strip | read | yes | yesTag | tag | done
  deriving DecidableEq
instance : Fintype State := ⟨{.rewind,.front,.leaf,.strip,.read,.yes,.yesTag,.tag,.done},
  by intro i;cases i <;> simp⟩

def rule : Rule Port Cell State
  | .rewind,h => match h .n with
    | some c => (.rewind,bank .pop .stay (.push c))
    | none => (.front,fun _=>.stay)
  | .front,h => match h .tmp with
    | none => (.done,fun _=>.stay)
    | some _ => (.leaf,bank .stay (.push .last) .pop)
  | .leaf,_ => (.strip,bank .stay (.push (.bit true)) .stay)
  | .strip,h => match h .tmp with
    | some (.bit false) => (.strip,bank .stay .stay .pop)
    | _ => (.read,fun _=>.stay)
  | .read,h => match h .tmp with
    | some (.bit true) => (.yes,bank .stay (.push (.bit true)) .pop)
    | some (.bit false) => (.tag,bank .stay (.push (.bit true)) .pop)
    | _ => (.front,fun _=>.stay)
  | .yes,_ => (.yesTag,bank .stay (.push (.bit true)) .stay)
  | .yesTag,_ => (.tag,bank .stay (.push (.bit false)) .stay)
  | .tag,_ => (.read,bank .stay (.push (.bit false)) .stay)
  | .done,_ => (.done,fun _=>.stay)

theorem rewind (n c t : L) :
    Runs rule .rewind (bank n c t) .front (bank [] c (n.reverse++t))
      (n.length+1) := by
  induction n generalizing t with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons a as ih =>
    have h : Runs rule .rewind (bank (a::as) c t) .rewind (bank as c (a::t)) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (a::t))).mono (by omega)


theorem add (b : Bool) (c t : L) :
    Runs rule .read (bank [] c (.bit b::t))
      .read (bank [] (.bit false::(tape (.bit b)++c)) t) 4 := by
  have done (x : L) : Runs rule .tag (bank [] x t)
      .read (bank [] (.bit false::x) t) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
  cases b with
  | false =>
    have a : Runs rule .read (bank [] c (.bit false::t))
        .tag (bank [] (.bit true::c) t) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
    exact (a.trans (done _)).mono (by decide)
  | true =>
    have a : Runs rule .read (bank [] c (.bit true::t))
        .yes (bank [] (.bit true::c) t) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
    have d : Runs rule .yes (bank [] (.bit true::c) t)
        .yesTag (bank [] (.bit true::.bit true::c) t) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
    have e : Runs rule .yesTag (bank [] (.bit true::.bit true::c) t)
        .tag (bank [] (.bit false::.bit true::.bit true::c) t) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    exact ((a.trans d).trans e).trans (done _)

theorem digits (bs : List Bool) (c t : L) :
    Runs rule .read (bank [] (.bit true::c) ((bits bs).reverse++t))
      .read (bank [] (tape (.bits bs)++c) t) (4*bs.length) := by
  induction bs generalizing t with
  | nil => exact Runs.refl _ _
  | cons b bs ih =>
    rw [show bits (b::bs)=.bit b::bits bs from rfl,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.mul_add,mul_one]
    have r := (ih (.bit b::t)).trans (add b (tape (.bits bs)++c) t)
    change Runs _ _ _ _ (bank [] (tape (.pair (.bit b) (.bits bs))++c) _) _
    simpa only [tape,TreeIO.word,bits,List.map_cons,List.map_append,List.cons_append,
      List.append_assoc] using r


def Tail (t : L) := t=[] ∨ ∃ v,t=.last::v
theorem strip (xs : List Bool) (t y : L) (ok : Tail t) :
    Runs rule .strip (bank [] y (bits xs++t)) .read (bank [] y (bits (Rect.stripHigh xs)++t))
      (xs.length+1) := by
  induction xs with
  | nil =>
    rcases ok with rfl|⟨_,rfl⟩ <;> exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons b xs ih =>
    cases b with
    | true =>
      have h : Runs rule .strip (bank [] y (bits (true::xs)++t)) .read
          (bank [] y (bits (true::xs)++t)) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
      exact h.mono (Nat.succ_le_succ (Nat.zero_le _))
    | false =>
      have h : Runs rule .strip (bank [] y (bits (false::xs)++t)) .strip
          (bank [] y (bits xs++t)) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
      rw [Rect.stripHigh,List.length_cons]
      exact (h.trans ih).mono (by omega)

theorem canonical {w c : ℕ} (h : c<2^w) :
    Rect.stripHigh (low c w).reverse=(encode c.size c).reverse := by
  have t := Rect.trim_eq (encode w c)
  rw [Rect.trim,value_encode h] at t
  rw [Mod.Update.low_eq,←t,List.reverse_reverse]

theorem one {w c : ℕ} (h : c<2^w) (t y : L) (ok : Tail t) :
    Runs rule .front (bank [] y ((Rank.label w c).reverse++t))
      .front (bank [] (segment (num c)++y) t) (5*w+4) := by
  let xs := (low c w).reverse
  let z := bits xs++t
  have a : Runs rule .front (bank [] y (.last::z)) .leaf (bank [] (.last::y) z) 1 :=
    Runs.one rfl (by intro i;cases i <;> rfl)
  have b : Runs rule .leaf (bank [] (.last::y) z) .strip (bank [] (.bit true::.last::y) z) 1 :=
    Runs.one rfl (by intro i;cases i <;> rfl)
  have d := strip xs t (.bit true::.last::y) ok
  have eq : bits (Rect.stripHigh xs)=(bits (encode c.size c)).reverse := by
    rw [show Rect.stripHigh xs = _ from canonical h]
    simp only [bits,List.map_reverse]
  rw [eq,show xs.length=w by simp [xs,low]] at d
  have v := digits (encode c.size c) (.last::y) t
  rw [BitXHeap.encode_length] at v
  have endp : Runs rule .read (bank [] (tape (num c)++ .last::y) t)
      .front (bank [] (tape (num c)++ .last::y) t) 1 := by
    rcases ok with rfl|⟨_,rfl⟩ <;> exact Runs.one rfl (by intro i;cases i <;> rfl)
  have sh := Nat.size_le.mpr h
  have e : (Rank.label w c).reverse++t=.last::z := by simp [Rank.label,z,bits,xs]
  rw [e,segment,List.append_assoc,List.singleton_append]
  exact ((((a.trans b).trans d).trans v).trans endp).mono (by omega)

theorem all {w : ℕ} (cs : List ℕ) (fit : ∀ c∈cs,c<2^w) (t y : L) (ok : Tail t) :
    Runs rule .front (bank [] y ((Rank.labels w cs).reverse++t))
      .front (bank [] (batch num cs++y) t) (cs.length*(5*w+4)) := by
  induction cs generalizing t with
  | nil => rw [List.length_nil,zero_mul];exact Runs.refl _ _
  | cons c cs ih =>
    have l : Tail ((Rank.label w c).reverse++t) := Or.inr ⟨(bits (low c w)).reverse++t,by simp [Rank.label]⟩
    have b := ih (fun x h=>fit x (List.mem_cons_of_mem _ h)) _ l
    simp only [Rank.labels,List.flatMap_cons,List.reverse_append,List.append_assoc,batch,
      List.length_cons] at b ⊢
    rw [Nat.succ_mul]
    exact b.trans (one (fit c List.mem_cons_self) t (batch num cs++y) ok)

def block := Push.link.call rule .rewind .done (fun _=>rfl)
def price (w n : ℕ) := n*(6*w+5)+2

theorem exec {w : ℕ} (cs : List ℕ) (fit : ∀ c∈cs,c<2^w) :
    block.Exec (Once.bank [] (Rank.labels w cs)) (Once.bank (batch num cs) []) (price w cs.length) := by
  have a := rewind (Rank.labels w cs) [] []
  have b := all cs fit [] [] (Or.inl rfl)
  simp only [List.append_nil] at a b
  have d : Runs rule .front (bank [] (batch num cs) []) .done (bank [] (batch num cs) []) 1 :=
    Runs.one rfl (by intro i;cases i <;> rfl)
  have l := Rank.lablen w cs
  apply Push.link.invoke (fun _=>rfl)
    (((a.trans b).trans d).mono (show _ ≤ price w cs.length by rw [l,price];apply le_of_eq;ring))
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i e;cases i <;> cases e

end BitTape.Packing.Demand.Strip
#print axioms BitTape.Packing.Demand.Strip.exec
