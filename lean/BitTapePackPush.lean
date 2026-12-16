module

public import BitTapePackOnce

@[expose] public section

/-! Merge a natural-number tape into the short resident context.
Read the low-first digits backwards and prepend a canonical tree.
Only one temporary stack is needed. -/
namespace BitTape.Packing.Push
open BitXCode (T num)
open TreeIO (tape)
set_option autoImplicit false

inductive Port where | n | ctx | tmp
  deriving DecidableEq
instance : Fintype Port := ⟨{.n,.ctx,.tmp}, by intro i;cases i <;> simp⟩
inductive State where | rewind | read | yes | yesTag | tag | done
  deriving DecidableEq
instance : Fintype State := ⟨{.rewind,.read,.yes,.yesTag,.tag,.done}, by intro i;cases i <;> simp⟩
def bank {A : Type} (n c t : A) : Port → A
  | .n => n
  | .ctx => c
  | .tmp => t

def rule : Rule Port Cell State
  | .rewind,h =>
    match h .n with
    | some c => (.rewind,bank .pop .stay (.push c))
    | none => (.read,bank .stay (.push (.bit true)) .stay)
  | .read,h =>
    match h .tmp with
    | some (.bit true) => (.yes,bank .stay (.push (.bit true)) .pop)
    | some _ => (.tag,bank .stay (.push (.bit true)) .pop)
    | none => (.done,bank .stay (.push (.bit false)) .stay)
  | .yes,_ => (.yesTag,bank .stay (.push (.bit true)) .stay)
  | .yesTag,_ => (.tag,bank .stay (.push (.bit false)) .stay)
  | .tag,_ => (.read,bank .stay (.push (.bit false)) .stay)
  | .done,_ => (.done,fun _=>.stay)

theorem rewind (n c t : L) :
    Runs rule .rewind (bank n c t) .read (bank [] (.bit true::c) (n.reverse++t))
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

def link : Link Port Once.Port where
  toSlot
    | .n => some .out
    | .ctx => some .x
    | .tmp => none
  fromSlot
    | .out => some .n
    | .x => some .ctx
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def block := link.call rule .rewind .done (fun _=>rfl)
def price (n : ℕ) := 5*n.size+2

theorem run (n : ℕ) (h : T) :
    block.Exec (Once.bank (tape h) (Compact.bin n))
      (Once.bank (tape (.pair (num n) h)) []) (price n) := by
  have a := rewind (Compact.bin n) (tape h) []
  have b := digits (BitXHeap.encode n.size n) (tape h) []
  have c : Runs rule .read (bank [] (tape (num n)++tape h) [])
      .done (bank [] (tape (.pair (num n) h)) []) 1 := by
    simp only [tape,TreeIO.word,bits,List.map_cons,List.map_append]
    exact Runs.one rfl (by intro i;cases i <;> rfl)
  have r := ((a.trans b).trans c)
  rw [Compact.bin_len,BitXHeap.encode_length] at r
  exact link.invoke (fun _=>rfl) (r.mono (show _ ≤ price n by unfold price;omega))
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> cases e)

end BitTape.Packing.Push
#print axioms BitTape.Packing.Push.run
