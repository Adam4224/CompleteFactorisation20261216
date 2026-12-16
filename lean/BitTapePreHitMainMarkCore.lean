module

public import BitTapeDrawBlock
public import BitTapeModUpdate
public import LiteralSparsePacket

@[expose] public section

/-! Unstream a high-first marked row. Consume the j marks, stack the
j draws, resize low first, erase any excess, restore the width. -/
namespace BitTape.PreHit.Main.Mark
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 420000
variable {j w : ℕ}
abbrev L := List Cell

inductive Slot where
  | index | width | word | copy
  deriving DecidableEq
inductive PC where
  | sample | resize | erase | rewind | done
  deriving DecidableEq

instance : Fintype Slot :=
  ⟨{.index,.width,.word,.copy},by intro i;cases i <;> simp⟩
instance : Fintype PC :=
  ⟨{.sample,.resize,.erase,.rewind,.done},by intro i;cases i <;> simp⟩

def bank (j w a t : L) : Store Slot Cell
  | .index => j
  | .width => w
  | .word => a
  | .copy => t

def tally (j : ℕ) : L := List.replicate j .mark

def rule : Draw.Rule Slot Cell PC
  | .sample,h =>
    match h .index with
    | none => Draw.idle .resize
    | some _ => (true,fun b => (.sample,bankCmd .pop .stay (.push (.bit b)) .stay))
  | .resize,h =>
    match h .width with
    | none => Draw.idle .erase
    | some _ => Draw.pureStep .resize
      (bankCmd .stay .pop (if (h .word).isSome then .pop else .stay)
        (.push ((h .word).getD (.bit false))))
  | .erase,h =>
    match h .word with
    | none => Draw.idle .rewind
    | some _ => Draw.pureStep .erase (bankCmd .stay .stay .pop .stay)
  | .rewind,h =>
    match h .copy with
    | none => Draw.idle .done
    | some z => Draw.pureStep .rewind (bankCmd (.push z) (.push .mark) .stay .pop)
  | .done,_ => Draw.idle .done
where
  bankCmd (a b c d : Cmd Cell) : Slot → Cmd Cell
    | .index => a
    | .width => b
    | .word => c
    | .copy => d

theorem stopped : Draw.Stopped rule .done := fun _ => rfl
abbrev Run := Draw.Runs rule

theorem sample (bs : List Bool) (w : ℕ) (t : L) :
    Run .sample (bank (tally bs.length) (tally w) t []) .resize
      (bank [] (tally w) ((bits bs).reverse++t) []) bs (bs.length+1) := by
  induction bs generalizing t with
  | nil => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons b bs ih =>
    have h : Run .sample (bank (tally (bs.length+1)) (tally w) t []) .sample
        (bank (tally bs.length) (tally w) (.bit b::t) []) [b] 1 :=
      .one b rfl rfl (by intro i;cases i <;> rfl)
    simpa [bits,Nat.add_comm 1] using h.trans (ih (.bit b::t))

theorem erase (xs ys : L) :
    Run .erase (bank [] [] xs ys) .rewind (bank [] [] [] ys) [] (xs.length+1) := by
  induction xs with
  | nil => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons z xs ih =>
    have h : Run .erase (bank [] [] (z::xs) ys) .erase (bank [] [] xs ys) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    exact (h.trans ih).mono (by simp;omega)

theorem rewind (xs ys : L) (r : ℕ) :
    Run .rewind (bank xs (tally r) [] ys) .done
      (bank (ys.reverse++xs) (tally (r+ys.length)) [] []) [] (ys.length+1) := by
  induction ys generalizing xs r with
  | nil => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons z ys ih =>
    have h : Run .rewind (bank xs (tally r) [] (z::ys)) .rewind
        (bank (z::xs) (tally (r+1)) [] ys) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show r+(ys.length+1)=r+1+ys.length by omega]
    exact (h.trans (ih _ _)).mono (by omega)

open BitXHeap (encode value)
theorem resize (w : ℕ) (xs : List Bool) (ys : L) :
    Run .resize (bank [] (tally w) (bits xs) ys) .rewind
      (bank [] [] [] ((bits (encode w (value xs))).reverse++ys)) [] (w+xs.length+2) := by
  induction w generalizing xs ys with
  | zero =>
    have h : Run .resize (bank [] [] (bits xs) ys) .erase (bank [] [] (bits xs) ys) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    exact (h.trans (erase _ _)).mono (by simp [bits];omega)
  | succ w ih =>
    cases xs with
    | nil =>
      have h : Run .resize (bank [] (tally (w+1)) [] ys) .resize
          (bank [] (tally w) [] (.bit false::ys)) [] 1 :=
        .one false rfl rfl (by intro i;cases i <;> rfl)
      simpa [bits,encode,value,Nat.add_comm 1,Nat.add_assoc] using
        h.trans (ih [] _)
    | cons b xs =>
      have h : Run .resize (bank [] (tally (w+1)) (bits (b::xs)) ys) .resize
          (bank [] (tally w) (bits xs) (.bit b::ys)) [] 1 :=
        .one false rfl rfl (by intro i;cases i <;> rfl)
      have he : encode (w+1) (value (b::xs))=b::encode w (value xs) := by
        cases b <;> simp [encode,value]
        congr 1
        omega
      rw [he,show bits (b::encode w (value xs))=.bit b::bits (encode w (value xs)) from rfl,
        List.reverse_cons,List.append_assoc,List.singleton_append]
      exact (h.trans (ih xs _)).mono (by simp;omega)

theorem eval (b : KalaiExactCoin.Word j) :
    value (KalaiExactCoin.encode j b).reverse = KalaiExactCoin.value j b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨b,t⟩ := b
    cases b <;> simp only [KalaiExactCoin.encode,List.reverse_cons,BitXHeap.value_append,
      List.length_reverse,LiteralSparsePacket.encode_length,ih,KalaiExactCoin.value] <;>
      simp [value,Nat.add_comm]

def price (j w : ℕ) := 2*j+2*w+4
theorem run (w : ℕ) (b : KalaiExactCoin.Word j) :
    Run .sample (bank (tally j) (tally w) [] []) .done
      (bank (bits (low (KalaiExactCoin.value j b) w)) (tally w) [] [])
      (KalaiExactCoin.encode j b) (price j w) := by
  have a := sample (KalaiExactCoin.encode j b) w []
  have c := resize w (KalaiExactCoin.encode j b).reverse []
  have d := rewind [] (bits (encode w (KalaiExactCoin.value j b))).reverse 0
  rw [List.append_nil,LiteralSparsePacket.encode_length] at a
  rw [List.append_nil,eval,List.length_reverse,LiteralSparsePacket.encode_length,
    show bits (KalaiExactCoin.encode j b).reverse=(bits (KalaiExactCoin.encode j b)).reverse
      by simp [bits]] at c
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,
    show (bits (encode w (KalaiExactCoin.value j b))).length=w by simp [bits],Nat.zero_add] at d
  rw [Mod.Update.low_eq]
  have h := (a.trans c).trans d
  rw [List.append_nil,List.append_nil] at h
  exact h.mono (by unfold price;omega)

end BitTape.PreHit.Main.Mark
#print axioms BitTape.PreHit.Main.Mark.run
