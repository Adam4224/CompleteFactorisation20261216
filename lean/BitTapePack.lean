module

public import BitTapeBlock
public import BitYBatchBase

@[expose] public section

/-! Finite concatenation of the tagged index and binary packet length.
The two source words are consumed. The private tape stores the low-first
contents reversed, including the terminal high bit. -/
namespace BitTape.Pack
open BitXHeap (Word encode encode_length)
open BitYBatch (tagged tagged_length packedWord pack_word size_pack)
abbrev L := List Cell

inductive Stack
  | index | budget | out
  deriving DecidableEq
instance : Fintype Stack :=
  ⟨{.index,.budget,.out},by intro i;cases i <;> simp⟩

inductive PC
  | scan | add (b : Bool) | copy | send | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.scan,.add false,.add true,.copy,.send,.done},by
    intro i; cases i with
    | add b => cases b <;> simp
    | _ => simp⟩

def setup (x y z : L) : Store Stack Cell
  | .index => x
  | .budget => y
  | .out => z

def st (x y z u : L) : Store (Stack ⊕ Unit) Cell := Sum.elim (setup x y z) (fun _ => u)
def cmd (x y z u : Cmd Cell) : Stack ⊕ Unit → Cmd Cell
  | .inl .index => x
  | .inl .budget => y
  | .inl .out => z
  | .inr _ => u

def rule : Rule (Stack ⊕ Unit) Cell PC
  | .scan,v =>
    match v (.inl .index) with
    | some (.bit b) => (.add b,cmd .pop .stay .stay (.push (.bit true)))
    | _ => (.copy,cmd .stay .stay .stay (.push (.bit false)))
  | .add b,_ => (.scan,cmd .stay .stay .stay (.push (.bit b)))
  | .copy,v =>
    match v (.inl .budget) with
    | some c => (.copy,cmd .stay .pop .stay (.push c))
    | none => (.send,cmd .stay .stay .stay (.push (.bit true)))
  | .send,v =>
    match v (.inr ()) with
    | some c => (.send,cmd .stay .stay (.push c) .pop)
    | none => (.done,fun _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

def block : Block Stack where
  Aux := Unit
  PC := PC
  rule := rule
  start := .scan
  done := .done
  stopped := fun _ => rfl
abbrev Run := Runs rule

theorem scan (x : Word) (y u : L) :
    Run .scan (st (bits x) y [] u)
      .copy (st [] y [] (.bit false::((bits (tagged x)).reverse++u))) (2*x.length+1) := by
  induction x generalizing u with
  | nil => exact .one rfl (by rintro (j|_) <;> first | rfl | cases j <;> rfl)
  | cons b x ih =>
    have h : Run .scan (st (bits (b::x)) y [] u)
        (.add b) (st (bits x) y [] (.bit true::u)) 1 :=
      .one rfl (by rintro (j|_) <;> first | rfl | cases j <;> rfl)
    have g : Run (.add b) (st (bits x) y [] (.bit true::u))
        .scan (st (bits x) y [] (.bit b::.bit true::u)) 1 :=
      .one rfl (by rintro (j|_) <;> first | rfl | cases j <;> rfl)
    simp only [bits,tagged,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    exact ((h.trans g).trans (ih (.bit b::.bit true::u))).mono (by omega)

theorem copy (y u : L) :
    Run .copy (st [] y [] u) .send (st [] [] [] (.bit true::(y.reverse++u))) (y.length+1) := by
  induction y generalizing u with
  | nil => exact .one rfl (by rintro (j|_) <;> first | rfl | cases j <;> rfl)
  | cons b y ih =>
    have h : Run .copy (st [] (b::y) [] u) .copy (st [] y [] (b::u)) 1 :=
      .one rfl (by rintro (j|_) <;> first | rfl | cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (b::u))).mono (by omega)

theorem send (z u : L) :
    Run .send (st [] [] z u) .done (st [] [] (u.reverse++z) []) (u.length+1) := by
  induction u generalizing z with
  | nil => exact .one rfl (by rintro (j|_) <;> rfl)
  | cons b u ih =>
    have h : Run .send (st [] [] z (b::u)) .send (st [] [] (b::z) u) 1 :=
      .one rfl (by rintro (j|_) <;> first | rfl | cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (b::z))).mono (by omega)

def input (k B : ℕ) := setup (bits (encode k.size k)) (bits (encode B.size B)) []
def result (k B : ℕ) := setup [] [] (bits (encode (BitYBatch.pack k B).size (BitYBatch.pack k B)))
def price (k B : ℕ) := 2*(BitYBatch.pack k B).size+1

theorem width (k B : ℕ) : (result k B .out).length = 2*k.size+B.size+2 := by
  simp [result,setup,bits,size_pack]

theorem price_eq (k B : ℕ) : price k B = 4*k.size+2*B.size+5 := by
  unfold price
  rw [size_pack]
  omega

theorem exec (k B : ℕ) : block.Exec (input k B) (result k B) (price k B) := by
  let x := encode k.size k
  let y := encode B.size B
  let u := bits (tagged x)
  have h := scan x (bits y) []
  have g := copy (bits y) (.bit false::(u.reverse++[]))
  have a := send [] (.bit true::((bits y).reverse++(.bit false::(u.reverse++[]))))
  have r := (h.trans g).trans a
  simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse,
    List.append_nil,List.append_assoc] at r
  change Run .scan (Block.fill Unit (input k B)) .done (Block.fill Unit (result k B)) _
  have si : Block.fill Unit (input k B)=st (bits x) (bits y) [] [] := by
    funext j; cases j <;> rfl
  have so : Block.fill Unit (result k B)=st [] [] (u++[.bit false]++bits y++[.bit true]) [] := by
    unfold result
    rw [pack_word]
    simp only [u,x,y,packedWord,bits,List.map_append,List.map_cons,List.map_nil]
    funext j; cases j <;> rfl
  rw [si,so,List.append_assoc,List.append_assoc]
  exact r.mono (by simp only [x,y,u,bits,tagged_length,List.length_cons,List.length_map,
    List.length_append,List.length_reverse,encode_length,price_eq];omega)

theorem paid (k B : ℕ) : block.Paid (input k B) (result k B) (2*price k B) := (exec k B).paid

end BitTape.Pack
#print axioms BitTape.Pack.paid
