module

public import BitTapeCompact

@[expose] public section

/-! Pad a canonical divisor word to the width supplied by the original
input. The width tape is consumed and the low-first order is restored. -/
namespace BitTape.PrePad
open BitTape.Compact (bin bin_len)
open BitXHeap (encode value)

def bank (x d : List Cell) : Store Bool Cell
  | false => x
  | true => d

abbrev Stack := Bool ⊕ Unit

def store (x d t : List Cell) : Store Stack Cell
  | .inl i => bank x d i
  | .inr _ => t

inductive PC where
  | scan | rewind | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.scan,.rewind,.done}
  complete i := by cases i <;> simp

def rule : Rule Stack Cell PC
  | .scan,v =>
    match v (.inl false) with
    | none => (.rewind, fun _ => .stay)
    | some _ => (.scan,fun
      | .inl _ => .pop
      | .inr _ => .push ((v (.inl true)).getD (.bit false)))
  | .rewind,v =>
    match v (.inr ()) with
    | none => (.done,fun _ => .stay)
    | some c => (.rewind,fun
      | .inl true => .push c
      | .inr _ => .pop
      | _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def pad (w : ℕ) (d : List Cell) : List Cell := d++List.replicate (w-d.length) (.bit false)

theorem scan (x d t : List Cell) (fit : d.length≤x.length) :
    Runs rule .scan (store x d t) .rewind (store [] [] ((pad x.length d).reverse++t)) (x.length+1) := by
  induction x generalizing d t with
  | nil =>
    have e : d=[] := List.length_eq_zero_iff.mp (by simpa using fit)
    subst d
    exact Runs.one rfl (fun i => by rcases i with i|i <;> cases i <;> rfl)
  | cons c x ih =>
    cases d with
    | nil =>
      have tick : Runs rule .scan (store (c :: x) [] t) .scan (store x [] (.bit false :: t)) 1 :=
        Runs.one rfl (fun i => by rcases i with i|i <;> cases i <;> rfl)
      have h := tick.trans (ih [] (.bit false :: t) (by simp))
      simpa [pad,List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using h
    | cons a d =>
      have tick : Runs rule .scan (store (c :: x) (a :: d) t) .scan (store x d (a :: t)) 1 :=
        Runs.one rfl (fun i => by rcases i with i|i <;> cases i <;> rfl)
      have h := tick.trans (ih d (a :: t) (by simpa using fit))
      simpa [pad,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using h

private theorem rewind (d t : List Cell) :
    Runs rule .rewind (store [] d t) .done (store [] (t.reverse++d) []) (t.length+1) := by
  induction t generalizing d with
  | nil => exact Runs.one rfl (fun _ => rfl)
  | cons a t ih =>
    have tick : Runs rule .rewind (store [] d (a :: t)) .rewind (store [] (a :: d) t) 1 :=
      Runs.one rfl (fun i => by rcases i with i|i <;> cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using tick.trans (ih (a :: d))

private theorem zero_value (n : ℕ) : value (List.replicate n false)=0 := by
  induction n <;> simp [List.replicate_succ,value, *]

theorem pad_encode {n d : ℕ} (fit : d.size≤n) : pad n (bin d)=bits (encode n d) := by
  let small := encode d.size d
  let wide := small++List.replicate (n-d.size) false
  have wLen : wide.length=n := by simp [wide,small]; omega
  have wVal : value wide=d := by
    change value (encode d.size d++List.replicate (n-d.size) false)=d
    rw [BitXHeap.value_append,zero_value,BitXHeap.value_encode (Nat.lt_size_self d)]
    simp
  have e := BitXHeap.encode_value wide
  rw [wLen,wVal] at e
  rw [e]
  simp [wide,small,pad,bin,bits,List.map_replicate]

theorem runs (x d : List Cell) (fit : d.length≤x.length) :
    Runs rule .scan (store x d []) .done (store [] (pad x.length d) []) (2*x.length+2) := by
  have h := scan x d [] fit
  rw [List.append_nil] at h
  have g := rewind [] (pad x.length d).reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have len : (pad x.length d).length=x.length := by simp [pad]; omega
  rw [len] at g
  exact (h.trans g).mono (by omega)

def block : Block Bool where
  Aux := Unit
  PC := PC
  rule := rule
  start := .scan
  done := .done
  stopped := stopped

private theorem fill (a b : List Cell) : Block.fill Unit (bank a b)=store a b [] := by
  funext i
  cases i <;> rfl

theorem exec {N d : ℕ} (h : d<N) :
    block.Exec (bank (bin N) (bin d)) (bank [] (bits (encode N.size d))) (5*N.size+10) := by
  have fit := Nat.size_le_size h.le
  have r := runs (bin N) (bin d) (by simpa only [bin_len] using fit)
  rw [bin_len,pad_encode fit] at r
  change Runs rule .scan (Block.fill Unit (bank (bin N) (bin d))) .done
    (Block.fill Unit (bank [] (bits (encode N.size d)))) _
  rw [fill,fill]
  exact r.mono (by omega)

end BitTape.PrePad
#print axioms BitTape.PrePad.exec
