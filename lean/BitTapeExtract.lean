module

public import BitTapeExtractMove

@[expose] public section

/-! Extract two numerals from register 4 and erase the working arena.
The transcript need not be blank. Input is retained without scanning it. -/
namespace BitTape.Extract
open BitXHeap (Valid Word encode)
open BitXHeap.Tree (Rep)
open BitXCode (num)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
variable {l N x y : ℕ} {t : MachineState l}

def keep : Stack → Bool
  | .input | .index | .data => true
  | _ => false

def result (input : Word) (x y : ℕ) : Store Stack Cell
  | .input => bits input
  | .index => bits (encode x.size x)
  | .data => bits (encode y.size y)
  | _ => []

def block := body.seq (Sweep.program keep)
def price (top a b transcript : ℕ) := (a+b+1)*(20*Arena.price top)+transcript

theorem storage (v : Valid t N) (o : Word) (i : Stack) (h : keep i=false) :
    (Arena.bank t o i).length ≤ Arena.price t.top+o.length := by
  unfold Arena.price
  cases i with
  | ptr j => simp only [Arena.bank,Arena.length_tally];nlinarith [v.ptr j]
  | bit j =>
    simp only [Arena.bank,Arena.length_tally]
    have a : 1 ≤ (t.top+2)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    cases t.bits j <;> simp <;> omega
  | mem f =>
    exact (Arena.bound v f).trans (by nlinarith)
  | top => simp only [Arena.bank,Arena.length_tally];nlinarith
  | emit => simp [Arena.bank,bits]
  | input | index | data => contradiction
  | _ => exact Nat.zero_le _

theorem price_bound (top a b n : ℕ) :
    2*bodyPrice top a b+(Arena.price top+n)+2 ≤ price top a b n := by
  have p : 100 ≤ Arena.price top := by
    have a : 1 ≤ (top+2)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold Arena.price
    omega
  unfold price bodyPrice wordPrice cost
  nlinarith [Nat.mul_le_mul_left a p,Nat.mul_le_mul_left b p]

theorem exec (v : Valid t N)
    (h : Rep t.mem t.top (.pair (num x) (num y)) (t.ptr 4)) (o : Word) :
    block.Exec (Arena.bank t o) (result t.input x y)
      (price t.top x.size y.size o.length) := by
  obtain ⟨d,_,a⟩ := both o v (xs:=encode x.size x) (ys:=encode y.size y) h
  rw [BitXHeap.encode_length,BitXHeap.encode_length] at a
  exact (a.sweep keep (storage v o) (by funext i;cases i <;> rfl)).mono (price_bound _ _ _ _)

theorem paid (v : Valid t N)
    (h : Rep t.mem t.top (.pair (num x) (num y)) (t.ptr 4)) (o : Word) :
    block.Paid (Arena.bank t o) (result t.input x y)
      (2*price t.top x.size y.size o.length) := (exec v h o).paid

end BitTape.Extract
#print axioms BitTape.Extract.paid
