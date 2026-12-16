module

public import BitTapeOrderFieldFold
public import BitTapeOrderFieldInit

@[expose] public section

/-! One actual proposal on its selected and expanded sequence of
point pairs. The output is tagged for early exit from an itinerary. -/
namespace BitTape.Order.Field
open LiteralPublicOrder (Word initial)
open LiteralPhysicalFieldData (atomWord copies)
open BitPublicOrderClock BitPublicBackendClock BitPublicModularClock
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put call call_run store tick lit literal tick_run cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
open BitTape.Order.Evaluate (enc)
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {N : ℕ}

open NativeMixedLedger (Archive Family FieldSlot)
open BitArchiveProductCost (mass)

def save (i : Slot) := decide (i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7)
def block := ((init.seq scan).seq answer).seq (Sweep.program save)

def charge (N d r : ℕ) := 2*(100*r+3+Answer.price N d r)+0+2

def setup (A : ℕ) (l : Word) (a : ℤ) :=
  256*(A+1)*(l.length+1)^4*((mass l).size+width a+1)^2

theorem setup_cost (A : ℕ) (l : Word) (a : ℤ) : initPrice l a ≤ setup A l a := by
  have w := Derivative.word_bound l _ le_rfl
  apply (init_le l a).trans
  unfold setup
  ring_nf at w ⊢
  omega

theorem charge_bound (N d i b f r : ℕ) (h : b+f+i≤r) :
    2*(i+1+60*b+1+Answer.price N d f)+0+2 ≤ charge N d r := by
  have m := Nat.mul_le_mul_left (Answer.weight d) (show f≤r by omega)
  unfold charge Answer.price Answer.fee
  omega

theorem exec_bound [NeZero N] (A : ℕ) (l : Word) (a : ℤ) (m : ZMod N) (xs : List Atom)
    (big : 1<N) (pos : 0<l.length) (r : ℕ)
    (h : (productsRun A l a xs).2+
      (answerRun A l (productsRun A l a xs).1.1 (productsRun A l a xs).1.2 m).2+setup A l a≤r) :
    block.Exec (input l a m xs)
      (output l a m (answerRun A l (productsRun A l a xs).1.1 (productsRun A l a xs).1.2 m).1)
      (charge N l.length r) := by
  let pr := productsRun A l a xs
  have a₁ := init_exec l a m xs pos
  have a₂ := scan_exec A l a m xs (initial l.length 1) (initial l.length 1) pos
    (LiteralPublicOrder.initial_length _ _) (LiteralPublicOrder.initial_length _ _)
  have a₃ := answer_exec A l a m pr.1.1 pr.1.2 big pos (products_len A l a xs pos)
  have t := (a₁.seq a₂).seq a₃
  apply Block.Exec.mono (t.sweep (b:=0) save ?_ ?_)
  · apply charge_bound
    exact (Nat.add_le_add_left (setup_cost A l a) _).trans h
  · intro i e;fin_cases i <;> first | exact absurd e (by decide) | exact le_rfl
  · funext i;fin_cases i <;> rfl

variable {raw k : ℕ}

def point (F : Family N k) (j : FieldSlot k) := ((F.proposal j).A:ZMod N)*(F.proposal j).m
def low (F : Family N k) (j : FieldSlot k) := LiteralPhysicalFieldData.low (F.proposal j)

def source (ar : Archive raw k) (F : Family N k) (ids : List ar.Row) (j : FieldSlot k) :=
  input (low F j) (F.proposal j).A (point F j) (copies (ids.flatMap (ar.fieldRecord j)))

theorem exec [NeZero N] (A : ℕ) (ar : Archive raw k) (F : Family N k)
    (ids : List ar.Row) (j : FieldSlot k) (big : 1<N) :
    block.Exec (source ar F ids j)
      (output (low F j) (F.proposal j).A (point F j) (fieldRun A ar F ids j).1)
      (charge N (low F j).length (fieldRun A ar F ids j).2) := by
  have pos : 0<(low F j).length := by rw [low,LiteralPhysicalFieldData.width];omega
  apply exec_bound A (low F j) (F.proposal j).A (point F j)
    (copies (ids.flatMap (ar.fieldRecord j))) big pos
  simp only [fieldRun,productsOn,low,productsRun,folds,factors,one,setup,point]
  omega

theorem paid [NeZero N] (A : ℕ) (ar : Archive raw k) (F : Family N k)
    (ids : List ar.Row) (j : FieldSlot k) (big : 1<N) :
    block.Paid (source ar F ids j)
      (output (low F j) (F.proposal j).A (point F j) (LiteralArchiveSquare.fieldRows ar F ids j))
      (2*charge N (low F j).length (fieldRun A ar F ids j).2) := by
  rw [←field_value A (NeZero.pos N)]
  exact (exec A ar F ids j big).paid

end BitTape.Order.Field
#print axioms BitTape.Order.Field.paid
