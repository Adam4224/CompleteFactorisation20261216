module

public import BitPrepQuote

@[expose] public section

/-! Separating the page count from the local preparation prices.
Only the maximal address, row structure and key widths depend on the
archive in the two rates. -/
namespace BitPrepQuoteRate

open BitPrepQuote
open BitAuxiliaryNumberSchedule (mount)
open BitPublicPivotDebit (SourceForm)
open BitPublicPivotCursor (draws)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem fixed (c p : ℕ) : c ≤ c*(p+1)^2 :=
  Nat.le_mul_of_pos_right _ (by positivity)

private theorem join {x y a b p : ℕ} (hx : x ≤ a*(p+1)^2) (hy : y ≤ b*(p+1)^2) :
    x+y ≤ (a+b)*(p+1)^2 := (Nat.add_le_add hx hy).trans_eq (add_mul _ _ _).symm

private theorem factor {l p : ℕ} (h : l ≤ p) (n : ℕ) :
    l*n+1 ≤ (n+1)*(p+1) := by
  have e := Nat.mul_le_mul_left n h
  rw [mul_comm l]
  nlinarith

private theorem linear {l p : ℕ} (h : l ≤ p) (n a : ℕ) :
    a*(l*n+1) ≤ (a*(n+1))*(p+1)^2 := by
  rw [mul_assoc a (n+1)]
  exact Nat.mul_le_mul_left _ ((factor h n).trans
    (Nat.mul_le_mul_left _ (by nlinarith)))

private theorem square {l p : ℕ} (h : l ≤ p) (n a : ℕ) :
    a*(l*n+1)^2 ≤ (a*(n+1)^2)*(p+1)^2 := by
  rw [mul_assoc a ((n+1)^2),← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factor h n) 2)

private theorem sort {l p : ℕ} (h : l ≤ p) (n u : ℕ) :
    sortCap (l*n) u ≤ sortCap n u * (p+1)^2 := by
  unfold sortCap
  refine join (join ?_ (linear h n 4)) (join ?_ (fixed 5 p))
  · rw [mul_comm _ (2*u+2+32),mul_comm ((n+1)*(n+1)) (2*u+2+32),← sq,← sq (n+1)]
    exact square h n _
  · have p2 : l ≤ (p+1)^2 := h.trans (by nlinarith)
    exact (Nat.mul_le_mul_right (2*u+9) (Nat.mul_le_mul_right n p2)).trans_eq (by ring)

def slotsRate (k N : ℕ) (kept : List (ℕ × Records)) : ℕ :=
  let raw := BitPrivateInitializedSlot.raw k N
  rawCost k N raw + (8 + 32*(raw.size+indexWidth kept+1))

theorem slots_quadratic (k N : ℕ) (kept : List (ℕ × Records)) (pages : ℕ)
    (h : kept.length ≤ pages) :
    slotsCap k N kept ≤ slotsRate k N kept * (pages+1)^2 := by
  dsimp only [slotsCap,slotsRate]
  refine join (fixed _ pages) (join (fixed 8 pages) ?_)
  rw [mul_comm kept.length]
  exact Nat.mul_le_mul_left _ (h.trans (by nlinarith))

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m)
  (a : FieldSlot N.size → ProbeNumbers) (form : SourceForm D)

def rate (rows : Returned (LatePrivateCutoffs.raw k N)) : ℕ :=
  let S := mount k N
  let w := width D a form S
  let u := BitPublicDemandClock.keyWidth S.base (labels rows)
  let r := rowWidth rows
  scheduleBits k w + formBits (draws D).length m w S +
    (scanBits N.size u r + sortCap r (4*(N.size+1)*(u+1))) +
    ((S.tail.length+1)*frameBits w+8) + finishBits w r

theorem quadratic (rows : Returned (LatePrivateCutoffs.raw k N)) (pages : ℕ)
    (h : rows.length ≤ pages) :
    quoteCap D a form rows ≤ rate D a form rows * (pages+1)^2 := by
  dsimp only [quoteCap,rate,demandCap,volume,scanBits,finishBits]
  exact join (join (join (fixed _ pages) (join (linear h _ _) (sort h _ _)))
    (fixed _ pages)) (square h _ _)

end BitPrepQuoteRate
#print axioms BitPrepQuoteRate.quadratic
#print axioms BitPrepQuoteRate.slots_quadratic
