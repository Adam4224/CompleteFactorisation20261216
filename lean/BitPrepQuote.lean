module

public import BitPrepQuoteSlots
public import BitPrepQuoteDemand
public import BitPublicPivotDebit

@[expose] public section

/-! Numerical preparation of the public pivot reserve. Setup and quotation
work are debited separately from the amount reserved for the cursor.
A width scan is over the initialized resident coefficients and bad integers.
No oracle or private row is re-evaluated to obtain these words. -/
namespace BitPrepQuote
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidMounted (frameAllowance childAllowance sourceAllowance)
open BitPublicPivotDebit (SourceForm localWidth unitFee reserveQuote pivotCost needed)
open BitPublicPivotCursor (draws memo memo_value)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open NativePhysicalPrepared (Returned)
set_option maxHeartbeats 8500000
set_option maxRecDepth 24000

/-- Per-frame bit allowance. It covers the two report allowances, the strip
count and rank prices, their sizes, and the multiplications and additions
in frameAllowance. The binary height of a fixed power or shift is bounded
by a constant times the operand width. The accumulated child quote grows
by one frame's bit width per step. Use schoolbook costs on squared widths. -/
def frameBits (w : ℕ) := 1048576*(w+1)^8

def children (fee N w : ℕ) (S : Schedule) : List Frame → ℕ × ℕ
  | [] => (0,8)
  | R::rs =>
    let sub := children fee N w S rs
    let own := BitAuxiliaryQuotation.quote fee N S R
    (fee+sub.1+frameAllowance fee N S own (fee+sub.1),frameBits w+sub.2)

theorem children_value (fee N w : ℕ) (S : Schedule) (rs : List Frame) :
    (children fee N w S rs).1 =
      childAllowance fee N S (BitAuxiliaryQuotation.quote fee N S) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [children,childAllowance,ih]

theorem children_work (fee N w : ℕ) (S : Schedule) (rs : List Frame) :
    (children fee N w S rs).2 = rs.length*frameBits w + 8 := by
  induction rs with
  | nil => simp [children]
  | cons r rs ih => simp only [children,List.length_cons,ih,Nat.succ_mul]; omega

def source (fee N w : ℕ) (S : Schedule) : ℕ × ℕ :=
  let sub := children fee N w S S.tail
  let own := BitAuxiliaryQuotation.quote fee N S S.first
  (fee+frameAllowance fee N S own (fee+sub.1),frameBits w+sub.2)

theorem source_value (fee N w : ℕ) (S : Schedule) :
    (source fee N w S).1 = sourceAllowance fee N S (BitAuxiliaryQuotation.quote fee N S) := by
  simp only [source,children_value,sourceAllowance]

theorem source_work (fee N w : ℕ) (S : Schedule) :
    (source fee N w S).2 = (S.tail.length+1)*frameBits w + 8 := by
  simp only [source,children_work,Nat.succ_mul]
  omega

/-- Schedule setup is independent of the retained rows. The rational
recursion rounds back to the dyadic grid at every step and has at most
(k+1)^2 steps. Include binary searches for the digit, degrees and height,
and formation of the rounded powers of two in all mounted frames. -/
def scheduleBits (k w : ℕ) := ((k+1)^2+1) * 16777216*(w+1)^10

/-- Traverse the auxiliary address table and the form coefficients, scan
the frame widths and construct the unit fee. The final exponentiation
is allowed one multiplication per frame, plus the fixed setup powers. -/
def formBits (drawCount m w : ℕ) (S : Schedule) :=
  128*(drawCount+1)*(m+3)*(w+1)^3 + (S.tail.length+32)*frameBits w

/-- The final multiplication uses both the local numerical width and the
number of demands. The latter is kept out of all frame and setup costs. -/
def finishBits (w count : ℕ) := 1024*(w+1)^4*(count+1)^2

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m)
  (a : FieldSlot N.size → ProbeNumbers) (form : SourceForm D)

def width (S : Schedule) : ℕ :=
  k + localWidth D a S form + (draws D).length + NativeLiteralPrimeTest.constant.size + 32

def quote (rows : Returned (LatePrivateCutoffs.raw k N)) : ℕ × ℕ :=
  let S := mount k N
  let w := width D a form S
  let fee := unitFee D a S form
  let ps := demand N.size S.base rows
  let src := source fee N w S
  let count := ps.1.length
  (count*(fee+(draws D).length*(fee+src.1)),
    scheduleBits k w + formBits (draws D).length m w S + ps.2 + src.2 + finishBits w count)

def quoteCap (rows : Returned (LatePrivateCutoffs.raw k N)) : ℕ :=
  let S := mount k N
  let w := width D a form S
  scheduleBits k w + formBits (draws D).length m w S + demandCap N.size S.base rows +
    ((S.tail.length+1)*frameBits w+8) + finishBits w (volume rows)

theorem quote_value (rows : Returned (LatePrivateCutoffs.raw k N)) :
    (quote D a form rows).1 = reserveQuote D a form rows := by
  simp only [quote,reserveQuote,pivotCost,needed,memo_value,source_value,demand,labels,rowLabels]

theorem quote_bound (rows : Returned (LatePrivateCutoffs.raw k N)) :
    (quote D a form rows).2 ≤ quoteCap D a form rows := by
  dsimp only [quote,quoteCap]
  rw [source_work]
  refine Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_left (demand_bound _ _ rows) _) _) ?_
  unfold finishBits
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    ((demand_length _ _ rows).trans (cells_le rows)) _) _)

end BitPrepQuote
#print axioms BitPrepQuote.quote_value
#print axioms BitPrepQuote.quote_bound
