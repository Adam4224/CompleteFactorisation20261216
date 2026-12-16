module

public import BitTapePrivateCaptureSlotEmitData

@[expose] public section

/-! Read the optional final divisor and success marker, and replace
the slot packet by the next one only for a continuing reply. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open BitYCost (Call Within)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open PrivateChronological (Row)
open BitYPrivate (rowTree pairCodeTree)
open BitTape.Compact (bin)
open BitYFeasible (Small)
open TreeIO (width tape state frame)
open Rational.Branch (choose_yes choose_no)
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option autoImplicit false
variable {N h b W : ℕ} {I : PairCode} {ctx x : T} {cap : Caps} {c : Counts} {L : Books}


def outcome (x : T) (d : ℕ) (success : Bool) :=
  Call resultCode (.pair x (num 0)) (.pair (num d) (num success.toNat)) 120

theorem none_outcome (z : T) : outcome (exhausted z) 0 false := by
  apply Call.body
  exact (Within.no Within.arg.left.left Within.literal).mono (by decide)

theorem rows_outcome (z : T) : outcome (depletedRows z) 0 true := by
  apply Call.body
  exact (Within.yes Within.arg.left.left (Within.no Within.arg.left.left.right Within.literal)).mono (by decide)

theorem direct_outcome (z : T) (d : ℕ) : outcome (discovered z d) d false := by
  apply Call.body
  exact (Within.yes Within.arg.left.left (Within.yes Within.arg.left.left.right
    (Within.no Within.arg.left.left.right.right
      (Within.mk Within.arg.left.right.left Within.literal)))).mono (by decide)

theorem ordinary_outcome {j : ℕ} (z payload : T) (low : 3≤j) (high : j≤6) :
    outcome (closed z (.tag j) payload) 0 false := by
  apply Call.body
  interval_cases j <;> exact (Within.yes Within.arg.left.left (Within.yes Within.arg.left.left.right
    (Within.yes Within.arg.left.left.right.right
      (Within.no Within.arg.left.left.snd.snd.snd.snd.snd.snd Within.literal)))).mono (by decide)

theorem later_outcome (z : T) (r : PrivateChronological.Row N) (d : ℕ) : outcome (reported z r d) d false := by
  apply Call.body
  exact (Within.yes Within.arg.left.left (Within.yes Within.arg.left.left.right
    (Within.yes Within.arg.left.left.right.right
      (Within.yes Within.arg.left.left.right.right.right.right.right.right
        (Within.mk Within.arg.left.right.left.right Within.literal))))).mono (by decide)

def update (W : ℕ) (x y : T) (active : Bool) :=
  Call updateCode x (.pair y (.bit active)) (30*W+150)

theorem early_update {j : ℕ} (z payload : T) (low : j≤2) :
    update W (closed z (.tag j) payload) .nil false := by
  apply Call.body
  interval_cases j <;> exact (Within.no Within.arg.left.snd.snd.snd Within.literal).mono (by omega)

theorem final_update {j : ℕ} (z payload : T) (low : 5≤j) (high : j≤7) :
    update W (closed z (.tag j) payload) .nil false := by
  apply Call.body
  interval_cases j <;> exact (Within.yes Within.arg.left.right.right.right
    (Within.yes Within.arg.left.right.right.right.right Within.literal)).mono (by omega)

theorem next_update (r : PrivateChronological.Row N) (keep : Option Records) (c' : Counts)
    (fit : width (advanced (model N ctx I cap (h+1) b c) r c' keep) ≤ W) :
    update W (advanced (model N ctx I cap (h+1) b c) r c' keep)
      (packet N I cap h (b+1) c') true ∧ width (packet N I cap h (b+1) c')≤10*W+20 := by
  let x := advanced (model N ctx I cap (h+1) b c) r c' keep
  have hb := Source.num_lower b
  have hh := Source.num_lower (h+1)
  simp only [advanced,closed,model,packet,TreeIO.pair_width] at fit
  constructor
  · apply Call.body
    have mem : Within .arg (frame updateCode.left x .nil) x 2 := Within.arg
    have p := mem.right.right.left
    have tick := BitYPre.pred_visit p.right.right.right.left
    have inc := BitYPre.succ_apply p.right.right.right.right.left
    have go := p.left.mk (p.right.left.mk (p.right.right.left.mk
      (tick.mk (inc.mk mem.right.left.right.left))))
    exact (mem.left.right.right.right.yes (mem.left.right.right.right.right.no
      (go.mk (Within.literal (y:=.bit true))))).mono (by omega)
  · have a := BitTape.Genus.width_num h
    have q := BitTape.Genus.width_num (b+1)
    have bh := BitYArithmetic.size_add b 1
    have eq : Nat.size 1=1 := rfl
    have lim := Nat.size_le_size (Nat.le_add_right h 1)
    simp only [packet,TreeIO.pair_width];omega

end BitTape.Private.Capture.Slot
#print axioms BitTape.Private.Capture.Slot.next_update
