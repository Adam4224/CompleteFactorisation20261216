module

public import BitYPublicRankPrice
public import BitYFlagWord

@[expose] public section

/-! The actual emitted paid prefix reader runs in polynomial time
in the strip's bit widths and its requested word length. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYSparseCode (idx)
open BitYPublic.Transaction (widthFee maxCost sizeFee unitFee)
open BitPrivateBudgetedRank (Strip width)
open BitSparsePacketReadClock (word word_slots)
open BitYFeasible (Small)
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000
noncomputable section

def prefixCost (s : Strip) := prefixTotal s (4+2+BitYFlagWord.cost (digits s))

theorem prefix_run (s : Strip) (e : T) (bits : List Bool) :
    ∃ y, Call (prefixClosure s e) (.bits bits)
        (.pair (num (BitAuxiliaryPaidTrial.prefixPay s (digits s) bits).1) y) (prefixCost s) ∧
      RRead (RF (2^digits s)) (BitAuxiliaryPaidTrial.prefixPay s (digits s) bits).2 y := by
  let env := T.pair (.bits bits) (prefixClosure s e)
  have run := BitYFlagWord.word_run (idx 1 (num (digits s)) (env:=env) rfl)
    (idx 0 (.bits bits) (env:=env) rfl)
  have eq : BitYFlagWord.result (digits s) bits =
      .pair (optionWord (digits s) (word (digits s) bits).1) (num (word (digits s) bits).2) := by
    unfold BitYFlagWord.result
    dsimp only
    cases (word (digits s) bits).1 <;> rfl
  rw [eq] at run
  exact prefix_parser s e bits _ run

def rankSize (s : Strip) := Floor.Strip.size s + digits s
theorem prefixCost_small : Small rankSize prefixCost := by
  let c := Small.const (w:=rankSize)
  have z : Small rankSize Floor.Strip.size :=
    Small.scale.mono (fun _ => Nat.le_add_right _ _)
  have d : Small rankSize digits := Small.scale.mono (fun _ => Nat.le_add_left _ _)
  have w := width_small (s:=id) z
  have reader := (d.add (c 1)).mul (((c 150).mul d.bits).add (c 1500))
  have x := (((c (4+2)).add reader).add (widthFee_small (s:=id) z)).add ((c 15).mul w.bits)
  have y := w.add (c 1)
  have mul := (y.pow 2).bits.mul (((c 64).mul d.bits).add (c 60))
  exact (((x.add (powFee_small y)).add mul).add ((c 30).mul d)).add (c 800)

end
end BitYFlagLaunch
#print axioms BitYFlagLaunch.prefix_run
#print axioms BitYFlagLaunch.prefixCost_small
