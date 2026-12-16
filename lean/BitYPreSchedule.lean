module

public import BitYPreWidths
public import BitYUniform

@[expose] public section

/-! Compute the shared cutoff, stage count and packet count once before
descending into the reached preliminary cofactor tree. -/
namespace BitYPre

open BitXCode BitYFeasible BitYSeed
open GuardedCantorRecognition (cutoff cutoffBits)

def preSchedule (n : ℕ) : T :=
  let y := BitDirectJoinedPaidAttempt.cutoff n
  .pair (num y) (.pair (num (cutoff y)) (num (SmallPart.trials (cutoffBits y) n.size)))

theorem pre_schedule_fast : Fast num Nat.size preSchedule := by
  have n := BitYSeed.natural
  have y : Num num Nat.size BitDirectJoinedPaidAttempt.cutoff := (BitYSeed.top n).power
  have u : Num num Nat.size (fun s => cutoffBits (BitDirectJoinedPaidAttempt.cutoff s)) :=
    BitYSeed.root (y.size.mul y.size.size)
  have uBound : Bounded num Nat.size (fun s => cutoffBits (BitDirectJoinedPaidAttempt.cutoff s)) :=
    ⟨u,y.width.mono (fun _ => cutoffBits_le _)⟩
  have z : Num num Nat.size (fun s => cutoff (BitDirectJoinedPaidAttempt.cutoff s)) := uBound.power
  have exponent := (((Bounded.const 1001).mul uBound).add (.const 1000)).sub (.const 1)
  have exp := exponent.div (Num.const 1000)
  have T : Num num Nat.size (fun s => SmallPart.trials (cutoffBits (BitDirectJoinedPaidAttempt.cutoff s)) s.size) :=
    exp.power.mul n.size
  exact y.fast.pair (z.fast.pair T.fast)

end BitYPre
