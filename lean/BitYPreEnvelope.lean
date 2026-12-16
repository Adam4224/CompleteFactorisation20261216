module

public import BitYPreWalk
public import BitYPreWidths

@[expose] public section

/-! The prices of reached tree nodes, ordered range candidates, and
fair packet digits fit the two preliminary quantities that are repriced. -/
namespace BitYPre

open GuardedCantorRecognition (cutoff cutoffBits)
open PrintedSmallFactorPreliminary (wordBits stageUnits trials)

theorem trials_pos {N : ℕ} (pos : 0 < N) : 0 < trials N := by
  unfold trials SmallPart.trials PrintedSmallFactorPreliminary.confidence
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.size_pos.mpr pos)

theorem stage_node_envelope {N : ℕ} (pos : 0 < N) :
    let z := cutoff (BitDirectJoinedPaidAttempt.cutoff N)
    (2*N.size+1)*((z+1)+trials N*(z+4)) ≤ 14*stageUnits N := by
  dsimp only
  let z := cutoff (BitDirectJoinedPaidAttempt.cutoff N)
  let b := N.size
  let T := trials N
  have zp : 1 ≤ z := Nat.pow_pos (by decide)
  have bp : 1 ≤ b := Nat.size_pos.mpr pos
  have tp : 1 ≤ T := trials_pos pos
  have prepare : z+1 ≤ z*T*2 := calc
    _ ≤ z*2 := by omega
    _ ≤ z*T*2 := Nat.mul_le_mul_right 2 (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left z tp)
  have inspect : T*(z+4) ≤ z*T*5 := calc
    _ ≤ T*(z*5) := Nat.mul_le_mul_left T (by omega)
    _ = z*T*5 := by ring
  have each : (z+1)+T*(z+4) ≤ z*T*7 := (Nat.add_le_add prepare inspect).trans_eq (by ring)
  have nodes : 2*b+1 ≤ 2*(2*b) := by omega
  have out := Nat.mul_le_mul nodes each
  have scale : stageUnits N = 2*b*(z*T) := by
    unfold stageUnits
    dsimp only [z,cutoff]
    rw [BitDirectJoinedPaidAttempt.cutoff_eq pos]
  rw [scale]
  exact out.trans_eq (by ring)

theorem packet_read_envelope {N : ℕ} (pos : 0 < N) :
    (2*N.size+1)*trials N*(8*N.size) ≤ 2*wordBits N := by
  have bp := Nat.size_pos.mpr pos
  rw [PrintedSmallFactorPreliminary.word_length]
  calc
    _ ≤ (4*N.size)*trials N*(8*N.size) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem reached_stage_envelope (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N : ℕ} (pos : 0 < N) (w : List Bool) :
    let y := BitDirectJoinedPaidAttempt.cutoff N
    let z := cutoff y
    let entered := reachedNodes rh grh BitCantorBudgetedTrial.execute y N.size N N pos w
    entered*((z+1)+trials N*(z+4)) ≤ 14*stageUnits N ∧
      entered*trials N*(8*N.size) ≤ 2*wordBits N := by
  let y := BitDirectJoinedPaidAttempt.cutoff N
  have nodes := (reachedNodes_le rh grh BitCantorBudgetedTrial.execute y N.size N N pos w).trans (potential_size N)
  exact ⟨(Nat.mul_le_mul_right _ nodes).trans (stage_node_envelope pos),
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nodes)).trans (packet_read_envelope pos)⟩

end BitYPre
