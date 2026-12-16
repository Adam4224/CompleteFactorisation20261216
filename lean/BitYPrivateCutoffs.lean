module

public import BitYScale
public import BitYUniform
public import BitYPreRoot

@[expose] public section

/-! Compute both private screen cutoffs through the checked integer
schedule, with a common bit-width envelope for all five screens. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYFeasible BitYSeed BitYCost
open BitScreenArithmeticCutoffs (baseCutoff target)
open BitPrivateBandTest (tag)
open BitSeedSelection.IntegerSchedule (mainTop)

structure CutoffArgs where
  k : ℕ
  N : ℕ
  screen : Fin 5

def CutoffArgs.input (s : CutoffArgs) : T := .pair (num s.k) (.pair (num s.N) (num s.screen.val))
def CutoffArgs.width (s : CutoffArgs) : ℕ := s.k+s.N.size
def CutoffArgs.result (s : CutoffArgs) : T :=
  .pair (num (baseCutoff s.k s.N s.screen)) (.pair (num (target s.N s.screen)) (num s.N.size))

private theorem cutoff_k : Bounded CutoffArgs.input CutoffArgs.width CutoffArgs.k := by
  have b : Small CutoffArgs.width CutoffArgs.k := Small.scale.mono (fun _ => Nat.le_add_right _ _)
  exact ⟨Num.of_small b (Fast.input.left),b⟩

private theorem cutoff_N : Num CutoffArgs.input CutoffArgs.width CutoffArgs.N :=
  ⟨Small.scale.mono (fun _ => Nat.le_add_left _ _),Fast.input.right.left⟩

private theorem cutoff_screen : Bounded CutoffArgs.input CutoffArgs.width (fun s => s.screen.val) := by
  have b : Small CutoffArgs.width (fun s => s.screen.val) := (Small.const 4).mono (fun s => by have := s.screen.isLt; omega)
  exact ⟨Num.of_small b Fast.input.right.right,b⟩

theorem target_fast : Num CutoffArgs.input CutoffArgs.width (fun s => target s.N s.screen) := by
  let j := cutoff_screen.add (.const 1)
  simpa only [target,tag,pow_two] using (((j.mul j).mul (top cutoff_N)).div (.const 36)).power

theorem cutoff_fast : Num CutoffArgs.input CutoffArgs.width (fun s => baseCutoff s.k s.N s.screen) := by
  let base : Num CutoffArgs.input CutoffArgs.width (fun s => BitScreenArithmeticCutoffs.base s.k s.N) :=
    (betaCost cutoff_k cutoff_N).power
  exact (base.branch target_fast base target_fast).eq (fun s => (min_def _ _).symm)

theorem cutoff_pair_fast : Fast CutoffArgs.input CutoffArgs.width CutoffArgs.result :=
  cutoff_fast.fast.pair (target_fast.fast.pair cutoff_N.size.fast)

theorem cutoff_width :
    Small CutoffArgs.width (fun s => (baseCutoff s.k s.N s.screen).size+(target s.N s.screen).size+s.N.size.size) :=
  (cutoff_fast.width.add target_fast.width).add cutoff_N.size.width

end BitYPrivate
