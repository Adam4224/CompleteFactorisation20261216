module

public import BitYPreTrial

@[expose] public section

/-! A packet pays polynomial binary work per reached candidate. The
factor linear in the number of candidates remains explicit. -/
namespace BitYPre

open BitYFeasible BitYArithmetic

variable {S : Type} {w a n : S → ℕ}

theorem pow_step_small (ha : Small w a) : Small w (fun s => powStepCost (a s)) :=
  ((Small.const 2).mul (ha.mul (((Small.const 64).mul ha).add (.const 60)))).add (.const 77)

theorem root_fee_small (ha : Small w a) : Small w (fun s => BitYMetadata.rootFee (a s)) :=
  (ha.add (.const 1)).mul ((((ha.add (.const 3)).mul (((Small.const 160).mul ha).add (.const 300))).add
    ((Small.const 100).mul ha)).add (.const 200))

theorem scalar_small_fee (ha : Small w a) : Small w (fun s => scalarCost (a s)) := by
  have u := (Small.const 2).mul ha
  have v := u.add (.const 6)
  exact ((((Small.const 2).mul (pow_step_small (u.add (.const 1)))).add (root_fee_small v)).add
    (v.mul (pow_step_small v))).add (((Small.const 700).mul ha).add (.const 1000)) |>.mono (fun _ => by unfold scalarCost; omega)

theorem curve_small_fee (ha : Small w (fun s => (n s).size)) : Small w (fun s => curveAddPrice (n s)) :=
  ((ha.add (.const 2)).pow (BitYSeed.exp genus_add_fast)).add (.const 310)

theorem identity_small_fee (ha : Small w (fun s => (n s).size)) :
    Small w (fun s => identityCost (n s) 8) := by
  have fit := (((Small.const 159).mul ha).add (.const 192)).add (.const 68)
  refine fit.mono (fun s => ?_)
  have p := divCost_le (m := 1) (d := n s) (w := 1) (v := (n s).size) (by decide) le_rfl
  unfold identityCost
  omega

theorem stage_small_fee (hn : Small w (fun s => (n s).size)) (ha : Small w (fun s => (a s).size)) :
    Small w (fun s => genusStageFee (n s) (a s)) := by
  have prime := (Small.const (1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1))).mul
    ((ha.add (.const 1)).pow 8)
  have loop := (((Small.const 2).mul hn).add (.const 6)).mul
    (((Small.const 2).mul ((curve_small_fee hn).add (.const 1))).add (.const 85))
  exact ((((prime.add (scalar_small_fee hn)).add (.const 8)).add (identity_small_fee hn)).add loop).add (.const 416)

theorem report_small_fee (hn : Small w (fun s => (n s).size)) : Small w (fun s => reportCost (n s)) :=
  ((hn.mul (((Small.const 159).mul hn).add (.const 192))).add ((Small.const 38).mul hn)).add (.const 300)

theorem trialCap_bound : ∃ m : ℕ, ∀ n z : ℕ, trialCap n z ≤ (z+2)*(n.size+z.size+2)^m := by
  let w := fun s : ℕ × ℕ => s.1.size+s.2.size
  have hn : Small w (fun s => s.1.size) := Small.scale.mono (fun s => by unfold w; omega)
  have hz : Small w (fun s => s.2.size) := Small.scale.mono (fun s => by unfold w; omega)
  have hq : Small w (fun s => (s.2+1).size) := (hz.add (.const 2)).mono (fun s => by
    have h := size_add s.2 1
    rw [Nat.size_one] at h
    omega)
  let cpu := fun s : ℕ × ℕ => scanRound (genusStageFee s.1 (s.2+1)) (s.2+1)
  let boot := fun s : ℕ × ℕ => (s.1.size+2)^BitYSeed.exp setup_fast+reportCost s.1+15*s.2.size+305*s.1.size+900
  have c : Small w cpu := ((stage_small_fee hn hq).add ((Small.const 30).mul hq)).add (.const 80)
  have b : Small w boot := (((((hn.add (.const 2)).pow (BitYSeed.exp setup_fast)).add (report_small_fee hn)).add
    ((Small.const 15).mul hz)).add ((Small.const 305).mul hn)).add (.const 900)
  obtain ⟨m,h⟩ := c.add b
  refine ⟨m,fun n z => ?_⟩
  have fit : cpu (n,z)+boot (n,z)≤(n.size+z.size+2)^m := h (n,z)
  have hoist : (z+1)*cpu (n,z)+boot (n,z) ≤ (z+2)*(cpu (n,z)+boot (n,z)) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by
      simpa only [one_mul] using Nat.mul_le_mul_right (boot (n,z)) (show 1≤z+2 by omega))
  have eq : trialCap n z=(z+1)*cpu (n,z)+boot (n,z) := by dsimp [trialCap,cpu,boot]; omega
  rw [eq]
  exact hoist.trans (Nat.mul_le_mul_left _ fit)

end BitYPre
