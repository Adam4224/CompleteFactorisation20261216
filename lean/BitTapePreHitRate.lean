module

public import BitTapePreHitPrefix
public import BitYPreEnvelope
public import BitYPreRate
public import BitYFeasible

@[expose] public section

/-! Charge the whole first panel, including preparation and an
arbitrary fixed polynomial per packet and stage, to the same quota
used by the physical transfer theorem. -/
namespace BitTape.PreHit
open Filter BitYFeasible
open PrintedSmallFactorPreliminary (stageUnits)
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 14000
variable {N k : ℕ}

theorem z_small : Small Nat.size (fun N=>(z N).size) := by
  have b : Small Nat.size Nat.size := Small.scale
  refine (b.add (Small.const ((z 0).size+1))).mono ?_
  intro N
  by_cases p : N=0
  · subst N;omega
  have h : (z N).size ≤ N.size+1 := BitYPre.stage_width (Nat.pos_of_ne_zero p)
  omega

theorem trials_small : Small Nat.size (fun N=>(trials N).size) := by
  have b : Small Nat.size Nat.size := Small.scale
  refine (((Small.const 3).mul b).add (Small.const ((trials 0).size+1))).mono ?_
  intro N
  by_cases p : N=0
  · subst N;omega
  have h : (trials N).size ≤ 3*N.size+1 := BitYPre.preliminary_trial_width (Nat.pos_of_ne_zero p)
  omega

theorem panel_small : Small Nat.size (fun N=>(panel N).size) := by
  have b : Small Nat.size Nat.size := Small.scale
  exact (trials_small.add (((Small.const 8).mul b).bits)).mono fun N=>BitYArithmetic.size_mul _ _

theorem scale (pos : 0<N) : (trials N+1)*(z N+2) ≤ 28*stageUnits N := by
  have h := BitYPre.stage_node_envelope pos
  change (2*N.size+1)*((z N+1)+PrintedSmallFactorPreliminary.trials N*(z N+4))≤_ at h
  rw [←trials_eq pos] at h
  have le := Nat.le_mul_of_pos_left ((z N+1)+trials N*(z N+4)) (Nat.succ_pos (2*N.size))
  have trim := le.trans h
  have rise := Nat.mul_le_mul_left (trials N) (show z N+2 ≤ z N+4 by omega)
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem budget (late : 15≤k) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, (trials N+1)*(z N+2)*(N.size+2)^d ≤ BitYCutoff.f k N := by
  filter_upwards [eventually_gt_atTop (0:ℕ),BitYPre.preliminary_scale late,
    BitYRate.slack late (28*2^d) d, BitYCutoff.batch_fits late 1 0] with N pos h g f
  have cap : stageUnits N ≤ 1+BitYRate.h k N := by omega
  have w := Nat.pow_le_pow_left (show N.size+2≤2*(1+N.size) by omega) d
  rw [Nat.mul_pow] at w
  calc
    _ ≤ 28*(1+BitYRate.h k N)*(2^d*(1+N.size)^d) :=
      Nat.mul_le_mul ((scale pos).trans (Nat.mul_le_mul_left _ cap)) w
    _ = 28*2^d*(1+N.size)^d*(1+BitYRate.h k N) := by ring
    _ ≤ BitYCutoff.g k N := by omega
    _ ≤ BitYCutoff.f k N := by rw [pow_zero,Nat.one_mul,Nat.one_mul] at f;omega

theorem cost (late : 15≤k) {p : ℕ→ℕ} (poly : Small Nat.size p) :
    ∀ᶠ N : ℕ in atTop,(trials N+1)*(z N+2)*p N ≤ BitYCutoff.f k N := by
  obtain ⟨d,h⟩ := poly
  filter_upwards [budget late d] with N b
  exact (Nat.mul_le_mul_left _ (h N)).trans b

end BitTape.PreHit
#print axioms BitTape.PreHit.budget
#print axioms BitTape.PreHit.cost
#print axioms BitTape.PreHit.panel_small
