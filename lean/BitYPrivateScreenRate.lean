module

public import BitYPrivateVisitReserve
public import BitPrivateInitializedSlot
public import BitScreenPrice

@[expose] public section

/-! Convert the per-screen evaluator prices to the already separated
five-screen asymptotic budget on the actual initialization caps. -/
noncomputable section
namespace BitYPrivate

open Filter Real IntegerInputScales
open BitScreenArithmeticCutoffs (baseCutoff target)
open MainPrivateScreenScan (zeroCounts)
open scoped BigOperators

def gateFee (d k N : ℕ) (i : Fin 5) : ℕ :=
  (k+N.size+2)^d*(LateInternalGatePrices.genus (baseCutoff k N i)+LateInternalGatePrices.elliptic (target N i)+1)

theorem gateFee_le (d k N : ℕ) (i : Fin 5) (pos : 0<N) :
    (gateFee d k N i:ℝ)≤(2*((k:ℝ)+2)^d)*((N.size:ℝ)+1)^d*BitScreenPrice.stages k N i := by
  have scale : (k:ℝ)+(N.size:ℝ)+2≤((k:ℝ)+2)*((N.size:ℝ)+1) := by
    have v : (0:ℝ)≤((k:ℝ)+1)*(N.size:ℝ) := by positivity
    nlinarith only [v]
  have widened := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)+(N.size:ℝ)+2) scale d
  let u := (LateInternalGatePrices.genus (LatePrivateCutoffs.baseCutoff k N i):ℝ)
  let v := (LateInternalGatePrices.elliptic (MainPrivateScreenReports.cutoff N i):ℝ)
  have q : 1≤u := by
    unfold u
    exact_mod_cast (show 1≤LateInternalGatePrices.genus (LatePrivateCutoffs.baseCutoff k N i) from Nat.pow_pos (by decide))
  have r : 0≤v := by unfold v; positivity
  have range : u+v+1≤2*(u+v) := by linarith only [q,r]
  unfold gateFee
  rw [BitScreenArithmeticCutoffs.base_cutoff_eq k pos i,BitScreenArithmeticCutoffs.target_eq pos i]
  push_cast
  change ((k:ℝ)+(N.size:ℝ)+2)^d*(u+v+1)≤(2*((k:ℝ)+2)^d)*((N.size:ℝ)+1)^d*(u+v)
  calc
    _ ≤ (((k:ℝ)+2)*((N.size:ℝ)+1))^d*(2*(u+v)) := mul_le_mul widened range (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem gate_reserve_eventually {k : ℕ} (late : 15≤k) (d : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ columns : ℕ,∀ visited : Fin 5→ℕ, (∀ i,visited i≤(BitPrivateInitializedSlot.caps k N columns).visits i) →
      ((∑ i : Fin 5,visited i*gateFee d k N i : ℕ):ℝ)≤
        exp ((PrintedScheduleCoefficient.pivot k-1/2000)*H N) := by
  let C := 2*((k:ℝ)+2)^d
  filter_upwards [BitScreenPrice.aggregate late C (by unfold C; positivity) d,
    eventually_gt_atTop (0:ℕ)] with N law pos
  intro columns visited fits
  have allowed : ∀ i, visited i≤(LatePrivateCutoffs.caps k N columns).visits i := by
    simpa only [BitPrivateInitializedSlot.caps_eq pos k columns] using fits
  push_cast
  calc
    _ ≤ ∑ i : Fin 5,(visited i:ℝ)*(C*((N.size:ℝ)+1)^d*BitScreenPrice.stages k N i) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (gateFee_le d k N i pos) (by positivity))
    _ = C*((N.size:ℝ)+1)^d*(∑ i : Fin 5,(visited i:ℝ)*BitScreenPrice.stages k N i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := law columns visited allowed

theorem initial_gate_reserve_eventually {k : ℕ} (late : 15≤k) (d : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ columns : ℕ, let caps := BitPrivateInitializedSlot.caps k N columns
      (BitPrivateScreenEpoch.reserve caps zeroCounts (gateFee d k N):ℝ)≤
        exp ((PrintedScheduleCoefficient.pivot k-1/2000)*H N) := by
  filter_upwards [gate_reserve_eventually late d] with N h
  intro columns
  simp only [BitPrivateScreenEpoch.reserve,zeroCounts,Nat.sub_zero]
  exact h columns _ (fun _ => le_rfl)

end BitYPrivate
