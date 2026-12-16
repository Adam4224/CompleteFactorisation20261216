module

public import BitZMean

@[expose] public section

/-! Transfer the leading coefficient to the expected charge of the
recursive bit program. The comparison word can be extended arbitrarily.
Only a cofinal collection of indices is required for the estimate. -/
noncomputable section
namespace BitZRecursive
open Filter Real IntegerInputScales
open BitYFeasible
open BitZFrame (nodeFee)
open RecursiveDovetailPrice (weight weight_bits time)
open BitFactoringProgram (program)
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)
open FifthOwnRationalPopulation (timeTop)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def target : ℝ := (64/9:ℝ)^(1/3:ℝ)

def Prices (p : Program) := ∃ᶠ k : ℕ in atTop,
  BitScheduleLimsup.CompositePrice (BitZUnit.epoch p.batch) k (pivot k + 3*epsilon k)

variable {p : Program} {e : ℕ}

theorem reader_upper (prices : Prices p) (δ : ℝ) (pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (reader p N.size N).mean time ≤ exp ((target+δ)*H N) := by
  refine BitScheduleLimsup.uniform (BitZUnit.epoch p.batch) p.controller.power target ?_ δ pos
  intro η hp
  have small := PrintedScheduleCoefficient.eps_limit.eventually
    (gt_mem_nhds (by linarith : 0 < η/13))
  obtain ⟨j,paid,late,room⟩ := (prices.and_eventually ((eventually_ge_atTop (15:ℕ)).and small)).exists
  have cap := PrintedScheduleCoefficient.upper j (by omega)
  have ep := BitYCutoff.e_pos j
  unfold target
  exact ⟨j,by omega,_,by linarith only [cap.1,ep],by linarith only [cap.2,room],paid⟩

theorem outside (r e : ℕ) (δ : ℝ) (pos : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 1+((weight N * nodeFee r e N.size : ℕ):ℝ) ≤ exp (δ*H N) := by
  have a := (Small.const 2).mul (Small.scale (w:=@id ℕ))
  obtain ⟨k,hk⟩ := (Small.const 1).add (a.mul (BitZFrame.node_small r e))
  filter_upwards [LateInternalOverhead.polynomial δ 1 pos (by norm_num) (2*k),
    eventually_gt_atTop (0:ℕ)] with N h hn
  have posSize := Nat.size_pos.mpr hn
  have le : 1 + weight N * nodeFee r e N.size ≤ (N.size+1)^(2*k) := by
    rw [pow_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (weight_bits N hn.ne')) _).trans
      ((hk N.size).trans (Nat.pow_le_pow_left (by simp only [id]; nlinarith) _))
  rw [one_mul] at h
  apply le_trans _ h
  exact_mod_cast le

theorem eventual (h : Certified p e) (prices : Prices p) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ L ≥ need N, average p N L ≤ exp ((target+η)*H N) := by
  filter_upwards [reader_upper prices _ (half_pos pos),outside p.gate e _ (half_pos pos),
    timeTop.eventually_ge_atTop 0,eventually_gt_atTop (1:ℕ)] with N hr ho hp large
  intro L size
  let x := exp ((target+η/2)*H N)
  let y := ((weight N * nodeFee p.gate e N.size : ℕ):ℝ)
  have t : 0 ≤ target := by unfold target; positivity
  have ge : 1 ≤ x := one_le_exp (mul_nonneg (by positivity) hp)
  have nonneg : 0 ≤ y := Nat.cast_nonneg _
  calc
    average p N L ≤ x+y := (upper h large size).trans (add_le_add_left hr _)
    _ ≤ (1+y)*x := by nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr ge)]
    _ ≤ exp (η/2 * H N) * x := mul_le_mul_of_nonneg_right ho (zero_le_one.trans ge)
    _ = exp ((target+η)*H N) := by unfold x; rw [← exp_add]; ring_nf

theorem limit (h : Certified p e) (prices : Prices p) :
    limsup (fun N : ℕ => log (expected p N)/H N) atTop ≤ (64/9:ℝ)^(1/3:ℝ) := by
  have co : atTop.IsCoboundedUnder (·≤·) (fun N : ℕ => log (expected p N)/H N) := by
    apply isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ) (x:=(0:ℝ))
    filter_upwards [timeTop.eventually_ge_atTop 0] with N hp
    exact div_nonneg (Real.log_nonneg (lower _ _ _)) hp
  apply le_of_forall_pos_le_add
  intro η ep
  apply Filter.limsup_le_of_le co
  filter_upwards [eventual h prices η ep,timeTop.eventually_gt_atTop 0] with N price hp
  have u := Real.log_le_log (zero_lt_one.trans_le (lower p N (need N))) (price (need N) le_rfl)
  rw [Real.log_exp] at u
  exact (div_le_iff₀ hp).mpr u

end BitZRecursive

set_option linter.hashCommand false in
#print axioms BitZRecursive.limit
