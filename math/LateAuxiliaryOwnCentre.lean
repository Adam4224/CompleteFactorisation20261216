module

public import LateAuxiliaryPhysicalCentreL2

@[expose] public section

/-! Astra 6.2. The prospective label is a genuine singleton for a late
unmarked source, so the same guarded physical centre is averaged over
the actual field prime and offset draws. -/
noncomputable section
namespace LateAuxiliaryOwnCentre
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryPhysicalCentre LateAuxiliaryPhysicalCentreL2
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration (Mode)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 4900000
set_option maxRecDepth 14000

theorem singleton (M : ℕ) (F : ℕ→ℕ→ℝ) :
    avg 1 M (fun Q t=>F Q t.1)=originalMean M F := by
  have unfiltered (Q : ℕ) : labels 1 M Q=(offsets M) ×ˢ (univ : Finset (ZMod 1)) := by
    unfold labels
    apply filter_true_of_mem
    intro t _
    have eq : ((t.1:ZMod 1)-(Q:ZMod 1)*t.2)=1 := Subsingleton.elim _ _
    rw [eq]
    exact isUnit_one
  unfold avg originalMean
  simp only [unfiltered,sum_product,Nat.cast_one,mul_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,one_mul]

theorem squared (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,0<p → requests j r N 1 p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      originalMean (fieldHeight j N) (fun Q a=>gapSq 1 p Q a 0 o.ask)≤
        16*η^2+(2+4*η^2)*rationalError j N := by
  filter_upwards [LateAuxiliaryPhysicalCentreL2.prospective rh grh late row ω ω0 η ep] with N raw
  intro p pp req o
  have u := raw 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req o
  have funEq : (fun Q (t : ℕ×ZMod 1)=>gapSq 1 p Q t.1 t.2 o.ask)=
      fun Q t=>gapSq 1 p Q t.1 0 o.ask := by
    funext Q t
    rw [show t.2=0 from Subsingleton.elim _ _]
  rw [funEq] at u
  exact (singleton (fieldHeight j N) (fun Q a=>gapSq 1 p Q a 0 o.ask)) ▸ u

theorem tail (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀p : ℕ,0<p → requests j r N 1 p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      originalMean (fieldHeight j N) (fun Q a=>test 1 p Q a 0 o.ask)≤(D N)^(-7*B N) := by
  let η := min (reserve j/2) (1/16:ℝ)
  have ep : 0<η := lt_min (half_pos (LateAuxiliaryRows.reservePos j)) (by norm_num)
  filter_upwards [LateAuxiliaryPhysicalCentre.prospective rh grh late row ω ω0,
    LateAuxiliaryRates.expPrice 560000 0 η (by norm_num) (by norm_num) ep,
    FifthOwnRationalPopulation.scaleTop.eventually_ge_atTop 1,
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N raw price W1 H0
  intro p pp req o
  have u := raw 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req o
  have funEq : (fun Q (t : ℕ×ZMod 1)=>test 1 p Q t.1 t.2 o.ask)=
      fun Q t=>test 1 p Q t.1 0 o.ask := by
    funext Q t
    rw [show t.2=0 from Subsingleton.elim _ _]
  rw [funEq] at u
  rw [singleton (fieldHeight j N) (fun Q a=>test 1 p Q a 0 o.ask)] at u
  have wH : H N≤FifthOwnRationalPopulation.workScale N :=
    le_mul_of_one_le_left H0.le W1
  have r : rationalError j N≤14*exp (-η*H N) := by
    have a := mul_le_mul_of_nonneg_right (min_le_left (reserve j/2) (1/16:ℝ)) H0.le
    have b := mul_le_mul_of_nonneg_right (min_le_right (reserve j/2) (1/16:ℝ)) H0.le
    have u1 : exp (-(reserve j/2)*H N)≤exp (-η*H N) := exp_le_exp.mpr (by linarith only [a])
    have u2 : exp (-FifthOwnRationalPopulation.workScale N/16)≤exp (-η*H N) :=
      exp_le_exp.mpr (by linarith only [b,wH])
    have u3 : exp (-FifthOwnRationalPopulation.workScale N/4)≤exp (-η*H N) :=
      exp_le_exp.mpr (by linarith only [b,wH,H0])
    unfold rationalError
    linarith only [u1,u2,u3]
  have paid : 560000*exp (-η*H N)≤(D N)^(-7*B N) :=
    by simpa only [rpow_zero,mul_one] using price
  exact u.trans ((mul_le_mul_of_nonneg_left r (by norm_num)).trans (by linarith only [paid]))

end LateAuxiliaryOwnCentre
#print axioms LateAuxiliaryOwnCentre.squared
#print axioms LateAuxiliaryOwnCentre.tail
