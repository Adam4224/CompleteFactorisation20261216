module

public import BitGenusQuarticEstimates
public import BitGenusRealZetaBound
public import BitGenusRealRankOneRegulator
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Astra 6.2. Normalize the two ideal-series residues at the actual fields. -/
noncomputable section
namespace BitGenusResidueEndpoint

open Filter NumberField
open LPPActualClassNumber LPPActualPicard LPPTraceField LPPCMMajorOrder
open LPPWeilFieldModel LPPQuarticRealSubfield
open scoped Topology Polynomial

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

private def quarticFactor (D s : ℝ) : ℝ :=
  s*D^(s/2)*(2*Real.pi)^(-2*s)*Real.Gamma s^2

private def traceFactor (D s : ℝ) : ℝ :=
  s*D^(s/2)*Real.pi^(-s)*(Real.Gamma (s/2)/2)^2

private theorem gamma_cont {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun n =>
    ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hx).ne').continuousAt

private theorem quartic_cont {D : ℝ} (hD : 0 < D) :
    ContinuousAt (quarticFactor D) 1 := by
  have idc : ContinuousAt (fun x : ℝ => x) 1 := continuous_id.continuousAt
  have hpow : ContinuousAt (fun x : ℝ => D^(x/2)) 1 :=
    (Real.continuousAt_const_rpow hD.ne').comp (idc.div_const 2)
  have cp : 0 < 2*Real.pi := by positivity
  have hpi : ContinuousAt (fun x : ℝ => (2*Real.pi)^(-2*x)) 1 :=
    (Real.continuousAt_const_rpow cp.ne').comp (continuousAt_const.mul idc)
  exact (((idc.mul hpow).mul hpi).mul ((gamma_cont (by norm_num : (0:ℝ)<1)).pow 2))

private theorem trace_cont {D : ℝ} (hD : 0 < D) :
    ContinuousAt (traceFactor D) 1 := by
  have idc : ContinuousAt (fun x : ℝ => x) 1 := continuous_id.continuousAt
  have half := idc.div_const 2
  have hpow : ContinuousAt (fun x : ℝ => D^(x/2)) 1 :=
    (Real.continuousAt_const_rpow hD.ne').comp half
  have hpi : ContinuousAt (fun x : ℝ => Real.pi^(-x)) 1 :=
    (Real.continuousAt_const_rpow Real.pi_pos.ne').comp idc.neg
  have hg : ContinuousAt (fun x : ℝ => Real.Gamma (x/2)) 1 :=
    (gamma_cont (by norm_num : (0:ℝ)<(1:ℝ)/2)).comp_of_eq half rfl
  exact (((idc.mul hpow).mul hpi).mul ((hg.div_const 2).pow 2))

private theorem quartic_at_one {D : ℝ} :
    quarticFactor D 1 = Real.sqrt D / (2*Real.pi)^2 := by
  unfold quarticFactor
  rw [Real.Gamma_one, one_pow, mul_one, one_mul, Real.sqrt_eq_rpow,
    show (-2:ℝ)*1=-(2:ℝ) by norm_num, Real.rpow_neg (by positivity),
    show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast]
  rfl

private theorem trace_at_one {D : ℝ} :
    traceFactor D 1 = Real.sqrt D / 4 := by
  unfold traceFactor
  rw [Real.Gamma_one_half_eq, div_pow, Real.sq_sqrt Real.pi_pos.le, one_mul, Real.sqrt_eq_rpow,
    Real.rpow_neg Real.pi_pos.le, Real.rpow_one]
  field_simp [Real.pi_pos.ne']
  norm_num <;> ring

theorem quartic_limit (R : Regular p a b)
    (residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (QuarticField p a b) s)
      (𝓝[>] 1) (𝓝 (((2*Real.pi)^2 / Real.sqrt (fullDisc R)) *
        maximalInvariant (QuarticField p a b)))) :
    Tendsto (BitGenusQuarticEstimates.full R) (𝓝[>] 1)
      (𝓝 (maximalInvariant (QuarticField p a b))) := by
  let D : ℝ := fullDisc R
  have hd : 0 < D := by
    change 0 < (fullDisc R : ℝ)
    have d : 1 < fullDisc R := (LPPActualIndexData.actual R).deltaK_gt_one
    exact_mod_cast (Nat.zero_lt_of_lt d)
  have sf : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have cp : (2*Real.pi:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have lim := ((quartic_cont hd).tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (1:ℝ) ≤ 𝓝 1)).mul residue
  have form : (fun s : ℝ => quarticFactor D s *
      ((s-1)*BitGenusIdealZeta.value (QuarticField p a b) s)) =
      BitGenusQuarticEstimates.full R := by
    funext s
    unfold quarticFactor BitGenusQuarticEstimates.full BitGenusAnalyticTestValue.complete
    dsimp [D]
    ring
  rw [form, quartic_at_one] at lim
  have endpoint : Real.sqrt D/(2*Real.pi)^2 *
      ((2*Real.pi)^2/Real.sqrt D * maximalInvariant (QuarticField p a b)) =
      maximalInvariant (QuarticField p a b) := by
    field_simp [cp, sf]
  rw [← endpoint]
  exact lim

theorem trace_limit (R : Regular p a b)
    (residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (TraceOrder a b) s)
      (𝓝[>] 1) (𝓝 ((4 / Real.sqrt (realDisc a b R.regular)) *
        maximalInvariant (TraceOrder a b)))) :
    Tendsto (BitGenusRealZetaBound.traceComplete R) (𝓝[>] 1)
      (𝓝 (maximalInvariant (TraceOrder a b))) := by
  let D : ℝ := realDisc a b R.regular
  have hd : 0 < D := by
    change 0 < (realDisc a b R.regular : ℝ)
    have d : 1 < realDisc a b R.regular := (LPPActualIndexData.actual R).deltaReal_gt_one
    exact_mod_cast (Nat.zero_lt_of_lt d)
  have sf : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have lim := ((trace_cont hd).tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (1:ℝ) ≤ 𝓝 1)).mul residue
  have form : (fun s : ℝ => traceFactor D s *
      ((s-1)*BitGenusIdealZeta.value (TraceOrder a b) s)) =
      BitGenusRealZetaBound.traceComplete R := by
    funext s
    unfold traceFactor BitGenusRealZetaBound.traceComplete BitGenusRealZetaBound.complete
    dsimp [D]
    ring
  rw [form, trace_at_one] at lim
  have endpoint : Real.sqrt D/4 * (4/Real.sqrt D * maximalInvariant (TraceOrder a b)) =
      maximalInvariant (TraceOrder a b) := by
    field_simp [sf]
  rw [← endpoint]
  exact lim

theorem trace_invariant_pos (R : Regular p a b) :
    0 < maximalInvariant (TraceOrder a b) := by
  have hclass : 0 < classNumber (TraceOrder a b) := Fintype.card_pos
  have reg := BitGenusRealRankOneRegulator.regulator_pos (TraceOrder a b)
    (BitGenusRealCMPlaces.trace_rank R)
  exact div_pos (mul_pos (Nat.cast_pos.mpr hclass) reg)
    (Nat.cast_pos.mpr (Units.torsionOrder_pos (TraceOrder a b)))

theorem actual (R : Regular p a b)
    (full_residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (QuarticField p a b) s)
      (𝓝[>] 1) (𝓝 (((2*Real.pi)^2 / Real.sqrt (fullDisc R)) *
        maximalInvariant (QuarticField p a b))))
    (trace_residue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (TraceOrder a b) s)
      (𝓝[>] 1) (𝓝 ((4 / Real.sqrt (realDisc a b R.regular)) *
        maximalInvariant (TraceOrder a b)))) :
    Tendsto (fun s => BitGenusQuarticEstimates.full R s / BitGenusRealZetaBound.traceComplete R s)
      (𝓝[>] 1) (𝓝 (actualRatio R)) := by
  have lim := (quartic_limit R full_residue).div (trace_limit R trace_residue)
    (trace_invariant_pos R).ne'
  exact lim

end BitGenusResidueEndpoint

set_option linter.hashCommand false in
#print axioms BitGenusResidueEndpoint.actual
