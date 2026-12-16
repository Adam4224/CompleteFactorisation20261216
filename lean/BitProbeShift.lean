module

public import BitProbePerron
public import PrincipalStrip

@[expose] public section

/-! Moving a pole-cleared Dedekind logarithmic derivative through a fixed strip. -/
noncomputable section
namespace BitProbeShift
open Set MeasureTheory SmoothPerron PerronKernel SmoothPrefixTransfer
open ProbeActualPrimeSums ProbeExactLOTransfer BitProbePerron
open scoped Classical

def Source (G : ℂ → ℂ) (σ η W : ℝ) : Prop := ∃ F : ℂ → ℂ,
  (∀ s : ℂ, s.re ∈ Icc σ 2 → DifferentiableAt ℂ F s) ∧
  (∀ s : ℂ, s.re = 2 → F s = G s - 1/(s-1)) ∧
  (∀ x ∈ Icc σ 2, ∀ v, ‖F (PerronRamp.slope x v)‖ ≤ W * (weight v)^η)

private theorem integralRight {G : ℝ → ℂ} {a b W d : ℝ} (dp : 0 < d) (two : 2*d ≤ 1)
    (cont : Continuous G) (ba : b < a) (wz : 0 ≤ W) (bd : ∀ v, ‖G v‖ ≤ W*(weight v)^d) :
    Integrable (fun v => G v*(kernel 2 a v-kernel 2 b v)) := by
  let C := W*((4*(8:ℝ)^(2*d))*(Real.exp (2*a)*(a-b)*(a-b)^(-(2*d))))
  have hc := cont.mul ((PerronPole.kernelCont a).sub (PerronPole.kernelCont b))
  apply ((densityIntegrable dp).const_mul C).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  change ‖G v * (kernel 2 a v - kernel 2 b v)‖ ≤ C * density d v
  rw [norm_mul]
  apply (mul_le_mul (bd v) (envelope (by norm_num : (1:ℝ)/2≤2) ba dp two v)
    (norm_nonneg _) (mul_nonneg wz (Real.rpow_nonneg (weightPos v).le _))).trans_eq
  dsimp only [C,density]
  rw [show -1-d=d+(-1-2*d) by ring,Real.rpow_add (weightPos v)]
  ring

theorem weak {K : Type} [Field K] [NumberField K] {G : ℂ → ℂ} {σ η W : ℝ}
    (series : sumOnRight K G) (half : 1/2 ≤ σ) (ep : 0 < η) (lt : σ + 2*η < 1)
    (wz : 0 ≤ W) (src : Source G σ η W) {n : ℕ} (np : 0 < n) :
    |vonMangoldtPrefix (baseTerm (K := K)) n - (n : ℝ)| ≤
      ((4*8^(2*η))*(2/η))*W*((n+1:ℕ):ℝ)^(σ+2*η)+3 := by
  obtain ⟨F,reg,agree,growth⟩ := src
  let a := Real.log ((n+1:ℕ):ℝ)
  let b := Real.log (n:ℝ)
  let h := a-b
  let M : ℂ := vonMangoldtPrefix (baseTerm (K := K)) n
  let J := ∫ v,PerronPole.edge 1 a v-PerronPole.edge 1 b v
  have a₀ : 0≤a := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hpos : 0<h := (one_div_pos.mpr (show 0<((n+1:ℕ):ℝ) by positivity)).trans_le (incLower np)
  have hc : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have cr : (1:ℂ).re=1 := by simp
  have so : σ ≤ 2 := by linarith
  have two : 2*η ≤ 1 := by linarith
  let H := fun x v => F (PerronRamp.slope x v)*(kernel x a v-kernel x b v)
  have int : Integrable (H 2) := by
    apply integralRight ep two _ (sub_pos.mp hpos) wz (growth 2 ⟨so,le_rfl⟩)
    apply continuous_iff_continuousAt.mpr
    intro v
    have sc : Continuous (PerronRamp.slope 2) := by unfold PerronRamp.slope;fun_prop
    exact (reg _ (by rw [PerronRamp.slopeRe];exact ⟨so,le_rfl⟩)).continuousAt.comp sc.continuousAt
  have D : Integrable (fun v => PerronPole.edge 1 a v-PerronPole.edge 1 b v) :=
    (PerronPole.poleIntegrable cr a).sub (PerronPole.poleIntegrable cr b)
  have sum : (∫ v,H 2 v)+J=M*(h:ℂ) := by
    rw [show J=∫ v,PerronPole.edge 1 a v-PerronPole.edge 1 b v from rfl,← integral_add int D]
    have ideal := BitProbePerron.sharp series np
    refine (integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))).trans ideal
    dsimp only [H]
    rw [agree _ (PerronRamp.slopeRe 2 v)]
    dsimp only [PerronPole.edge]
    ring
  have cross := PerronStrip.move F half so ep two wz a₀ (sub_pos.mp hpos) reg growth
  have S : (∫ v,H σ v)=(M-J/(h:ℂ))*(h:ℂ) := by
    change (∫ v,H 2 v)=(∫ v,H σ v) at cross
    rw [← cross,sub_mul,div_mul_cancel₀ _ hc]
    exact eq_sub_of_add_eq sum
  have cap := integralEstimate _ _ np half ep two wz (growth σ ⟨le_rfl,so⟩) S
  have pole := PoleCutoff.error cr np
  change ‖J-(Complex.exp (1*(b:ℂ))/1)*(h:ℂ)‖≤3*h at pole
  dsimp only [b] at pole
  rw [one_mul,div_one,← Complex.ofReal_exp,Real.exp_log (Nat.cast_pos.mpr np),
    Complex.ofReal_natCast] at pole
  have err : ‖J/(h:ℂ)-(n:ℂ)‖≤3 := by
    rw [show J/(h:ℂ)-(n:ℂ)=(J-(n:ℂ)*(h:ℂ))/(h:ℂ) by field_simp,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_le_iff₀ hpos]
    exact pole
  have bound := (norm_sub_le_norm_sub_add_norm_sub M (J/(h:ℂ)) (n:ℂ)).trans (add_le_add cap err)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_natCast]
  exact bound

end BitProbeShift
#print axioms BitProbeShift.weak
