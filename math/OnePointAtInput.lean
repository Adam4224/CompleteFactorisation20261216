module

public import PhysicalScalarException
public import SmallScoreAtInput
public import GaussianErrorPrices

@[expose] public section

/-! Astra 6.2. At one primitive point use the full original coefficient
law subject to its specified root. The bad event includes every
excluded content score and both radial tails. -/
noncomputable section
namespace OnePointAtInput
open Real Filter GaussianFibres GaussianSlice PhysicalScalarException
open ScalarConditioned CoefficientRectangles FibreWeights RoundedScoreCutoffs
open IntegerInputScales ScaleUnitSieve
open scoped Topology

theorem badMass : ∀ᶠ N : ℕ in atTop, ∀ (r : Root) (n : ℕ) (a b u v : ℤ)
    (σ R x X : ℝ), 0<b → u*a+v*b=1 → 1≤σ → 0≤R → 0≤x →
    let ℒ := L N;let z := IntegerPhaseDenominator.z N;let U := down (ℒ^16)
    let d := ℒ^12/20000
    let s₀ := σ/sqrt ((a:ℝ)^2+(b:ℝ)^2)
    let s := σ*((b:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) ((a:ℝ)/b)‖)
    let T := width r s;let h := r.h.natAbs
    2≤s₀ → log (1024*(((n+1:ℕ):ℝ)+1))≤Real.pi*s₀^2 →
    2≤T/h → exp (4*ℒ^16)*(h:ℝ)≤T →
    x/T≤exp (-(ℒ^16/2)) → d≤Real.pi*R^2/2 → |(r.F:ℝ)/r.q|+R*T≤X →
    |conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n a b) r.allowed
      (fun j => test h z U x X (r.divide j))|≤52*exp (-d) := by
  filter_upwards [SmallScoreAtInput.printed] with N sched
  intro r n a b u v σ R x X bp prim big rz xz ℒ z U d s₀ s T h s2 sig t2 mesh strip rad cover
  obtain ⟨zp,up,tp,th,_,zh,uh,_dz,de,score⟩ := sched
  let t := tau z
  let f := exp (-d)
  change d≤ℒ^16/2 at de
  have e0 : 0≤ℒ^16 := by positivity
  have hp : 0<(h:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr r.hn)
  have Tp : 0<T := (mul_pos (exp_pos _) hp).trans_le mesh
  have price := GaussianErrorPrices.tilted (n+1) s₀ 0 (by linarith only [s2]) le_rfl (by simpa using sig)
  rw [neg_zero,exp_zero] at price
  let ε := thetaError s₀
  have ratio : (1+ε)^(n+1)/(1-ε)^(n+1)≤2 := by linarith only [price]
  have ep := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) s2).trans GaussianContent.flatTwo
  have flat := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) t2).trans GaussianContent.flatTwo
  have base := PhysicalScalarException.badMass r n a b u v bp prim big z U up R x X t rz xz tp
    (lt_of_le_of_lt th (by norm_num)) (lt_of_le_of_lt ep (by norm_num)) flat cover
  have hT : (h:ℝ)/T≤exp (-(4*ℒ^16)) := by
    rw [exp_neg,←one_div]
    apply (div_le_div_iff₀ Tp (exp_pos _)).mpr
    linarith only [mesh]
  have ub := (exp_le_exp.mpr uh)
  have zb := (exp_le_exp.mpr zh)
  rw [exp_log (Nat.cast_pos.mpr up)] at ub
  rw [exp_log (Nat.cast_pos.mpr zp)] at zb
  have prod := mul_le_mul ub zb (Nat.cast_nonneg z) (exp_pos _).le
  have both := mul_le_mul prod hT (div_nonneg hp.le Tp.le) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have eq : exp (ℒ^16)*exp (ℒ^16)*exp (-(4*ℒ^16))=exp (-(2*ℒ^16)) := by
    rw [←exp_add,←exp_add];congr 1;ring
  change (U:ℝ)*z*((h:ℝ)/T)≤exp (ℒ^16)*exp (ℒ^16)*exp (-(4*ℒ^16)) at both
  rw [eq] at both
  have zmesh : (U:ℝ)*z*((h:ℝ)/T)≤f := both.trans (exp_le_exp.mpr (by linarith only [de,e0]))
  have hs : (h:ℝ)/T≤f := hT.trans (exp_le_exp.mpr (by linarith only [de,e0]))
  have cut : x/T≤f := strip.trans (exp_le_exp.mpr (by linarith only [de]))
  have far : tail R≤f := exp_le_exp.mpr (by linarith only [rad])
  let J := (4*((U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)+2*((U:ℝ)*z)*((h:ℝ)/T))+
      2*((h:ℝ)/T+2*x/T))+8*tail R
  have jm : J≤26*f := by
    change (U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)≤f at score
    change 4*((U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)+2*((U:ℝ)*z)*((h:ℝ)/T))+2*((h:ℝ)/T+2*x/T)+8*tail R≤26*f
    rw [mul_assoc 2 ((U:ℝ)*z) ((h:ℝ)/T),mul_div_assoc 2 x T]
    linarith only [score,zmesh,hs,cut,far]
  have rr : 0≤(1+ε)^(n+1)/(1-ε)^(n+1) :=
    div_nonneg (pow_nonneg (by linarith only [thetaErrorNonneg (show 0<s₀ by linarith only [s2])]) _)
      (pow_nonneg (by linarith only [ep]) _)
  have fz : 0≤f := (exp_pos _).le
  apply base.trans
  change (1+ε)^(n+1)/(1-ε)^(n+1)*J≤52*f
  exact (mul_le_mul_of_nonneg_left jm rr).trans ((mul_le_mul_of_nonneg_right ratio (by linarith only [fz] : 0≤26*f)).trans_eq (by ring))

end OnePointAtInput
#print axioms OnePointAtInput.badMass
