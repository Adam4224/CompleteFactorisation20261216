module

public import DiscStripSource
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Astra 6.2. The normalized logarithm on a disc is obtained by integrating
F'/F radially. No choice of a global branch of the complex logarithm is used. -/
noncomputable section
namespace HolomorphicDiscLog
open Complex Metric Set MeasureTheory Filter
open scoped Topology Classical

def path (a z : ℂ) (u : ℝ) := a+(u:ℂ)*(z-a)
def radial (a : ℂ) (H : ℂ→ℂ) (z : ℂ) : ℂ :=
  ∫ u in Ioc (0:ℝ) 1, (z-a)*H (path a z u)

theorem pathDist (a z : ℂ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    dist (path a z u) a≤dist z a := by
  simp only [path,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg hu.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hu.2

theorem derivContinuous {H : ℂ→ℂ} {a : ℂ} {R : ℝ} (reg : DifferentiableOn ℂ H (ball a R)) :
    DifferentiableOn ℂ (deriv H) (ball a R) := by
  intro z hz
  have h := ((reg.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt (n:=⊤)).fderiv_right (m:=1) le_top
  exact (h.differentiableAt one_ne_zero |>.clm_apply (differentiableAt_const (1:ℂ))).differentiableWithinAt

set_option maxHeartbeats 1500000 in
theorem radialDerivative {H : ℂ→ℂ} {a z : ℂ} {R : ℝ} (reg : DifferentiableOn ℂ H (ball a R))
    (hz : z∈ball a R) : HasDerivAt (radial a H) (H z) z := by
  let b := (R+dist z a)/2
  let δ := b-dist z a
  have dz := mem_ball.mp hz
  have eb : 0<δ := by dsimp [δ,b];linarith only [dz]
  have br : b<R := by dsimp [b];linarith only [dz]
  have closed : closedBall a b⊆ball a R := fun x hx => (mem_closedBall.mp hx).trans_lt br
  let U := Icc (0:ℝ) 1
  let V := Ioc (0:ℝ) 1
  have uv : V⊆U := Ioc_subset_Icc_self
  have znear : z∈ball z δ := mem_ball_self eb
  have rangeX (x : ℂ) (hx : x∈ball z δ) : dist x a≤b :=
    (dist_triangle x z a).trans (by have dx := mem_ball.mp hx;dsimp [δ] at dx;linarith)
  have tube (x : ℂ) (hx : x∈ball z δ) (u : ℝ) (hu : u∈U) : path a x u∈closedBall a b :=
    (pathDist a x hu).trans (rangeX x hx)
  have dh := derivContinuous reg
  obtain ⟨C,hC⟩ := (isCompact_closedBall a b).bddAbove_image (reg.continuousOn.norm.mono closed)
  obtain ⟨D,hD⟩ := (isCompact_closedBall a b).bddAbove_image (dh.continuousOn.norm.mono closed)
  let A := fun (x : ℂ) (u : ℝ) => (x-a)*H (path a x u)
  let J := fun (x : ℂ) (u : ℝ) => H (path a x u)+(x-a)*(u:ℂ)*deriv H (path a x u)
  have pathC (x : ℂ) : Continuous (path a x) := by unfold path;fun_prop
  have tcont (G : ℂ→ℂ) (hc : ContinuousOn G (ball a R)) (x : ℂ) (hx : x∈ball z δ) :
      ContinuousOn (fun u => G (path a x u)) U :=
    hc.comp (pathC x).continuousOn (fun u hu => closed (tube x hx u hu))
  have contA (x : ℂ) (hx : x∈ball z δ) : ContinuousOn (A x) U :=
    continuousOn_const.mul (tcont H reg.continuousOn x hx)
  have contJ (x : ℂ) (hx : x∈ball z δ) : ContinuousOn (J x) U :=
    (tcont H reg.continuousOn x hx).add ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
      (tcont (deriv H) dh.continuousOn x hx))
  have diff (u : ℝ) (hu : u∈U) (x : ℂ) (hx : x∈ball z δ) : HasDerivAt (fun v => A v u) (J x u) x := by
    have dH : HasDerivAt H (deriv H (path a x u)) (path a x u) :=
      (reg.differentiableAt (isOpen_ball.mem_nhds (closed (tube x hx u hu)))).hasDerivAt
    have dX : HasDerivAt (fun v : ℂ => v-a) 1 x := (hasDerivAt_id x).sub_const a
    have dP : HasDerivAt (fun v : ℂ => path a v u) (u:ℂ) x := by
      simpa only [path,mul_one] using (dX.const_mul (u:ℂ)).const_add a
    change HasDerivAt (fun v : ℂ => (v-a)*H (path a v u)) (J x u) x
    apply (dX.mul (dH.comp x dP)).congr_deriv
    simp only [J,Function.comp_apply,one_mul];ring
  have jb (u : ℝ) (hu : u∈U) (x : ℂ) (hx : x∈ball z δ) : ‖J x u‖≤C+b*D := by
    have hh := tube x hx u hu
    have h1 := hC (mem_image_of_mem (fun t => ‖H t‖) hh)
    have h2 := hD (mem_image_of_mem (fun t => ‖deriv H t‖) hh)
    have xx : ‖x-a‖≤b := by simpa only [dist_eq_norm] using rangeX x hx
    have xu : ‖(x-a)*(u:ℂ)‖≤b := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu.2).trans xx
    apply (norm_add_le _ _).trans (add_le_add h1 _)
    rw [norm_mul]
    exact mul_le_mul xu h2 (norm_nonneg _) ((norm_nonneg _).trans xx)
  have meas : MeasurableSet V := measurableSet_Ioc
  have aemeas : ∀ᶠ x in 𝓝 z,AEStronglyMeasurable (A x) (volume.restrict V) := by
    filter_upwards [ball_mem_nhds z eb] with x hx
    exact ((contA x hx).mono uv).aestronglyMeasurable meas
  have boundInt : Integrable (fun _ : ℝ => C+b*D) (volume.restrict V) := by
    exact (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C+b*D) volume 0 1).1
  have intA : Integrable (A z) (volume.restrict V) :=
    (((contA z znear).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable).1
  have realDer := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := J) (ball_mem_nhds z eb)
    aemeas intA (((contJ z znear).mono uv).aestronglyMeasurable meas)
    ((ae_restrict_iff' meas).mpr (ae_of_all _ (fun u hu => jb u (uv hu))))
    boundInt ((ae_restrict_iff' meas).mpr (ae_of_all _ (fun u hu => diff u (uv hu))))
  have ft (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => (t:ℂ)*H (path a z t)) (J z u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hH := (reg.differentiableAt (isOpen_ball.mem_nhds (closed (tube z znear u hu)))).hasDerivAt
    have hP : HasDerivAt (fun v : ℂ => a+v*(z-a)) (z-a) (u:ℂ) := by
      simpa only [one_mul,id_eq] using (((hasDerivAt_id (u:ℂ)).mul_const (z-a)).const_add a)
    change HasDerivAt H (deriv H (a+(u:ℂ)*(z-a))) (a+(u:ℂ)*(z-a)) at hH
    have d := ((hasDerivAt_id (u:ℂ)).mul (hH.comp (u:ℂ) hP)).comp_ofReal
    change HasDerivAt (fun t : ℝ => (t:ℂ)*H (path a z t))
      (1 * H (path a z u) + (u:ℂ) * (deriv H (path a z u) * (z-a))) u at d
    apply d.congr_deriv
    dsimp only [J]
    ring
  have ii : IntervalIntegrable (J z) volume 0 1 :=
    ((contJ z znear).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have val := intervalIntegral.integral_eq_sub_of_hasDerivAt ft ii
  rw [intervalIntegral.integral_of_le zero_le_one] at val
  simp only [path,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_sub_cancel,add_zero,sub_zero] at val
  simpa only [radial,A,V,val] using! realDer.2

theorem logarithm {F : ℂ→ℂ} {a : ℂ} {R : ℝ} (rp : 0<R) (reg : DifferentiableOn ℂ F (ball a R))
    (nz : ∀z∈ball a R,F z≠0) :
    ∃g : ℂ→ℂ,DifferentiableOn ℂ g (ball a R) ∧ g a=0 ∧
      ∀z∈ball a R,F z=Complex.exp (g z)*F a := by
  let H := fun z => deriv F z/F z
  have regH : DifferentiableOn ℂ H (ball a R) := (derivContinuous reg).div reg nz
  let g := radial a H
  have dg (z) (hz : z∈ball a R) : HasDerivAt g (H z) z := radialDerivative regH hz
  have ga : g a=0 := by simp [g,radial]
  let k := fun z => F z*Complex.exp (-g z)
  have derivative (z) (hz : z∈ball a R) : HasDerivAt k 0 z := by
    have df := (reg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    convert df.mul (dg z hz).neg.cexp using 1
    dsimp only [H];field_simp [nz z hz] <;> ring
  have const (z) (hz : z∈ball a R) : k z=k a := by
    apply (convex_ball a R).is_const_of_fderivWithin_eq_zero
      (fun y hy => (derivative y hy).differentiableAt.differentiableWithinAt) _ hz (mem_ball_self rp)
    intro y hy
    exact ((derivative y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (isOpen_ball.uniqueDiffWithinAt hy)).trans (by ext;simp)
  refine ⟨g,fun z hz => (dg z hz).differentiableAt.differentiableWithinAt,ga,?_⟩
  intro z hz
  have eq := const z hz
  simp only [k,ga,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,inv_one] at eq
  calc
    F z = Complex.exp (g z)*(F z*(Complex.exp (g z))⁻¹) := by field_simp [Complex.exp_ne_zero]
    _ = _ := congrArg (Complex.exp (g z)*·) eq

end HolomorphicDiscLog
#print axioms HolomorphicDiscLog.radialDerivative
#print axioms HolomorphicDiscLog.logarithm
