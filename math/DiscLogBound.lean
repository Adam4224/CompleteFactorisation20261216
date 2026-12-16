module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Astra 6.2. The disc bound for a normalized holomorphic logarithm.
The half-plane condition uses only its real part. -/
noncomputable section
namespace DiscLogBound
open Metric Set

theorem halfPlane {z : ℂ} {M : ℝ} (mp : 0<M) (rz : z.re<M) :
    ‖z‖ < ‖((2*M:ℝ):ℂ)-z‖ := by
  have sq : ‖z‖^2 < ‖((2*M:ℝ):ℂ)-z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith [mul_pos mp (sub_pos.mpr rz)]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq

theorem inner {g : ℂ→ℂ} {a z : ℂ} {M R r : ℝ} (mp : 0<M) (rr : r<R)
    (dz : dist z a≤r) (reg : DifferentiableOn ℂ g (ball a R))
    (base : g a=0) (bound : ∀s∈ball a R,(g s).re<M) :
    ‖g z‖≤2*M*r/(R-r) := by
  have rp : 0<R := (dist_nonneg.trans dz).trans_lt rr
  let h := fun s => g s/(((2*M:ℝ):ℂ)-g s)
  have den (s : ℂ) (hs : s∈ball a R) : ((2*M:ℝ):ℂ)-g s≠0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (halfPlane mp (bound s hs)))
  have hol : DifferentiableOn ℂ h (ball a R) :=
    reg.div ((differentiableOn_const _).sub reg) den
  have ha : h a=0 := by simp [h,base]
  have maps : MapsTo h (ball a R) (closedBall (h a) 1) := by
    intro s hs
    rw [ha,mem_closedBall,dist_zero_right]
    dsimp only [h];rw [norm_div,div_le_one (norm_pos_iff.mpr (den s hs))]
    exact (halfPlane mp (bound s hs)).le
  have schwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hol maps (show z∈ball a R from dz.trans_lt rr)
  rw [ha,dist_zero_right] at schwarz
  have mult : ‖g z‖=‖h z‖*‖((2*M:ℝ):ℂ)-g z‖ := by
    rw [←norm_mul];congr 1;exact (div_mul_cancel₀ _ (den z (dz.trans_lt rr))).symm
  have hb : ‖h z‖≤r/R := schwarz.trans (by rw [one_div,div_eq_inv_mul];exact mul_le_mul_of_nonneg_left dz (inv_nonneg.mpr rp.le))
  have normB : ‖((2*M:ℝ):ℂ)-g z‖≤2*M+‖g z‖ := by
    have b := norm_sub_le (((2*M:ℝ):ℂ)) (g z)
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*M)] at b
  have q := mult.le.trans (mul_le_mul hb normB (norm_nonneg _) (div_nonneg (dist_nonneg.trans dz) rp.le))
  rw [div_mul_eq_mul_div,le_div_iff₀ rp] at q
  apply (le_div_iff₀ (sub_pos.mpr rr)).mpr
  nlinarith only [q]

theorem derivative {g : ℂ→ℂ} {a z : ℂ} {M R r e : ℝ} (mp : 0<M) (rr : r<R)
    (ep : 0<e) (dz : dist z a+e≤r) (reg : DifferentiableOn ℂ g (ball a R))
    (base : g a=0) (bound : ∀s∈ball a R,(g s).re<M) :
    ‖deriv g z‖≤(2*M*r/(R-r))/e := by
  have inside (w : ℂ) (hw : dist w z≤e) : dist w a≤r :=
    (dist_triangle w z a).trans (by linarith only [hw,dz])
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ep
    (reg.diffContOnCl_ball (fun w hw => (inside w hw).trans_lt rr))
  intro w hw
  exact inner mp rr (inside w (mem_sphere.mp hw).le) reg base bound

theorem strip {g : ℂ→ℂ} {a z : ℂ} {M d : ℝ} (mp : 0<M) (dp : 0<d)
    (dz : dist z a≤3/2-d) (reg : DifferentiableOn ℂ g (ball a (3/2-d/2)))
    (base : g a=0) (bound : ∀s∈ball a (3/2-d/2),(g s).re<M) :
    ‖deriv g z‖≤48*M/d^2 := by
  have h := derivative (z:=z) (r:=3/2-3*d/4) (e:=d/4) mp (by linarith) (by linarith)
    (by linarith only [dz]) reg base bound
  calc
    _ ≤ _ := h
    _ = (48*M-24*M*d)/d^2 := by
      rw [show (3/2-d/2-(3/2-3*d/4):ℝ)=d/4 by ring]
      field_simp [ne_of_gt dp];ring
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (sq_nonneg _);nlinarith [mul_pos mp dp]

/-- A logarithm of an actual holomorphic function transfers the estimate
to its logarithmic derivative. Only function values occur in the growth input. -/
theorem logDerivative {F g : ℂ→ℂ} {a z : ℂ} {K d : ℝ} (kp : 1<K) (dp : 0<d)
    (dz : dist z a≤3/2-d) (reg : DifferentiableOn ℂ g (ball a (3/2-d/2)))
    (base : g a=0) (fa : F a≠0)
    (value : ∀s∈ball a (3/2-d/2),F s=Complex.exp (g s)*F a)
    (size : ∀s∈ball a (3/2-d/2),‖F s‖<K*‖F a‖) :
    ‖deriv F z/F z‖≤48*Real.log K/d^2 := by
  have zz : z∈ball a (3/2-d/2) := by
    apply mem_ball.mpr
    exact dz.trans_lt (by linarith only [dp])
  have pos := norm_pos_iff.mpr fa
  have realBound (s : ℂ) (hs : s∈ball a (3/2-d/2)) : (g s).re<Real.log K := by
    have v := size s hs
    rw [value s hs,norm_mul] at v
    have h := (mul_lt_mul_iff_left₀ pos).mp v
    rw [Complex.norm_exp] at h
    exact (Real.lt_log_iff_exp_lt (zero_lt_one.trans kp)).mpr h
  have der := ((reg.differentiableAt (isOpen_ball.mem_nhds zz)).hasDerivAt.cexp).mul_const (F a)
  have eq : F =ᶠ[nhds z] (fun s => Complex.exp (g s)*F a) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds zz) value
  have calcF := (der.congr_of_eventuallyEq eq).deriv
  have cancel : deriv F z/F z=deriv g z := by
    rw [calcF,value z zz]
    field_simp [fa,Complex.exp_ne_zero] <;> ring
  rw [cancel]
  exact strip (Real.log_pos kp) dp dz reg base realBound

end DiscLogBound
#print axioms DiscLogBound.strip
#print axioms DiscLogBound.logDerivative
