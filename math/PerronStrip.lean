module

public import PerronContour
public import SmoothPrefixTransfer

@[expose] public section

/-! Astra 6.2. A holomorphic continuation with sublinear growth on
a fixed strip transfers the sharp two-endpoint integral between its edges. -/
noncomputable section
namespace PerronStrip
open Complex Set Filter MeasureTheory PerronKernel SmoothPerron PerronContour
open scoped Topology

def K (a b : ℝ) (s : ℂ) := (Complex.exp (s*(a:ℂ))-Complex.exp (s*(b:ℂ)))/s^2
theorem onLine (a b x v : ℝ) : K a b (PerronRamp.slope x v)=kernel x a v-kernel x b v := by
  simp only [K,kernel,PerronRamp.frequency,div_eq_mul_inv,sub_mul]

theorem decay {d : ℝ} (dp : 0<d) : Tendsto (density d) atTop (𝓝 0) := by
  have t : Tendsto (fun T : ℝ => 1+T) atTop atTop := tendsto_atTop_add_const_left atTop 1 tendsto_id
  apply ((tendsto_rpow_neg_atTop (by linarith only [dp] : 0<1+d)).comp t).congr'
  filter_upwards [Ici_mem_atTop (0:ℝ)] with T h
  simp only [density,weight,_root_.abs_of_nonneg (mem_Ici.mp h),Function.comp_apply,neg_add_rev]
  congr 1;ring

theorem move (G : ℂ→ℂ) {σ d W a b : ℝ} (half : 1/2≤σ) (so : σ≤2) (dp : 0<d)
    (do' : 2*d≤1) (wz : 0≤W) (a₀ : 0≤a) (ba : b<a)
    (hol : ∀s:ℂ,s.re∈Icc σ 2 → DifferentiableAt ℂ G s)
    (growth : ∀x∈Icc σ 2,∀v,‖G (PerronRamp.slope x v)‖≤W*(weight v)^d) :
    (∫v,G (PerronRamp.slope 2 v)*(kernel 2 a v-kernel 2 b v))=
      ∫v,G (PerronRamp.slope σ v)*(kernel σ a v-kernel σ b v) := by
  let c : ℝ := 2*Real.pi
  let F := fun z : ℂ => G ((c:ℂ)*z)*K a b ((c:ℂ)*z)
  let C := W*((4*(8:ℝ)^(2*d))*(Real.exp (2*a)*(a-b)*(a-b)^(-(2*d))))
  have cp : 0<c := by dsimp [c];positivity
  have scaled (x v : ℝ) : (c:ℂ)*line x v=PerronRamp.slope (c*x) v := by
    dsimp [line,PerronRamp.slope,c];push_cast;ring
  have lift {x : ℝ} (hx : x∈Icc (σ/c) (2/c)) : c*x∈Icc σ 2 := by
    obtain ⟨l,u⟩ := hx;rw [div_le_iff₀ cp] at l;rw [le_div_iff₀ cp] at u
    exact Set.mem_Icc.mpr ⟨by simpa only [mul_comm c x] using l,
      by simpa only [mul_comm c x] using u⟩
  have reg (z : ℂ) (hx : z.re∈Icc (σ/c) (2/c)) : DifferentiableAt ℂ F z := by
    have hxy : ((c:ℂ)*z).re∈Icc σ 2 := by simpa [Complex.mul_re] using lift hx
    have h₀ : (c:ℂ)*z≠0 := PerronRamp.nonzero (lt_of_lt_of_le (by linarith only [half]) hxy.1)
    have inner : DifferentiableAt ℂ (fun z : ℂ => (c:ℂ)*z) z := differentiableAt_id.const_mul _
    apply ((hol _ hxy).comp z inner).mul
    unfold K
    exact (((inner.mul_const _).cexp).sub ((inner.mul_const _).cexp)).div (inner.pow 2) (pow_ne_zero _ h₀)
  have major (x : ℝ) (hx : x∈Icc (σ/c) (2/c)) (v : ℝ) : ‖F (line x v)‖≤C*density d v := by
    have px := lift hx
    dsimp only [F];rw [scaled,onLine,norm_mul]
    apply (mul_le_mul (growth _ px v) (envelope (half.trans px.1) ba dp do' v) (norm_nonneg _)
      (mul_nonneg wz (Real.rpow_nonneg (weightPos v).le _))).trans
    have expBound := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right px.2 a₀)
    have pos : 0≤a-b := (sub_pos.mpr ba).le
    let pre := W*(4*(8:ℝ)^(2*d))*(a-b)*(a-b)^(-(2*d))*(weight v)^(-1-d)
    have wz' := Real.rpow_nonneg (weightPos v).le (-1-d)
    have pz : 0≤pre := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg wz (by positivity)) pos) (Real.rpow_nonneg pos _)) wz'
    have cap := mul_le_mul_of_nonneg_right expBound pz
    dsimp only [C,density,pre] at cap ⊢
    rw [show -1-d=d+(-1-2*d) by ring,Real.rpow_add (weightPos v)] at cap
    rw [show -1-d=d+(-1-2*d) by ring,Real.rpow_add (weightPos v)]
    convert cap using 1 <;> ring
  have int (x : ℝ) (hx : x∈Icc (σ/c) (2/c)) : Integrable (fun v => F (line x v)) := by
    have cont : Continuous (fun v => F (line x v)) := by
      apply continuous_iff_continuousAt.mpr;intro v
      have re : (line x v).re=x := by simp [line]
      have inn : Continuous (fun v : ℝ => line x v) := by unfold line;fun_prop
      exact (reg _ (by rwa [re])).continuousAt.comp inn.continuousAt
    exact ((densityIntegrable dp).const_mul C).mono' cont.aestronglyMeasurable (Filter.Eventually.of_forall (major x hx))
  have order := div_le_div_of_nonneg_right so cp.le
  have vanish : Tendsto (fun T => C*density d T) atTop (𝓝 0) := by simpa using (decay dp).const_mul C
  have eq := shift order reg (int _ ⟨le_rfl,order⟩) (int _ ⟨order,le_rfl⟩) vanish (Filter.Eventually.of_forall
    (fun T x hx => ⟨by simpa only [density,weight,_root_.abs_neg] using major x hx (-T),major x hx T⟩))
  have red (x : ℝ) : c*(x/c)=x := by field_simp
  simpa only [F,scaled,red,onLine] using eq

end PerronStrip
#print axioms PerronStrip.move
