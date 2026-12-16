module

public import GaussianFibres
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-! Astra 6.2. Shift-uniform smoothing of a Gaussian on an integral span. -/

noncomputable section
open scoped RealInnerProductSpace
open GaussianFibres
namespace KernelSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coefficient (b x : E) : ℝ := ⟪b,x⟫ / ‖b‖^2

def remove (b : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (ℝ ∙ b).starProjection

theorem remove_eq (b x : E) : remove b x = x - coefficient b x • b := by
  change x - (ℝ ∙ b).starProjection x = _
  rw [Submodule.starProjection_singleton ℝ]
  rfl

theorem sliceNorm {b : E} (hb : b ≠ 0) (x : E) (z : ℝ) :
    ‖x + z • b‖^2 = ‖remove b x‖^2 + ((coefficient b x + z) * ‖b‖)^2 := by
  rw [remove_eq, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_comm b x]
  unfold coefficient
  field_simp [norm_ne_zero_iff.mpr hb]
  ring

theorem remove_contracts (b x : E) : ‖remove b x‖ ≤ ‖x‖ := by
  by_cases hb : b = 0
  · simp [hb,remove_eq]
  have h := sliceNorm hb x 0
  simp only [zero_smul, add_zero] at h
  nlinarith [norm_nonneg x, norm_nonneg (remove b x),sq_nonneg (coefficient b x * ‖b‖)]

theorem slice {b : E} (hb : b ≠ 0) (x : E) (z : ℝ) {s : ℝ} (hs : 0 < s) :
    gaussian s ‖x+z • b‖ = gaussian s ‖remove b x‖ * gaussian (s/‖b‖) (coefficient b x+z) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  simp only [div_pow, sliceNorm hb]
  field_simp [hs.ne', norm_ne_zero_iff.mpr hb]
  ring

def Coords : ℕ → Type
  | 0 => Unit
  | n+1 => Coords n × ℤ

def vector : {n : ℕ} → (Fin n → E) → Coords n → E
  | 0, _, _ => 0
  | _+1, b, t => vector (Fin.tail b) t.1 + (t.2:ℝ) • b 0

private theorem vector_map (g : E →L[ℝ] E) {n : ℕ} (b : Fin n → E) (t : Coords n) :
    g (vector b t) = vector (g ∘ b) t := by
  induction n with
  | zero => exact map_zero g
  | succ n ih => rw [vector, map_add, map_smul, ih]; rfl

def residualBasis {n : ℕ} (b : Fin (n+1) → E) : Fin n → E := remove (b 0) ∘ Fin.tail b

theorem residualIndependent {n : ℕ} {b : Fin (n+1) → E} (hi : LinearIndependent ℝ b) :
    LinearIndependent ℝ (residualBasis b) := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hz i
  let v := ∑ j, c j • b j.succ
  have hv : remove (b 0) v = 0 := by
    simpa only [v, map_sum, map_smul, residualBasis, Function.comp_apply, Fin.tail] using hz
  have hh : v = coefficient (b 0) v • b 0 := sub_eq_zero.mp ((remove_eq _ _).symm.trans hv)
  let c' : Fin (n+1) → ℝ := Fin.cons (-(coefficient (b 0) v)) c
  have rel : ∑ j, c' j • b j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c', Fin.cons_zero, Fin.cons_succ, neg_smul]
    change -(coefficient (b 0) v • b 0) + v = 0
    rw [← hh]
    abel
  exact hi c' rel i.succ

def reference (s : ℝ) : {n : ℕ} → (Fin n → E) → E → ℝ
  | 0, _, x => gaussian s ‖x‖
  | _+1, b, x => (s / ‖b 0‖) * reference s (residualBasis b) (remove (b 0) x)

def mass {n : ℕ} (s : ℝ) (b : Fin n → E) (x : E) (t : Coords n) : ℝ :=
  gaussian s ‖x + vector b t‖

/-- Every affine fibre and every shift share the same two relative error factors.
The basis vectors only need to fit inside the stated Euclidean ball. -/
theorem shiftedLattice {n : ℕ} (b : Fin n → E) (hi : LinearIndependent ℝ b)
    {bound s : ℝ} (hB : 0 < bound) (hs : 0 < s) (hb : ∀ j, ‖b j‖ ≤ bound)
    (he : thetaError (s/bound) < 1) (x : E) :
    Summable (mass s b x) ∧
    (1-thetaError (s/bound))^n * reference s b x ≤ ∑' t, mass s b x t ∧
    (∑' t, mass s b x t) ≤ (1+thetaError (s/bound))^n * reference s b x := by
  induction n generalizing x with
  | zero =>
    change Summable (fun _ : Unit => gaussian s ‖x+0‖) ∧ _
    refine ⟨(hasSum_fintype _).summable,?_,?_⟩ <;> simp [mass, vector, reference, Coords]
  | succ n ih =>
    let v := b 0
    let r := s / ‖v‖
    let e := thetaError (s / bound)
    let small := mass s (residualBasis b) (remove v x)
    have hv : v ≠ 0 := hi.ne_zero 0
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hr : 0 < r := div_pos hs hn
    have hw : s / bound ≤ r := div_le_div_of_nonneg_left hs.le hn (hb 0)
    have hsmall : thetaError r ≤ e := thetaErrorAntitone (div_pos hs hB) hw
    have he0 : 0 ≤ e := thetaErrorNonneg (div_pos hs hB)
    have hlow : 0 ≤ r*(1-e) := mul_nonneg hr.le (sub_nonneg.mpr he.le)
    have hup : 0 ≤ r*(1+e) := by positivity
    obtain ⟨ss,ls,us⟩ := ih (residualBasis b) (residualIndependent hi)
      (fun j => (remove_contracts _ _).trans (hb j.succ)) (remove v x)
    have decomp (t : Coords n) (z : ℤ) :
        mass s b x (t,z) = small t * gaussian r (coefficient v (x+vector (Fin.tail b) t)+z) := by
      change gaussian s ‖x + (vector (Fin.tail b) t + (z:ℝ) • v)‖ = _
      rw [← add_assoc, slice hv _ _ hs, map_add, vector_map]
      rfl
    have sn (t : Coords n) : Summable (fun z : ℤ => mass s b x (t,z)) := by
      simp_rw [decomp]
      exact (summableShift hr (lt_of_le_of_lt hsmall he) _).mul_left _
    have inner (t : Coords n) :
        small t*(r*(1-e)) ≤ ∑' z : ℤ, mass s b x (t,z) ∧
        (∑' z : ℤ, mass s b x (t,z)) ≤ small t*(r*(1+e)) := by
      simp_rw [decomp,tsum_mul_left]
      obtain ⟨l,u⟩ := scalarBounds hr (coefficient v (x+vector (Fin.tail b) t))
      have pos : 0 ≤ small t := (Real.exp_pos _).le
      constructor
      · exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (by linarith) hr.le).trans l) pos
      · exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left (by linarith) hr.le)) pos
    have sout : Summable (fun t : Coords n => ∑' z : ℤ, mass s b x (t,z)) :=
      Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
        (fun t => (inner t).2) (ss.mul_right _)
    have sall := (summable_prod_of_nonneg (f := fun t : Coords n × ℤ => mass s b x t)
      (fun _ => (Real.exp_pos _).le)).mpr ⟨sn,sout⟩
    refine ⟨sall,?_,?_⟩
    · change _ ≤ ∑' t : Coords n × ℤ, mass s b x t
      rw [sall.tsum_prod' sn]
      have h := (mul_le_mul_of_nonneg_right ls hlow).trans
        ((tsum_mul_right (f := small) (a := r*(1-e))).symm.le.trans
          ((ss.mul_right _).tsum_le_tsum (fun t => (inner t).1) sout))
      convert h using 1
      simp only [reference,pow_succ,r,v,e]
      ring
    · change (∑' t : Coords n × ℤ, mass s b x t) ≤ _
      rw [sall.tsum_prod' sn]
      have h := (sout.tsum_le_tsum (fun t => (inner t).2) (ss.mul_right _)).trans
        ((tsum_mul_right (f := small) (a := r*(1+e))).le.trans (mul_le_mul_of_nonneg_right us hup))
      convert h using 1
      simp only [reference,pow_succ,r,v,e]
      ring


/-- The scale product and the residual shift depend on the frame in the original Euclidean space. -/
def scaleProduct (s : ℝ) : {n : ℕ} → (Fin n → E) → ℝ
  | 0, _ => 1
  | _+1, b => s / ‖b 0‖ * scaleProduct s (residualBasis b)

def residual : {n : ℕ} → (Fin n → E) → E → E
  | 0, _, x => x
  | _+1, b, x => residual (residualBasis b) (remove (b 0) x)

theorem reference_eq {n : ℕ} (s : ℝ) (b : Fin n → E) (x : E) :
    reference s b x = scaleProduct s b * gaussian s ‖residual b x‖ := by
  induction n generalizing x with
  | zero => simp only [reference, scaleProduct, residual, one_mul]
  | succ n ih => rw [reference, scaleProduct, residual, ih, mul_assoc]

theorem remove_orthogonal (b x : E) : ⟪b,remove b x⟫=0 := by
  rw [remove_eq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,coefficient]
  by_cases hb : b=0
  · simp [hb]
  field_simp [norm_ne_zero_iff.mpr hb] <;> simp

/-- The residual differs from the shift by a vector of the real span. -/
theorem residual_in_span {n : ℕ} (b : Fin n → E) (x : E) :
    ∃ c : Fin n → ℝ, x = residual b x + ∑ j, c j • b j := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp [residual]⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih (residualBasis b) (remove (b 0) x)
    let a := coefficient (b 0) x - ∑ j, c j * coefficient (b 0) (b j.succ)
    refine ⟨Fin.cons a c,?_⟩
    rw [residual,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have t (j : Fin n) : c j • residualBasis b j =
        c j • b j.succ - (c j * coefficient (b 0) (b j.succ)) • b 0 := by
      simp only [residualBasis, Function.comp_apply, Fin.tail, remove_eq,smul_sub,mul_smul]
    simp_rw [t] at hc
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at hc
    conv_lhs at hc => rw [remove_eq]
    have hh := congrArg (fun y : E => y + coefficient (b 0) x • b 0) hc
    simp only [sub_add_cancel] at hh
    dsimp only [a]
    rw [sub_smul]
    abel_nf at hh ⊢
    exact hh

theorem residual_orthogonal {n : ℕ} (b : Fin n → E) (x : E) (j : Fin n) :
    ⟪b j, residual b x⟫ = 0 := by
  induction n generalizing x with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [residual]
    let t := residual (residualBasis b) (remove (b 0) x)
    obtain ⟨c,hc⟩ := residual_in_span (residualBasis b) (remove (b 0) x)
    have h0 := remove_orthogonal (b 0) x
    rw [hc,inner_add_right,inner_sum] at h0
    have z (i : Fin n) : ⟪b 0, c i • residualBasis b i⟫ = 0 := by
      rw [real_inner_smul_right]
      simp only [residualBasis,Function.comp_apply,remove_orthogonal,mul_zero]
    simp_rw [z] at h0
    simp only [Finset.sum_const_zero, add_zero] at h0
    refine Fin.cases ?_ (fun i => ?_) j
    · exact h0
    · have ht := ih (residualBasis b) (remove (b 0) x) i
      change ⟪remove (b 0) (b i.succ),t⟫ = 0 at ht
      change ⟪b i.succ,t⟫=0
      rw [remove_eq,inner_sub_left,real_inner_smul_left,show ⟪b 0,t⟫=0 from h0,mul_zero,sub_zero] at ht
      exact ht

/-- The exponent is the minimum squared Euclidean distance over the real affine fibre. -/
theorem leastNorm {n : ℕ} (b : Fin n → E) (x : E) (c : Fin n → ℝ) :
    ‖residual b x‖^2 ≤ ‖x + ∑ j, c j • b j‖^2 := by
  obtain ⟨a,ha⟩ := residual_in_span b x
  let w := (∑ j, a j • b j) + ∑ j,c j • b j
  have orth : ⟪w,residual b x⟫=0 := by
    simp only [w, inner_add_left, sum_inner, real_inner_smul_left,residual_orthogonal,
      mul_zero, Finset.sum_const_zero, add_zero]
  have h : x + ∑ j,c j • b j = residual b x + w := by
    dsimp [w]
    conv_lhs => rw [ha]
    abel
  rw [h,norm_add_sq_real,real_inner_comm (residual b x) w] at *
  nlinarith [sq_nonneg ‖w‖]

theorem leastNorm_attained {n : ℕ} (b : Fin n → E) (x : E) :
    ∃ c : Fin n → ℝ, residual b x = x + ∑ j, c j • b j := by
  obtain ⟨a,ha⟩ := residual_in_span b x
  refine ⟨-a,?_⟩
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  simpa only [sub_eq_add_neg] using eq_sub_iff_add_eq.mpr ha.symm

#print axioms leastNorm
#print axioms shiftedLattice
end KernelSmoothing
