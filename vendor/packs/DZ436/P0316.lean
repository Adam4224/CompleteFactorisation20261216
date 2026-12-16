-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0302
public import DZ436.P0290
public import DZ436.P0309
public import DZ436.P0294
public import DZ436.P0315
public import DZ436.P0292
public import DZ436.P0259
public import DZ436.P0252
public import Mathlib
public import DZ436.P0311
public import DZ436.P0238
public import DZ436.P0248

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.CompactCharacterRightDerivatives
section









namespace DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.Casimir

open scoped Matrix.Norms.L2Operator

noncomputable local instance : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

noncomputable def basisExp {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (b : Fin d × Fin 3) (t : ℝ) : RawU2 :=
  ⟨NormedSpace.exp ((t : ℂ) • B b.1 b.2),
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by
      rw [skewAdjoint.mem_iff]
      simp [hskew])⟩

noncomputable def basisLift {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (b : Fin d × Fin 3) (t : ℝ) : Fin d → RawU2 :=
  fun j => if j = b.1 then basisExp B hskew b t else 1

noncomputable def characterSecondDerivative {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (ℓ : RawHarmonicType d) (b : Fin d × Fin 3) (g : Fin d → RawU2) : ℂ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ =>
    star (rawCharacter ℓ (g * basisLift B hskew b t * basisLift B hskew b s))) 0) 0

end DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.Casimir

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.CharacterCasimirEigenidentity
section






namespace DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.Casimir

open scoped Matrix.Norms.L2Operator

noncomputable def chebPair : ℕ → (ℂ → ℂ) × (ℂ → ℂ)
  | 0 => (fun _ => 1, fun _ => 1)
  | n + 1 =>
    (fun z => z * (chebPair n).2 z - (chebPair n).1 z,
     fun z => (z * (chebPair n).2 z - (chebPair n).1 z) - (chebPair n).2 z)

noncomputable def chebR (n : ℕ) : ℂ → ℂ := (chebPair n).1

noncomputable def chebR' (n : ℕ) : ℂ → ℂ := (chebPair n).2

@[simp] theorem chebPair_zero : chebPair 0 = (fun _ => 1, fun _ => 1) := rfl

@[simp] theorem chebPair_succ (n : ℕ) :
    chebPair (n + 1) =
      (fun z => z * (chebPair n).2 z - (chebPair n).1 z,
       fun z => (z * (chebPair n).2 z - (chebPair n).1 z) - (chebPair n).2 z) :=
  rfl

@[simp] theorem chebR_zero : chebR 0 = fun _ => 1 := rfl

@[simp] theorem chebR'_zero : chebR' 0 = fun _ => 1 := rfl

theorem chebR_succ (n : ℕ) :
    chebR (n + 1) = fun z => z * chebR' n z - chebR n z := rfl

theorem chebR'_succ (n : ℕ) :
    chebR' (n + 1) = fun z => chebR (n + 1) z - chebR' n z := rfl

theorem rawSymmetricPowerTrace_even (g : RawU2) (n : ℕ) :
    rawSymmetricPowerTrace (2 * n) g =
      (Matrix.det g.val) ^ n * chebR n ((Matrix.trace g.val) ^ 2 / Matrix.det g.val) ∧
    rawSymmetricPowerTrace (2 * n + 1) g =
      (Matrix.det g.val) ^ n * Matrix.trace g.val *
        chebR' n ((Matrix.trace g.val) ^ 2 / Matrix.det g.val) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [rawSymmetricPowerTrace]
    · simp [rawSymmetricPowerTrace]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    have hdet : Matrix.det g.val ≠ 0 :=
      Matrix.GeneralLinearGroup.det_ne_zero (Unitary.toUnits g)
    have he : rawSymmetricPowerTrace (2 * (n + 1)) g =
        (Matrix.det g.val) ^ (n + 1) *
          chebR (n + 1) ((Matrix.trace g.val) ^ 2 / Matrix.det g.val) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, rawSymmetricPowerTrace, h1, h0,
        chebR_succ]
      field_simp
      ring
    refine ⟨he, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring,
      show 2 * n + 3 = (2 * n + 1) + 2 by ring, rawSymmetricPowerTrace,
      show 2 * n + 1 + 1 = 2 * (n + 1) by ring, he, h1, chebR'_succ, chebR_succ]
    field_simp
    ring

theorem rawRankOneCharacter_eq_chebR (n : ℕ) (g : RawU2) :
    rawRankOneCharacter n g =
      chebR n ((Matrix.trace g.val) ^ 2 / Matrix.det g.val) := by
  have hdet : Matrix.det g.val ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero (Unitary.toUnits g)
  rw [rawRankOneCharacter, (rawSymmetricPowerTrace_even g n).1]
  field_simp

theorem traceless_anticommutator (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : Matrix.trace M = 0) (hN : Matrix.trace N = 0) :
    M * N + N * M = (Matrix.trace (M * N)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hm : M 1 1 = -M 0 0 := by
    rw [Matrix.trace_fin_two] at hM
    linear_combination hM
  have hn : N 1 1 = -N 0 0 := by
    rw [Matrix.trace_fin_two] at hN
    linear_combination hN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, hm, hn, Matrix.one_apply] <;> ring

theorem skew_trace_mul_real (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : star M = -M) (hN : star N = -N) :
    Matrix.trace (M * N) = ((Matrix.trace (M * N)).re : ℂ) := by
  have hs : star (Matrix.trace (M * N)) = Matrix.trace (M * N) := by
    rw [← Matrix.trace_conjTranspose]
    change Matrix.trace (star (M * N)) = _
    rw [star_mul, hM, hN, neg_mul_neg, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im hs
    change -(Matrix.trace (M * N)).im = (Matrix.trace (M * N)).im at hi
    simp only [Complex.ofReal_im]
    linarith

theorem orthonormal_traceless_square (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : star M = -M) (htrace : Matrix.trace M = 0)
    (hnorm : -(Matrix.trace (M * M)).re = 1) :
    M * M = (- (1 / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ht : Matrix.trace (M * M) = -1 := by
    rw [skew_trace_mul_real M M hskew hskew]
    have hr : (Matrix.trace (M * M)).re = -1 := by linarith
    simp [hr]
  have h := traceless_anticommutator M M htrace htrace
  rw [ht] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination (1/2 : ℂ) * hij

noncomputable def rankOneSecondDerivative {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (n : ℕ) (b : Fin d × Fin 3) (u : RawU2) : ℂ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ =>
    star (rawRankOneCharacter n (u * basisExp B hskew b t * basisExp B hskew b s))) 0) 0

theorem characterSecondDerivative_factor {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (ℓ : RawHarmonicType d) (b : Fin d × Fin 3) (g : Fin d → RawU2) :
    characterSecondDerivative B hskew ℓ b g =
      rankOneSecondDerivative B hskew (ℓ b.1) b (g b.1) *
        ∏ j ∈ Finset.univ.erase b.1, star (rawRankOneCharacter (ℓ j) (g j)) := by
  classical
  have hfactor (t s : ℝ) :
      star (rawCharacter ℓ (g * basisLift B hskew b t * basisLift B hskew b s)) =
        star (rawRankOneCharacter (ℓ b.1)
          (g b.1 * basisExp B hskew b t * basisExp B hskew b s)) *
          ∏ j ∈ Finset.univ.erase b.1, star (rawRankOneCharacter (ℓ j) (g j)) := by
    simp only [rawCharacter, star_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b.1)]
    congr 1
    · simp [basisLift]
    · apply Finset.prod_congr rfl
      intro j hj
      have hj' : j ≠ b.1 := (Finset.mem_erase.mp hj).1
      simp [basisLift, hj']
  simp only [characterSecondDerivative, hfactor, deriv_mul_const_field,
    rankOneSecondDerivative]

@[simp] theorem rawRankOneCharacter_zero (u : RawU2) :
    rawRankOneCharacter 0 u = 1 := by
  simp [rawRankOneCharacter, rawSymmetricPowerTrace]

@[simp] theorem rankOneSecondDerivative_zero {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (b : Fin d × Fin 3) (u : RawU2) :
    rankOneSecondDerivative B hskew 0 b u = 0 := by
  simp [rankOneSecondDerivative]

open scoped Matrix.Norms.Operator in
theorem basisExp_hasDerivAt_entry {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (b : Fin d × Fin 3) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => (basisExp B hskew b s).val i j)
      (((basisExp B hskew b t).val * B b.1 b.2) i j) t := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) (B b.1 b.2) (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    (f := fun t : ℝ => (t : ℂ)) t Complex.ofRealCLM.hasDerivAt
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt t h
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hi
  simp only [Function.comp_def, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hj
  change HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • B b.1 b.2) i j)
    (((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ
        (NormedSpace.exp ((t : ℂ) • B b.1 b.2) * B b.1 b.2))) 1) i j) t at hj
  simpa [basisExp] using hj

@[simp] theorem basisExp_zero {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (b : Fin d × Fin 3) : basisExp B hskew b 0 = 1 := by
  apply Subtype.ext
  simp [basisExp]

theorem trace_basisExp_hasDerivAt {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (b : Fin d × Fin 3) (g : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.trace (g * (basisExp B hskew b s).val))
      (Matrix.trace (g * (basisExp B hskew b t).val * B b.1 b.2)) t := by
  have hentry (i j : Fin 2) :
      HasDerivAt (fun s : ℝ => (g * (basisExp B hskew b s).val) i j)
        ((g * (basisExp B hskew b t).val * B b.1 b.2) i j) t := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        (basisExp_hasDerivAt_entry B hskew b t k j).const_mul (g i k)) using 1
    · rfl
    · rw [Matrix.mul_assoc]
      rfl
  simpa [Matrix.trace] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hentry i i)

theorem basisExp_det_eq_one {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (htrace : ∀ j a, Matrix.trace (B j a) = 0)
    (b : Fin d × Fin 3) (t : ℝ) :
    Matrix.det (basisExp B hskew b t).val = 1 := by
  have hD (s : ℝ) :
      HasDerivAt (fun r : ℝ => Matrix.det (basisExp B hskew b r).val) 0 s := by
    have h := ((basisExp_hasDerivAt_entry B hskew b s 0 0).mul
      (basisExp_hasDerivAt_entry B hskew b s 1 1)).sub
      ((basisExp_hasDerivAt_entry B hskew b s 0 1).mul
        (basisExp_hasDerivAt_entry B hskew b s 1 0))
    have ht := htrace b.1 b.2
    rw [Matrix.trace_fin_two] at ht
    convert h using 1
    · funext r
      exact Matrix.det_fin_two _
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have ht' := congrArg (fun z : ℂ => -Matrix.det (basisExp B hskew b s).val * z) ht
      simp only [Matrix.det_fin_two] at ht'
      linear_combination ht'
  have hc := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) t 0
  simpa using hc

theorem orthonormal_trace_contraction
    (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ a, star (B a) = -B a)
    (htrace : ∀ a, Matrix.trace (B a) = 0)
    (horth : ∀ a b, -(Matrix.trace (B a * B b)).re = if a = b then 1 else 0)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ a, Matrix.trace (M * B a) * Matrix.trace (N * B a)) =
      -Matrix.trace (M * N) + (1 / 2 : ℂ) * Matrix.trace M * Matrix.trace N := by
  classical
  have hb (a : Fin 3) : B a 1 1 = -B a 0 0 := by
    have h := htrace a
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  have ht (a b : Fin 3) : Matrix.trace (B a * B b) = if a = b then -1 else 0 := by
    rw [skew_trace_mul_real _ _ (hskew a) (hskew b)]
    have h := horth a b
    split_ifs with hab
    · simp only [if_pos hab] at h
      have h' : (Matrix.trace (B a * B b)).re = -1 := by linarith
      simp [h']
    · simp only [if_neg hab] at h
      have h' : (Matrix.trace (B a * B b)).re = 0 := by linarith
      simp [h']
  let C : Matrix (Fin 3) (Fin 3) ℂ := fun a i => ![B a 0 0, B a 0 1, B a 1 0] i
  let D : Matrix (Fin 3) (Fin 3) ℂ := fun i a => ![-2 * B a 0 0, -B a 1 0, -B a 0 1] i
  have hCD : C * D = 1 := by
    ext a b
    have h := ht a b
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hb] at h
    change (C * D) a b = _
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_three]
    simp [C, D, Matrix.one_apply]
    split_ifs at h ⊢ <;> linear_combination -h
  have hDC : D * C = 1 := mul_eq_one_comm.mp hCD
  have h (i j : Fin 3) := congrFun (congrFun hDC i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at h
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h11 := h 1 1
  have h12 := h 1 2
  have h21 := h 2 1
  simp [C, D, Matrix.one_apply] at h00 h01 h02 h11 h12 h21
  simp only [Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hb]
  linear_combination
    -(M 0 0 - M 1 1) * (N 0 0 - N 1 1) / 2 * h00 -
    ((M 0 0 - M 1 1) * N 1 0 + (N 0 0 - N 1 1) * M 1 0) / 2 * h01 -
    ((M 0 0 - M 1 1) * N 0 1 + (N 0 0 - N 1 1) * M 0 1) / 2 * h02 -
    (M 0 1 * N 1 0 + M 1 0 * N 0 1) * h11 -
    M 0 1 * N 0 1 * h12 - M 1 0 * N 1 0 * h21

theorem polynomial_hasDerivAt_complex_curve (p : Polynomial ℂ)
    {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => Polynomial.eval (f s) p)
      (Polynomial.eval (f t) p.derivative * v) t := by
  have h := ((p.hasDerivAt (f t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hf
  simpa [Function.comp_def, mul_comm] using h

theorem polynomial_mixed_derivative (p : Polynomial ℂ)
    (f : ℝ → ℝ → ℂ) (v : ℝ → ℂ) (w : ℂ)
    (hs : ∀ t, HasDerivAt (f t) (v t) 0)
    (ht : HasDerivAt (fun t => f t 0) (v 0) 0)
    (hv : HasDerivAt v w 0) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => Polynomial.eval (f t s) p) 0) 0 =
      Polynomial.eval (f 0 0) p.derivative.derivative * (v 0)^2 +
        Polynomial.eval (f 0 0) p.derivative * w := by
  have heq : (fun t : ℝ => deriv (fun s : ℝ => Polynomial.eval (f t s) p) 0) =
      fun t => Polynomial.eval (f t 0) p.derivative * v t := by
    funext t
    exact (polynomial_hasDerivAt_complex_curve p (hs t)).deriv
  rw [heq]
  have h := (polynomial_hasDerivAt_complex_curve p.derivative ht).mul hv
  convert h.deriv using 1 <;> ring

theorem trace_basisExp_mul_hasDerivAt {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (b : Fin d × Fin 3) (g A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.trace (g * (basisExp B hskew b s).val * A))
      (Matrix.trace (g * (basisExp B hskew b t).val * B b.1 b.2 * A)) t := by
  have heq (s : ℝ) : Matrix.trace (g * (basisExp B hskew b s).val * A) =
      Matrix.trace ((A * g) * (basisExp B hskew b s).val) := by
    rw [Matrix.trace_mul_comm _ A, ← Matrix.mul_assoc]
  simp_rw [heq]
  convert trace_basisExp_hasDerivAt B hskew b (A * g) t using 1
  rw [Matrix.trace_mul_comm _ A]
  simp only [Matrix.mul_assoc]

theorem polynomial_trace_invariant_mixed_derivative {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (htrace : ∀ j a, Matrix.trace (B j a) = 0)
    (horth : ∀ j a b, -(Matrix.trace (B j a * B j b)).re = if a = b then 1 else 0)
    (b : Fin d × Fin 3) (g : RawU2) (p : Polynomial ℂ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      Polynomial.eval ((Matrix.trace
        (g * basisExp B hskew b t * basisExp B hskew b s).val)^2 /
        Matrix.det (g * basisExp B hskew b t * basisExp B hskew b s).val) p) 0) 0 =
      Polynomial.eval ((Matrix.trace g.val)^2 / Matrix.det g.val) p.derivative.derivative *
        (2 * Matrix.trace g.val * Matrix.trace (g.val * B b.1 b.2) / Matrix.det g.val)^2 +
      Polynomial.eval ((Matrix.trace g.val)^2 / Matrix.det g.val) p.derivative *
        ((2 * (Matrix.trace (g.val * B b.1 b.2))^2 - (Matrix.trace g.val)^2) /
          Matrix.det g.val) := by
  simp only [Submonoid.coe_mul, Matrix.det_mul, basisExp_det_eq_one B hskew htrace, mul_one]
  let f (t s : ℝ) := (Matrix.trace
    (g.val * (basisExp B hskew b t).val * (basisExp B hskew b s).val))^2 / Matrix.det g.val
  let v (t : ℝ) := 2 * Matrix.trace (g.val * (basisExp B hskew b t).val) *
    Matrix.trace (g.val * (basisExp B hskew b t).val * B b.1 b.2) / Matrix.det g.val
  have hs (t : ℝ) : HasDerivAt (f t) (v t) 0 := by
    have h := ((trace_basisExp_hasDerivAt B hskew b
      (g.val * (basisExp B hskew b t).val) 0).pow 2).div_const (Matrix.det g.val)
    simpa [f, v, mul_assoc] using h
  have ht : HasDerivAt (fun t => f t 0) (v 0) 0 := by
    have h := ((trace_basisExp_hasDerivAt B hskew b g.val 0).pow 2).div_const (Matrix.det g.val)
    simpa [f, v, mul_assoc] using h
  have hv : HasDerivAt v
      ((2 * (Matrix.trace (g.val * B b.1 b.2))^2 - (Matrix.trace g.val)^2) / Matrix.det g.val) 0 := by
    have h := (((trace_basisExp_hasDerivAt B hskew b g.val 0).const_mul 2).mul
      (trace_basisExp_mul_hasDerivAt B hskew b g.val (B b.1 b.2) 0)).div_const (Matrix.det g.val)
    have hsq := orthonormal_traceless_square (B b.1 b.2)
      (hskew b.1 b.2) (htrace b.1 b.2) (by simpa using horth b.1 b.2 b.2)
    simp only [basisExp_zero, Submonoid.coe_one, Matrix.mul_one] at h
    rw [Matrix.mul_assoc, hsq] at h
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h
    convert h using 1 <;> ring
  simpa [f, v] using polynomial_mixed_derivative p f v _ hs ht hv

theorem orthonormal_trace_square_sum
    (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ a, star (B a) = -B a)
    (htrace : ∀ a, Matrix.trace (B a) = 0)
    (horth : ∀ a b, -(Matrix.trace (B a * B b)).re = if a = b then 1 else 0)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ a, (Matrix.trace (g * B a))^2) =
      2 * Matrix.det g - (Matrix.trace g)^2 / 2 := by
  have h := orthonormal_trace_contraction B hskew htrace horth g g
  simp only [← pow_two (Matrix.trace _)] at h
  rw [h]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem polynomial_trace_invariant_casimir {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (htrace : ∀ j a, Matrix.trace (B j a) = 0)
    (horth : ∀ j a b, -(Matrix.trace (B j a * B j b)).re = if a = b then 1 else 0)
    (j : Fin d) (g : RawU2) (p : Polynomial ℂ) :
    (∑ a : Fin 3, deriv (fun t : ℝ => deriv (fun s : ℝ =>
      Polynomial.eval ((Matrix.trace
        (g * basisExp B hskew (j,a) t * basisExp B hskew (j,a) s).val)^2 /
        Matrix.det (g * basisExp B hskew (j,a) t * basisExp B hskew (j,a) s).val) p) 0) 0) =
      2 * ((Matrix.trace g.val)^2 / Matrix.det g.val) *
        (4 - (Matrix.trace g.val)^2 / Matrix.det g.val) *
        Polynomial.eval ((Matrix.trace g.val)^2 / Matrix.det g.val) p.derivative.derivative -
      4 * ((Matrix.trace g.val)^2 / Matrix.det g.val - 1) *
        Polynomial.eval ((Matrix.trace g.val)^2 / Matrix.det g.val) p.derivative := by
  have hsum := orthonormal_trace_square_sum (B j) (hskew j) (htrace j) (horth j) g.val
  have hd : Matrix.det g.val ≠ 0 := (Matrix.UnitaryGroup.det_isUnit g).ne_zero
  simp_rw [polynomial_trace_invariant_mixed_derivative B hskew htrace horth]
  have hv (a : Fin 3) :
      (2 * Matrix.trace g.val * Matrix.trace (g.val * B j a) / Matrix.det g.val)^2 =
        (2 * Matrix.trace g.val / Matrix.det g.val)^2 *
          (Matrix.trace (g.val * B j a))^2 := by ring
  simp_rw [hv]
  have hw : (∑ a : Fin 3,
      (2 * (Matrix.trace (g.val * B j a))^2 - (Matrix.trace g.val)^2) /
        Matrix.det g.val) =
      (2 * (2 * Matrix.det g.val - (Matrix.trace g.val)^2 / 2) -
        3 * (Matrix.trace g.val)^2) / Matrix.det g.val := by
    rw [← Finset.sum_div]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hsum]
  field_simp
  ring

open Polynomial

noncomputable def casimirPolyPair : ℕ → Polynomial ℂ × Polynomial ℂ
| 0 => (1,1)
| n+1 => (X * (casimirPolyPair n).2 - (casimirPolyPair n).1,
  (X * (casimirPolyPair n).2 - (casimirPolyPair n).1) - (casimirPolyPair n).2)
noncomputable def casimirP (n : ℕ) := (casimirPolyPair n).1
noncomputable def casimirQ (n : ℕ) := (casimirPolyPair n).2

@[simp] theorem casimirP_zero : casimirP 0 = 1 := rfl

@[simp] theorem casimirQ_zero : casimirQ 0 = 1 := rfl

theorem casimirP_succ (n : ℕ) : casimirP (n+1) = X * casimirQ n - casimirP n := rfl
theorem casimirQ_succ (n : ℕ) : casimirQ (n+1) = (X - 1) * casimirQ n - casimirP n := by
  simp only [casimirQ, casimirPolyPair, casimirP]; ring
theorem casimirPoly_eval (n : ℕ) (z : ℂ) :
  (casimirP n).eval z = chebR n z ∧ (casimirQ n).eval z = chebR' n z := by
  induction n with
  | zero => simp
  | succ n ih => simp [casimirP_succ, casimirQ_succ, chebR_succ, chebR'_succ, ih]; ring
theorem casimirPoly_first (n : ℕ) :
  (X - 4) * (casimirP n).derivative = C (2*(n:ℂ)+1) * casimirQ n - C ((n:ℂ)+1) * casimirP n ∧
  X * (X - 4) * (casimirQ n).derivative = (C (n:ℂ)*X+2) * casimirQ n - C (2*((n:ℂ)+1)) * casimirP n := by
  induction n with
  | zero => simp [Polynomial.C_ofNat]
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih
    simp only [map_add, map_mul, map_one, map_ofNat] at hp hq
    simp only [casimirP_succ, casimirQ_succ, derivative_sub, derivative_mul, derivative_X,
      derivative_one, sub_zero, one_mul, Nat.cast_add, Nat.cast_one, map_add, map_mul,
      map_one, map_ofNat]
    constructor
    · linear_combination -hp + hq
    · linear_combination -X*hp + (X-1)*hq
theorem casimirPoly_equation (n : ℕ) :
  X * (X-4) * (casimirP n).derivative.derivative + 2*(X-1)*(casimirP n).derivative =
    C ((n:ℂ)*((n:ℂ)+1)) * casimirP n := by
  obtain ⟨hp,hq⟩ := casimirPoly_first n
  have hdp := congrArg Polynomial.derivative hp
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_ofNat, sub_zero,
    derivative_C, derivative_one, zero_add, add_zero, zero_mul, one_mul, map_add, map_mul, map_one, C_ofNat] at hdp hp hq ⊢
  have h : (X-4) * (X*(X-4)*(casimirP n).derivative.derivative +
      2*(X-1)*(casimirP n).derivative) =
      (X-4) * ((C (n:ℂ) * (C (n:ℂ)+1)) * casimirP n) := by
    linear_combination X*(X-4)*hdp + (2*C (n:ℂ)+1)*hq - (C (n:ℂ)*X+2)*hp
  exact mul_left_cancel₀ (by intro he; have hc := congrArg (fun p : Polynomial ℂ => p.coeff 1) he; simp at hc) h
theorem casimirPoly_eval_equation (n : ℕ) (z : ℂ) :
    2*z*(4-z)*(casimirP n).derivative.derivative.eval z -
      4*(z-1)*(casimirP n).derivative.eval z =
      -(2*(n:ℂ)*((n:ℂ)+1)) * chebR n z := by
  have h := congrArg (Polynomial.eval z) (casimirPoly_equation n)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_ofNat, eval_C, eval_one] at h
  rw [← (casimirPoly_eval n z).1]
  linear_combination -2*h

theorem rankOneSecondDerivative_sum {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (htrace : ∀ j a, Matrix.trace (B j a) = 0)
    (horth : ∀ j a b, -(Matrix.trace (B j a * B j b)).re = if a = b then 1 else 0)
    (n : ℕ) (j : Fin d) (u : RawU2) :
    (∑ a : Fin 3, rankOneSecondDerivative B hskew n (j,a) u) =
      -(2*(n:ℂ)*((n:ℂ)+1)) * star (rawRankOneCharacter n u) := by
  simp only [rankOneSecondDerivative, rawRankOneCharacter_eq_chebR,
    ← (casimirPoly_eval n _).1, deriv.star, ← star_sum]
  rw [polynomial_trace_invariant_casimir B hskew htrace horth,
    casimirPoly_eval_equation]
  simp [(casimirPoly_eval n _).1]

end DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.Casimir

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.HaarDerivativeTransfer
section






namespace DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.Casimir

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology

theorem compact_parameter_integral_hasDerivAt
    {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure K) [IsFiniteMeasure μ]
    (F F' : ℝ → K → E)
    (hc : Continuous (fun p : ℝ × K => F p.1 p.2))
    (hc' : Continuous (fun p : ℝ × K => F' p.1 p.2))
    (hd : ∀ t k, HasDerivAt (fun s => F s k) (F' t k) t) (t : ℝ) :
    Integrable (F' t) μ ∧
      HasDerivAt (fun s => ∫ k, F s k ∂μ) (∫ k, F' t k ∂μ) t := by
  have hct (s : ℝ) : Continuous (F s) := hc.comp (continuous_const.prodMk continuous_id)
  have hc't (s : ℝ) : Continuous (F' s) := hc'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set K))).exists_bound_of_continuousOn hc'.continuousOn
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Icc (t - 1) (t + 1)) (bound := fun _ => C)
  · exact Icc_mem_nhds (by linarith) (by linarith)
  · exact Eventually.of_forall fun s => (hct s).aestronglyMeasurable
  · exact (hct t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (hc't t).aestronglyMeasurable
  · exact Eventually.of_forall fun k s hs => hC (s, k) ⟨hs, mem_univ k⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun k s _ => hd s k

noncomputable local instance : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _

noncomputable def polySym (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  match n with
  | 0 => 1
  | 1 => Matrix.trace g
  | n + 2 => Matrix.trace g * polySym (n + 1) g - Matrix.det g * polySym n g
private theorem polySym_eq (n : ℕ) (g : RawU2) : polySym n g.val = rawSymmetricPowerTrace n g := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h h' => simp only [polySym, rawSymmetricPowerTrace, h, h']
private theorem entry_smooth (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => g i j) :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff
private theorem trace_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => Matrix.trace g) := by
  simp only [Matrix.trace, Fin.sum_univ_two]
  exact (entry_smooth 0 0).add (entry_smooth 1 1)
private theorem det_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => Matrix.det g) := by
  simp only [Matrix.det_fin_two]
  exact ((entry_smooth 0 0).mul (entry_smooth 1 1)).sub
    ((entry_smooth 0 1).mul (entry_smooth 1 0))
private theorem polySym_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (polySym n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact trace_smooth
  | more n h h' =>
    change ContDiff ℝ (⊤ : ℕ∞) (fun g => Matrix.trace g * polySym (n+1) g - Matrix.det g * polySym n g)
    apply ContDiff.sub
    · exact trace_smooth.mul h'
    · exact det_smooth.mul h
noncomputable def polyCharacter {d : ℕ} (ℓ : RawHarmonicType d) (g : Fin d → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∏ j, polySym (2 * ℓ j) (g j) * star (Matrix.det (g j)) ^ ℓ j
private theorem polyCharacter_eq {d : ℕ} (ℓ : RawHarmonicType d) (g : Fin d → RawU2) :
    polyCharacter ℓ (fun j => (g j).val) = rawCharacter ℓ g := by
  apply Finset.prod_congr rfl
  intro j _
  rw [polySym_eq]
  change _ = _ / Matrix.det (g j).val ^ ℓ j
  have hd := Matrix.det_of_mem_unitary (g j).property
  have hid : star (Matrix.det (g j).val) = (Matrix.det (g j).val)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hd)
  rw [hid, inv_pow, div_eq_mul_inv]
private theorem polyCharacter_smooth {d : ℕ} (ℓ : RawHarmonicType d) : ContDiff ℝ (⊤ : ℕ∞) (polyCharacter ℓ) := by
  apply contDiff_prod
  intro j _
  exact ((polySym_smooth _).comp (contDiff_apply ℝ _ j)).mul
    ((((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff).comp
      (det_smooth.comp (contDiff_apply ℝ _ j))).pow _)
noncomputable def matrixLift {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin d × Fin 3) (t : ℝ) :
    Fin d → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j => if j = b.1 then NormedSpace.exp ((t : ℂ) • B b.1 b.2) else 1
private theorem matrixLift_smooth {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin d × Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (matrixLift B b) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = b.1
  · simp only [matrixLift, hj, if_true]
    have he : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
      contDiff_iff_contDiffAt.mpr (fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt)
    exact he.comp ((Complex.ofRealCLM.contDiff).smul contDiff_const)
  · simp only [matrixLift, hj, if_false]
    exact contDiff_const
private theorem matrixLift_eq {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a) (b : Fin d × Fin 3) (t : ℝ) :
    matrixLift B b t = fun j => (basisLift B hskew b t j).val := by
  funext j
  by_cases hj : j = b.1 <;> simp [matrixLift, basisLift, basisExp, hj]
noncomputable def jetFunction {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ℓ : RawHarmonicType d) (b : Fin d × Fin 3)
    (g : Fin d → Matrix (Fin 2) (Fin 2) ℂ) (t s : ℝ) : ℂ :=
  star (polyCharacter ℓ (g * matrixLift B b t * matrixLift B b s))
private theorem jetFunction_smooth {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ℓ : RawHarmonicType d) (b : Fin d × Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Fin d → Matrix (Fin 2) (Fin 2) ℂ) × ℝ) × ℝ =>
      jetFunction B ℓ b p.1.1 p.1.2 p.2) := by
  apply Complex.conjCLE.contDiff.comp
  apply (polyCharacter_smooth ℓ).comp
  apply contDiff_pi.mpr
  intro j
  exact (((contDiff_apply ℝ _ j).comp (contDiff_fst.comp contDiff_fst)).mul
    (((contDiff_apply ℝ _ j).comp (matrixLift_smooth B b)).comp (contDiff_snd.comp contDiff_fst))).mul
    (((contDiff_apply ℝ _ j).comp (matrixLift_smooth B b)).comp contDiff_snd)
set_option maxHeartbeats 800000 in
private theorem firstJet_smooth {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ℓ : RawHarmonicType d) (b : Fin d × Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin d → Matrix (Fin 2) (Fin 2) ℂ) × ℝ =>
      deriv (jetFunction B ℓ b p.1 p.2) 0) := by
  exact ((jetFunction_smooth B ℓ b).fderiv contDiff_const (by simp)).clm_apply contDiff_const
private theorem secondJet_smooth {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ℓ : RawHarmonicType d) (b : Fin d × Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun g : Fin d → Matrix (Fin 2) (Fin 2) ℂ =>
      deriv (fun t : ℝ => deriv (jetFunction B ℓ b g t) 0) 0) := by
  exact ((firstJet_smooth B ℓ b).fderiv contDiff_const (by simp)).clm_apply contDiff_const
set_option maxHeartbeats 800000 in

theorem characterSecondDerivative_continuous {d : ℕ}
    (B : Fin d → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : ∀ j a, star (B j a) = -B j a)
    (ℓ : RawHarmonicType d) (b : Fin d × Fin 3) :
    Continuous (characterSecondDerivative B hskew ℓ b) := by
  have hc := (secondJet_smooth B ℓ b).continuous.comp
    (show Continuous (fun g : Fin d → RawU2 => fun j => (g j).val) by fun_prop)
  have he (g : Fin d → RawU2) (t s : ℝ) :
      jetFunction B ℓ b (fun j => (g j).val) t s =
        star (rawCharacter ℓ (g * basisLift B hskew b t * basisLift B hskew b s)) := by
    unfold jetFunction
    rw [matrixLift_eq B hskew, matrixLift_eq B hskew]
    have hh : (((fun j => (g j).val) * fun j => (basisLift B hskew b t j).val) *
        fun j => (basisLift B hskew b s j).val) =
        (fun j => (g * basisLift B hskew b t * basisLift B hskew b s) j |>.val) := by
      funext j
      simp only [Pi.mul_apply, Submonoid.coe_mul]
    rw [hh]
    exact congrArg star (polyCharacter_eq ℓ _)
  change Continuous (fun g : Fin d → RawU2 =>
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      star (rawCharacter ℓ (g * basisLift B hskew b t * basisLift B hskew b s))) 0) 0)
  change Continuous (fun g : Fin d → RawU2 =>
    deriv (fun t : ℝ => deriv (fun s : ℝ => jetFunction B ℓ b (fun j => (g j).val) t s) 0) 0) at hc
  simpa only [he] using hc

end DedekindZetaZeroFree.RepresentationTheory.KPCompactHarmonicTruncation.Casimir

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompactCasimirHarmonicTruncation
section







section

namespace DedekindZetaZeroFree
namespace KPCompactHarmonic

open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace

abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

noncomputable def symmetricPowerTrace (n : ℕ) (g : U2) : ℂ :=
  match n with
  | 0 => 1
  | 1 => Matrix.trace g.val
  | n + 2 => Matrix.trace g.val * symmetricPowerTrace (n + 1) g -
      Matrix.det g.val * symmetricPowerTrace n g

noncomputable def rankOneCharacter (ℓ : ℕ) (g : U2) : ℂ :=
  symmetricPowerTrace (2 * ℓ) g / Matrix.det g.val ^ ℓ

private theorem compactU2 : CompactSpace U2 := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_unitary, ?_⟩
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨1, ?_⟩
  intro g hg
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact le_of_eq (CStarRing.norm_coe_unitary ⟨g, hg⟩)

attribute [local instance] compactU2

end KPCompactHarmonic
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.SU2HaarCharacterAverages
section







namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory

noncomputable def su2HarmonicCharacter (ℓ : ℕ) (k : ComplexSU2) : ℂ :=
  KPCompactHarmonic.rankOneCharacter ℓ
    ⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
      (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩

noncomputable def characterAverage (s : ℝ) (μ : Measure ComplexSU2)
    (ℓ : ℕ) (f : PrincipalSeries s) (g : ComplexGL2) : ℂ :=
  ((2 * ℓ + 1 : ℕ) : ℂ) *
    ∫ k : ComplexSU2, star (su2HarmonicCharacter ℓ k) *
      f (g * complexSU2Embedding k) ∂μ

theorem characterAverage_formula (s : ℝ) (μ : Measure ComplexSU2)
    (ℓ : ℕ) (f : PrincipalSeries s) (g : ComplexGL2) :
    characterAverage s μ ℓ f g =
      ((2 * ℓ + 1 : ℕ) : ℂ) *
        ∫ k : ComplexSU2, star (su2HarmonicCharacter ℓ k) *
          f (g * complexSU2Embedding k) ∂μ := by
  rfl

theorem exists_su2_probability_haar :
    ∃ μ : Measure ComplexSU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  letI : ContinuousInv ComplexSU2 := ⟨by
    apply continuous_induced_rng.mpr
    change Continuous (fun k : ComplexSU2 => star (k : Matrix (Fin 2) (Fin 2) ℂ))
    exact continuous_star.comp continuous_subtype_val⟩
  letI : IsTopologicalGroup ComplexSU2 := {}
  let K : TopologicalSpace.PositiveCompacts ComplexSU2 := ⊤
  refine ⟨Measure.haarMeasure K, inferInstance, ?_⟩
  apply isProbabilityMeasure_iff.mpr
  simpa only [K, TopologicalSpace.PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀ := K))

end DedekindZetaZeroFree.KPCplxHarmonicExtraction

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.SU2CharacterBounds
section






namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartDerivativeBounds

open KPCplxCharacterHaar

private theorem symmetricPowerTrace_eq_symPower_character (d : ℕ) (g : ComplexSU2) :
    KPCompactHarmonic.symmetricPowerTrace d
      ⟨g.val, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1⟩ =
    (TauCeti.SU2.symPower d).character g := by
  have hd : Matrix.det g.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  induction d using Nat.twoStepInduction with
  | zero => simp [KPCompactHarmonic.symmetricPowerTrace, TauCeti.SU2.character_symPower_zero]
  | one => simp [KPCompactHarmonic.symmetricPowerTrace, TauCeti.SU2.character_symPower_one_eq_trace]
  | more d h0 h1 =>
    simp only [KPCompactHarmonic.symmetricPowerTrace, h0, h1, hd, one_mul]
    have h := TauCeti.SU2.trace_mul_character_symPower d g
    linear_combination h

private theorem su2HarmonicCharacter_eq_symPower_character (ℓ : ℕ) (g : ComplexSU2) :
    su2HarmonicCharacter ℓ g = (TauCeti.SU2.symPower (2 * ℓ)).character g := by
  have hd : Matrix.det g.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  simp only [su2HarmonicCharacter, KPCompactHarmonic.rankOneCharacter, hd, one_pow,
    div_one, symmetricPowerTrace_eq_symPower_character]

theorem su2_character_continuous_norm_bound (ℓ : ℕ) :
    Continuous (su2HarmonicCharacter ℓ) ∧
      ∀ k : ComplexSU2, ‖su2HarmonicCharacter ℓ k‖ ≤ (2 * ℓ + 1 : ℕ) := by
  have hfun : su2HarmonicCharacter ℓ =
      fun k => (TauCeti.SU2.symPower (2 * ℓ)).character k :=
    funext fun k => su2HarmonicCharacter_eq_symPower_character ℓ k
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact TauCeti.SU2.continuous_character_symPower (2 * ℓ)
  · intro k
    rw [su2HarmonicCharacter_eq_symPower_character ℓ k]

    obtain ⟨z, hz⟩ := TauCeti.SU2.exists_isConj_torusHom k
    have hconj : (TauCeti.SU2.symPower (2 * ℓ)).character k =
        (TauCeti.SU2.symPower (2 * ℓ)).character (TauCeti.SU2.torusHom z) := by
      obtain ⟨u, hu⟩ := isConj_iff.mp hz
      rw [← hu, Representation.char_conj]
    rw [hconj, TauCeti.SU2.character_symPower_torusHom]

    calc ‖∑ i ∈ Finset.range (2 * ℓ + 1),
            (z : ℂ) ^ i * ((z : ℂ))⁻¹ ^ (2 * ℓ - i)‖
        ≤ ∑ i ∈ Finset.range (2 * ℓ + 1),
            ‖(z : ℂ) ^ i * ((z : ℂ))⁻¹ ^ (2 * ℓ - i)‖ := norm_sum_le _ _
      _ = ∑ _i ∈ Finset.range (2 * ℓ + 1), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [norm_mul, norm_pow, norm_pow, norm_inv, Circle.norm_coe]
          simp
      _ = (2 * ℓ + 1 : ℕ) := by simp

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartDerivativeBounds

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicCharacterProjection
section







section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues MeasureTheory

private lemma entry_continuous (i j : Fin 2) :
    Continuous (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private lemma compactSphereCoordinate_continuous :
    Continuous (compactSphereCoordinate : ComplexSU2 → Fin 3 → ℂ) := by
  rw [continuous_pi_iff]
  intro i
  have h : Continuous (fun k : ComplexSU2 =>
      (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) :=
    (entry_continuous 1 0).mul (entry_continuous 1 1).star
  fin_cases i
  · simp only [compactSphereCoordinate, Matrix.cons_val_zero]
    exact RCLike.continuous_ofReal.comp ((Complex.continuous_re.comp h).const_mul 2)
  · simp only [compactSphereCoordinate, Matrix.cons_val_one, Matrix.head_cons]
    exact RCLike.continuous_ofReal.comp ((Complex.continuous_im.comp h).const_mul 2)
  · simp only [compactSphereCoordinate, Matrix.cons_val_two, Matrix.tail_cons]
    exact RCLike.continuous_ofReal.comp
      (((entry_continuous 1 0).norm.pow 2).sub ((entry_continuous 1 1).norm.pow 2))

private lemma polynomialCompactRestriction_continuous (q : MvPolynomial (Fin 3) ℂ) :
    Continuous (polynomialCompactRestriction q) := by
  simp only [polynomialCompactRestriction, LinearMap.coe_mk, AddHom.coe_mk]
  exact (MvPolynomial.continuous_eval q).comp compactSphereCoordinate_continuous

private lemma su2HarmonicCharacter_continuous' (ℓ : ℕ) :
    Continuous (su2HarmonicCharacter ℓ) := by
  have htrace : ∀ n : ℕ, Continuous (fun k : ComplexSU2 =>
      KPCompactHarmonic.symmetricPowerTrace n
        ⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [KPCompactHarmonic.symmetricPowerTrace] using
        (continuous_const : Continuous (fun _ : ComplexSU2 => (1 : ℂ)))
    | one => simp only [KPCompactHarmonic.symmetricPowerTrace]; fun_prop
    | more n hn hn1 =>
        simp only [KPCompactHarmonic.symmetricPowerTrace]
        exact ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.trace (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn1).sub
          ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.det (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn)
  unfold su2HarmonicCharacter KPCompactHarmonic.rankOneCharacter
  simp only [(Matrix.mem_specialUnitaryGroup_iff.mp (Subtype.prop _)).2, one_pow, div_one]
  exact htrace (2 * ℓ)

theorem polynomial_character_integrand_integrable (μ : Measure ComplexSU2)
    (hfinite : IsFiniteMeasure μ) (ℓ : ℕ) (q : MvPolynomial (Fin 3) ℂ)
    (k : ComplexSU2) :
    Integrable (fun t : ComplexSU2 => star (su2HarmonicCharacter ℓ t) *
      polynomialCompactRestriction q (k * t)) μ := by
  letI : IsFiniteMeasure μ := hfinite
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  have hcont : Continuous (fun t : ComplexSU2 => star (su2HarmonicCharacter ℓ t) *
      polynomialCompactRestriction q (k * t)) :=
    ((su2HarmonicCharacter_continuous' ℓ).star).mul
      ((polynomialCompactRestriction_continuous q).comp (by fun_prop))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues MeasureTheory
open _root_.ContRepresentation
open DedekindZetaZeroFree.TauCeti DedekindZetaZeroFree.TauCeti.ContRepresentation

private theorem sym_trace (n : ℕ) (g : ComplexSU2) :
    KPCompactHarmonic.symmetricPowerTrace n
      ⟨g.val, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1⟩ =
        (TauCeti.SU2.symPower n).character g := by
  have hd : Matrix.det g.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  induction n using Nat.twoStepInduction with
  | zero => simp [KPCompactHarmonic.symmetricPowerTrace, TauCeti.SU2.character_symPower_zero]
  | one => simp [KPCompactHarmonic.symmetricPowerTrace, TauCeti.SU2.character_symPower_one_eq_trace]
  | more n h0 h1 =>
    rw [KPCompactHarmonic.symmetricPowerTrace, h0, h1]
    change Matrix.trace g.val * _ - Matrix.det g.val * _ = _
    rw [hd, one_mul]
    have h := TauCeti.SU2.trace_mul_character_symPower n g
    linear_combination h
private theorem char_eq (n : ℕ) (g : ComplexSU2) :
    su2HarmonicCharacter n g = (TauCeti.SU2.symPower (2*n)).character g := by
  have hd : Matrix.det g.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  unfold su2HarmonicCharacter KPCompactHarmonic.rankOneCharacter
  rw [sym_trace]
  rw [hd, one_pow, div_one]

theorem harmonic_character_projection_diagonal (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ)
    (k : ComplexSU2) :
    (((2 * ℓ + 1 : ℕ) : ℂ) *
      ∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
        polynomialCompactRestriction p (k * t) ∂μ) =
      polynomialCompactRestriction p k := by
  letI := hhaar
  letI := hprob
  rw [TauCeti.eq_haarProb_of_isHaarMeasure_of_isProbabilityMeasure ComplexSU2 μ]
  letI := HarmonicVendor.harmonicNormedAddCommGroup ℓ
  letI := HarmonicVendor.harmonicNormedSpace ℓ
  letI : TopologicalSpace (HarmonicVendor.Harmonic ℓ) :=
    (HarmonicVendor.harmonicNormedAddCommGroup ℓ).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let π := HarmonicVendor.harmonicContRepresentation ℓ
  have hπ : Continuous π := HarmonicVendor.harmonicContRepresentation_continuous ℓ
  let e := (Classical.choice (HarmonicVendor.harmonic_equiv_symPower ℓ)).symm
  have hirr : π.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
      (fun g v => congrArg (fun T => T v) (e.toIntertwiningMap.isIntertwining' g))
      (TauCeti.SU2.isIrreducible_symPower (2*ℓ))
  have hc (g : ComplexSU2) : π.character hπ g = su2HarmonicCharacter ℓ g := by
    rw [char_eq]
    exact HarmonicVendor.harmonic_character ℓ g
  let f : C(ComplexSU2, ℂ) := star (π.character hπ)
  have hf : ∀ g h : ComplexSU2, f (h*g*h⁻¹) = f g := by
    intro g h
    change star (π.character hπ (h*g*h⁻¹)) = star (π.character hπ g)
    rw [ContRepresentation.character_conj]
  have hi : (∫ g : ComplexSU2, f g * π.character hπ g ∂TauCeti.haarProb ComplexSU2) = 1 := by
    have heq : (fun g : ComplexSU2 => f g * π.character hπ g) =
        (fun g : ComplexSU2 => (TauCeti.SU2.symPower (2*ℓ)).character g *
          (starRingEnd ℂ) ((TauCeti.SU2.symPower (2*ℓ)).character g)) := by
      funext g
      change star (π.character hπ g) * π.character hπ g = _
      rw [hc, char_eq]
      exact mul_comm _ _
    rw [heq]
    have h := TauCeti.SU2.integral_character_symPower_mul_conj (2*ℓ) (2*ℓ)
    simp only [ite_true] at h
    exact h
  have hd : Module.finrank ℂ (HarmonicVendor.Harmonic ℓ) = 2*ℓ+1 := by
    rw [← e.toLinearEquiv.finrank_eq]
    exact TauCeti.SU2.finrank_symPower (2*ℓ)
  have hop := TauCeti.ContRepresentation.integratedOperator_eq_smul_id π hπ hf hirr
  rw [hi, hd, mul_one] at hop
  let v : HarmonicVendor.Harmonic ℓ := ⟨p, hp⟩
  let E : HarmonicVendor.Harmonic ℓ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj k).comp (polynomialCompactRestriction.comp (harmonicPolynomials ℓ).subtype))
  have hint : Integrable (fun g : ComplexSU2 => f g • π g v) (TauCeti.haarProb ComplexSU2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact f.continuous.smul ((hπ.clm_apply continuous_const))
    · exact HasCompactSupport.of_compactSpace _
  have he := congrArg (fun T : HarmonicVendor.Harmonic ℓ →L[ℂ] HarmonicVendor.Harmonic ℓ => E (T v)) hop
  rw [TauCeti.ContRepresentation.integratedOperator_apply,
    ← E.integral_comp_comm hint] at he
  have hE (g : ComplexSU2) : E (f g • π g v) =
      star (su2HarmonicCharacter ℓ g) * polynomialCompactRestriction p (k*g) := by
    rw [map_smul]
    change f g * polynomialCompactRestriction (HarmonicVendor.harmonicRepresentation ℓ g v) k = _
    have hr := HarmonicVendor.harmonicRepresentation_restriction ℓ g k v
    change polynomialCompactRestriction (HarmonicVendor.harmonicRepresentation ℓ g v) k =
      polynomialCompactRestriction p (k*g) at hr
    rw [hr]
    congr 1
    exact congrArg star (hc g)
  simp_rw [hE] at he
  have he' : (∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
      polynomialCompactRestriction p (k*t) ∂TauCeti.haarProb ComplexSU2) =
      ((2*ℓ+1 : ℕ) : ℂ)⁻¹ * polynomialCompactRestriction p k := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul] at he
    change _ = ((2*ℓ+1 : ℕ) : ℂ)⁻¹ * polynomialCompactRestriction p k at he
    exact he
  rw [he', ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast (by omega : 2*ℓ+1 ≠ 0)

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues MeasureTheory
open scoped BigOperators

private theorem recurrence_character (d : ℕ) (g : ComplexSU2) :
    KPCompactHarmonic.symmetricPowerTrace d
      ⟨g.val, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1⟩ =
    (TauCeti.SU2.symPower d).character g := by
  have hd : Matrix.det g.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  induction d using Nat.twoStepInduction with
  | zero => simp [KPCompactHarmonic.symmetricPowerTrace, TauCeti.SU2.character_symPower_zero]
  | one => simp [KPCompactHarmonic.symmetricPowerTrace, TauCeti.SU2.character_symPower_one_eq_trace]
  | more d h0 h1 =>
    simp only [KPCompactHarmonic.symmetricPowerTrace, h0, h1, hd, one_mul]
    have h := TauCeti.SU2.trace_mul_character_symPower d g
    linear_combination h
private theorem actual_character (ℓ : ℕ) (g : ComplexSU2) :
    su2HarmonicCharacter ℓ g = (TauCeti.SU2.symPower (2 * ℓ)).character g := by
  have hd : Matrix.det g.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  simp only [su2HarmonicCharacter, KPCompactHarmonic.rankOneCharacter, hd, one_pow,
    div_one, recurrence_character]

theorem harmonic_character_projection_off_diagonal (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (ℓ n : ℕ) (hne : n ≠ ℓ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials n) (k : ComplexSU2) :
    (∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
      polynomialCompactRestriction p (k * t) ∂μ) = 0 := by
  letI : μ.IsHaarMeasure := hhaar
  letI : IsProbabilityMeasure μ := hprob
  rw [TauCeti.eq_haarProb_of_isHaarMeasure_of_isProbabilityMeasure ComplexSU2 μ]
  letI : TopologicalSpace (HarmonicVendor.Harmonic n) :=
    (HarmonicVendor.harmonicNormedAddCommGroup n).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let π := HarmonicVendor.harmonicContRepresentation n
  have hπ : Continuous π := HarmonicVendor.harmonicContRepresentation_continuous n
  let f : C(ComplexSU2, ℂ) := star (TauCeti.SU2.symPowerCharacter (2 * ℓ))
  have hf (g h : ComplexSU2) : f (h * g * h⁻¹) = f g := by
    simp only [f, ContinuousMap.star_apply, TauCeti.SU2.symPowerCharacter_apply]
    rw [Representation.char_conj]
  have hchar (g : ComplexSU2) : π.character hπ g =
      (TauCeti.SU2.symPower (2 * n)).character g := by
    change (HarmonicVendor.harmonicRepresentation n).character g = _
    exact HarmonicVendor.harmonic_character n g
  obtain ⟨e⟩ := HarmonicVendor.harmonic_equiv_symPower n
  have hirr : π.toRepresentation.IsIrreducible := by
    apply Representation.isIrreducible_of_linearEquiv e.symm.toLinearEquiv
      (fun g v => ?_) (TauCeti.SU2.isIrreducible_symPower (2 * n))
    exact congrArg (fun L => L v) (e.symm.isIntertwining' g)
  have hz : (∫ g, f g * π.character hπ g ∂TauCeti.haarProb ComplexSU2) = 0 := by
    simp only [f, ContinuousMap.star_apply, TauCeti.SU2.symPowerCharacter_apply, hchar]
    simp_rw [mul_comm (star _) ((TauCeti.SU2.symPower (2 * n)).character _)]
    simpa only [starRingEnd_apply, if_neg (show 2 * n ≠ 2 * ℓ by omega)] using
      TauCeti.SU2.integral_character_symPower_mul_conj (2 * n) (2 * ℓ)
  have hzero := TauCeti.ContRepresentation.integratedOperator_eq_zero π hπ hf hirr hz
  let v : HarmonicVendor.Harmonic n := ⟨p, hp⟩
  let ev : HarmonicVendor.Harmonic n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.proj k).comp (KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction.comp
      (KPCplxHarmonicIntertwinerSpectrum.harmonicPolynomials n).subtype))
  have hint : Integrable (fun g => f g • π g v) (TauCeti.haarProb ComplexSU2) := by
    exact (f.continuous.smul (hπ.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := ev.integral_comp_comm hint
  rw [← TauCeti.ContRepresentation.integratedOperator_apply π hπ f v, hzero,
    ContinuousLinearMap.zero_apply, map_zero] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [map_smul]
  change star (su2HarmonicCharacter ℓ t) * polynomialCompactRestriction p (k * t) =
    f t * KPCplxHarmonicIntertwinerSpectrum.polynomialCompactRestriction
      (HarmonicVendor.harmonicRepresentation n t v) k
  rw [HarmonicVendor.harmonicRepresentation_restriction]
  simp only [actual_character, f, ContinuousMap.star_apply, TauCeti.SU2.symPowerCharacter_apply]
  rfl

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues MeasureTheory

theorem compactSphereCoordinate_is_real_unit (k : ComplexSU2) :
    compactSphereCoordinate k = (fun i : Fin 3 => (((compactSphereCoordinate k i).re : ℝ) : ℂ)) ∧
      (∑ i : Fin 3, ((compactSphereCoordinate k i).re) ^ 2) = 1 := by
  constructor
  · funext i
    fin_cases i <;> dsimp [compactSphereCoordinate] <;> rw [Complex.ofReal_re]
  · have hrow := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B 1 1).re)
      (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.one_apply_eq] at hrow
    change (((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) +
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (starRingEnd ℂ) ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1))).re = 1 at hrow
    simp only [Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hrow
    let a := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    let b := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have hab : (a * star b).re ^ 2 + (a * star b).im ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      simp only [pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul,
        norm_star]
      ring
    simp only [Fin.sum_univ_three, compactSphereCoordinate, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_re]
    change (2 * (a * star b).re) ^ 2 + (2 * (a * star b).im) ^ 2 +
      (‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 = 1
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 at hrow
    nlinarith [sq_nonneg (‖a‖ ^ 2 + ‖b‖ ^ 2 - 1)]

theorem harmonic_character_projection (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (ℓ : ℕ) (I : Finset ℕ) (h : ℕ → MvPolynomial (Fin 3) ℂ)
    (hh : ∀ ℓ' ∈ I, h ℓ' ∈ harmonicPolynomials ℓ') (k : ComplexSU2) :
    (((2 * ℓ + 1 : ℕ) : ℂ) *
        ∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
          (∑ ℓ' ∈ I, polynomialCompactRestriction (h ℓ') (k * t)) ∂μ)
      = if ℓ ∈ I then polynomialCompactRestriction (h ℓ) k else 0 := by
  classical
  letI : IsProbabilityMeasure μ := hprob
  rw [show (fun t : ComplexSU2 => star (su2HarmonicCharacter ℓ t) *
      (∑ n ∈ I, polynomialCompactRestriction (h n) (k * t))) =
    (fun t : ComplexSU2 => ∑ n ∈ I, star (su2HarmonicCharacter ℓ t) *
      polynomialCompactRestriction (h n) (k * t)) from
    funext fun t => Finset.mul_sum _ _ _]
  rw [integral_finsetSum I (fun n _ =>
    polynomial_character_integrand_integrable μ inferInstance ℓ (h n) k),
    Finset.mul_sum]
  have hterm (n : ℕ) (hn : n ∈ I) :
      (((2 * ℓ + 1 : ℕ) : ℂ) *
        ∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
          polynomialCompactRestriction (h n) (k * t) ∂μ) =
        if n = ℓ then polynomialCompactRestriction (h ℓ) k else 0 := by
    by_cases heq : n = ℓ
    · subst n
      simpa using harmonic_character_projection_diagonal μ hhaar hprob ℓ (h ℓ) (hh ℓ hn) k
    · rw [harmonic_character_projection_off_diagonal μ hhaar hprob ℓ n heq
        (h n) (hh n hn) k]
      simp [heq]
  rw [Finset.sum_congr rfl hterm]
  simp

theorem polynomial_character_convolution_realization_zero (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (q : MvPolynomial (Fin 3) ℂ) :
    ∃ p : MvPolynomial (Fin 3) ℂ, p ∈ harmonicPolynomials 0 ∧
      ∀ k : ComplexSU2, polynomialCompactRestriction p k =
        ((2 * 0 + 1 : ℕ) : ℂ) *
          ∫ t : ComplexSU2, star (su2HarmonicCharacter 0 t) *
            polynomialCompactRestriction q (k * t) ∂μ := by
  letI : μ.IsHaarMeasure := hhaar
  refine ⟨MvPolynomial.C (∫ t : ComplexSU2, polynomialCompactRestriction q t ∂μ), ?_, ?_⟩
  · constructor
    · exact MvPolynomial.isHomogeneous_C (σ := Fin 3) _
    · simp [LinearMap.mem_ker, polynomialLaplacian, LinearMap.sum_apply,
        LinearMap.comp_apply]
  · intro k
    simp only [su2HarmonicCharacter, KPCompactHarmonic.rankOneCharacter,
      KPCompactHarmonic.symmetricPowerTrace, mul_zero, pow_zero, div_one, star_one,
      one_mul, Nat.cast_one, zero_add, polynomialCompactRestriction,
      LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.eval_C]
    exact (integral_mul_left_eq_self
      (fun t => MvPolynomial.eval (compactSphereCoordinate t) q) k).symm

theorem polynomial_character_convolution_realization_of_projection
    (μ : Measure ComplexSU2) (ℓ : ℕ) (q : MvPolynomial (Fin 3) ℂ)
    (hprojection : ∀ (I : Finset ℕ) (h : ℕ → MvPolynomial (Fin 3) ℂ),
      (∀ ℓ' ∈ I, h ℓ' ∈ harmonicPolynomials ℓ') → ∀ k : ComplexSU2,
        (((2 * ℓ + 1 : ℕ) : ℂ) *
          ∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
            (∑ ℓ' ∈ I, polynomialCompactRestriction (h ℓ') (k * t)) ∂μ) =
          if ℓ ∈ I then polynomialCompactRestriction (h ℓ) k else 0) :
    ∃ p : MvPolynomial (Fin 3) ℂ, p ∈ harmonicPolynomials ℓ ∧
      ∀ k : ComplexSU2,
        polynomialCompactRestriction p k =
          ((2 * ℓ + 1 : ℕ) : ℂ) *
            ∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
              polynomialCompactRestriction q (k * t) ∂μ := by
  classical
  obtain ⟨I, h, hh, hspan⟩ :=
    ComplexFractionalInverse.FiniteFischerRaw.unit_radius_spanning q
  refine ⟨if hℓ : ℓ ∈ I then h ℓ else 0, ?_, ?_⟩
  · split
    · exact hh ℓ ‹ℓ ∈ I›
    · exact Submodule.zero_mem _
  · intro k
    have hcoord := compactSphereCoordinate_is_real_unit k
    have hreal (t : ComplexSU2) :
        polynomialCompactRestriction q (k * t) =
          ∑ ℓ' ∈ I, polynomialCompactRestriction (h ℓ') (k * t) := by
      have hu := (compactSphereCoordinate_is_real_unit (k * t)).2
      have hq := hspan (fun i => ((compactSphereCoordinate (k * t) i).re : ℝ)) hu
      have he : (fun i => (((compactSphereCoordinate (k * t) i).re : ℝ) : ℂ)) =
          compactSphereCoordinate (k * t) :=
        ((compactSphereCoordinate_is_real_unit (k * t)).1).symm
      rw [he] at hq
      simpa only [polynomialCompactRestriction, LinearMap.coe_mk, AddHom.coe_mk] using hq
    rw [show (fun t : ComplexSU2 => star (su2HarmonicCharacter ℓ t) *
          polynomialCompactRestriction q (k * t)) =
        (fun t : ComplexSU2 => star (su2HarmonicCharacter ℓ t) *
          (∑ ℓ' ∈ I, polynomialCompactRestriction (h ℓ') (k * t))) from
      funext fun t => by rw [hreal t]]
    rw [hprojection I h hh k]
    split
    · rfl
    · simp

theorem polynomial_character_convolution_realization (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (ℓ : ℕ) (q : MvPolynomial (Fin 3) ℂ) :
    ∃ p : MvPolynomial (Fin 3) ℂ, p ∈ harmonicPolynomials ℓ ∧
      ∀ k : ComplexSU2,
        polynomialCompactRestriction p k =
          ((2 * ℓ + 1 : ℕ) : ℂ) *
            ∫ t : ComplexSU2, star (su2HarmonicCharacter ℓ t) *
              polynomialCompactRestriction q (k * t) ∂μ := by
  by_cases hzero : ℓ = 0
  · subst ℓ
    exact polynomial_character_convolution_realization_zero μ hhaar q
  · exact polynomial_character_convolution_realization_of_projection μ ℓ q
      (harmonic_character_projection μ hhaar hprob ℓ)

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CompactPolynomial

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.CharacterAverageOrbitClosure
section






namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise

private lemma lower_zero : lowerUnipotent 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]
private lemma eval_one_bound (s : ℝ) (f : PrincipalSeries s) : ‖f 1‖ ≤ chartSeminorm s 0 f := by
  have hc : Continuous (fun u : ℂ => ‖infinityCoordinate f u‖) := f.property.2.2.continuous.norm
  have hb := (isCompact_closedBall (0 : ℂ) 1).image hc
  have hh : ‖infinityCoordinate f 0‖ ≤ sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1) := by
    apply le_csSup hb.bddAbove
    exact ⟨0, by simp, rfl⟩
  change ‖f 1‖ ≤ chartSeminormValue s 0 f
  simpa only [chartSeminormValue, norm_iteratedFDeriv_zero, infinityCoordinate, lower_zero] using hh.trans (le_max_right
    (sSup ((fun x : ℂ => ‖openCoordinate f x‖) '' Metric.closedBall 0 1))
    (sSup ((fun u : ℂ => ‖infinityCoordinate f u‖) '' Metric.closedBall 0 1)))
private lemma eval_one_cont (s : ℝ) : Continuous (fun f : PrincipalSeries s => f 1) := by
  let e : PrincipalSeries s →ₗ[ℂ] ℂ :=
    { toFun := fun f => f 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply WithSeminorms.continuous_normedSpace_rng ℂ (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩) e
  refine ⟨{0}, 1, ?_⟩
  intro f
  simpa [e] using eval_one_bound s f
private lemma eval_cont (s : ℝ) (g : ComplexGL2) : Continuous (fun f : PrincipalSeries s => f g) := by
  have h := (eval_one_cont s).comp ((pi_continuous s).comp
    (continuous_const.prodMk continuous_id : Continuous (fun f : PrincipalSeries s => (Matrix.ProjGenLinGroup.mk g, f))))
  convert h using 1
  ext f
  change f g = f (1 * g)
  rw [one_mul]
private lemma su2_embed_cont : Continuous complexSU2Embedding := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · have he (k : ComplexSU2) : (↑(complexSU2Embedding k)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hk : complexSU2Embedding k⁻¹ = (complexSU2Embedding k)⁻¹ := map_inv _ _
      rw [← hk]
      rfl
    simp_rw [he]
    exact continuous_subtype_val.star
private lemma proj_cont : Continuous (Matrix.ProjGenLinGroup.mk : ComplexGL2 → ComplexPGL2) :=
  continuous_coinduced_rng
private lemma char_cont (ℓ : ℕ) : Continuous (su2HarmonicCharacter ℓ) := by
  let u : ComplexSU2 → KPCompactHarmonic.U2 := fun k => ⟨k.val, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩
  have hc : Continuous u := continuous_subtype_val.subtype_mk _
  have ht (n : ℕ) : Continuous (fun k : ComplexSU2 => KPCompactHarmonic.symmetricPowerTrace n (u k)) := by
    induction n using Nat.twoStepInduction with
    | zero => exact continuous_const
    | one => exact (by fun_prop : Continuous (fun k : ComplexSU2 => Matrix.trace k.val))
    | more n h0 h1 =>
      change Continuous (fun k => Matrix.trace k.val * KPCompactHarmonic.symmetricPowerTrace (n+1) (u k) - Matrix.det k.val * KPCompactHarmonic.symmetricPowerTrace n (u k))
      exact ((show Continuous (fun k : ComplexSU2 => Matrix.trace k.val) by fun_prop).mul h1).sub
        ((show Continuous (fun k : ComplexSU2 => Matrix.det k.val) by fun_prop).mul h0)
  have hd (k : ComplexSU2) : Matrix.det k.val = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  have he : su2HarmonicCharacter ℓ =
      fun k => KPCompactHarmonic.symmetricPowerTrace (2*ℓ) (u k) := by
    funext k
    simp [su2HarmonicCharacter, KPCompactHarmonic.rankOneCharacter, hd k, u]
  rw [he]
  exact ht _

open MeasureTheory
private lemma compact_average_mem (s : ℝ) (μ : Measure ComplexSU2)
    [IsProbabilityMeasure μ] (F : ComplexSU2 → PrincipalSeries s)
    (hc : Continuous F) (v : PrincipalSeries s)
    (hint : ∀ g, Integrable (fun k => F k g) μ)
    (hv : ∀ g, v g = ∫ k, F k g ∂μ) :
    v ∈ closure (convexHull ℝ (Set.range F)) := by
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  letI : IsUniformAddGroup (PrincipalSeries s) := isUniformAddGroup_of_addCommGroup
  letI : T2Space (PrincipalSeries s) := principalSeries_t2 s
  letI : CompleteSpace (PrincipalSeries s) := principalSeries_complete s
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  letI : ContinuousSMul ℝ (PrincipalSeries s) := ⟨by
    have h := (continuous_smul : Continuous (fun p : ℂ × PrincipalSeries s => p.1 • p.2)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
    exact h⟩
  letI : LocallyConvexSpace ℝ (PrincipalSeries s) := principalSeries_locallyConvex s
  let C := closure (convexHull ℝ (Set.range F))
  have hCc : IsCompact C := ((isCompact_range hc).totallyBounded.convexHull.closure).isCompact_of_isComplete isClosed_closure.isComplete
  have hCv : Convex ℝ C := (convex_convexHull ℝ (Set.range F)).closure
  have hCF (k : ComplexSU2) : F k ∈ C := subset_closure (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have hfin (u : Finset ComplexGL2) : (C ∩ ⋂ g ∈ u, {w : PrincipalSeries s | w g = v g}).Nonempty := by
    let E : PrincipalSeries s →ₗ[ℝ] (u → ℂ) :=
      { toFun := fun w g => w g.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hec : Continuous E := continuous_pi fun g => eval_cont s g.val
    have hei : Integrable (fun k => E (F k)) μ := integrable_pi_iff.mpr (fun g => hint g.val)
    have hex : (∫ k, E (F k) ∂μ) ∈ E '' C :=
      (hCv.linear_image E).integral_mem (hCc.image hec).isClosed
        (Filter.Eventually.of_forall fun k => ⟨F k, hCF k, rfl⟩) hei
    obtain ⟨w, hwC, hw⟩ := hex
    refine ⟨w, hwC, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro g hg
    have hg' := congrFun hw ⟨g, hg⟩
    have hi := (ContinuousLinearMap.proj (R := ℝ) (i := (⟨g, hg⟩ : u))).integral_comp_comm hei
    change w g = (∫ k, E (F k) ∂μ) ⟨g, hg⟩ at hg'
    have hival : (∫ k, E (F k) ∂μ) ⟨g, hg⟩ = ∫ k, F k g ∂μ := hi.symm
    rw [hival] at hg'
    exact hg'.trans (hv g).symm
  obtain ⟨w, hwC, hw⟩ := hCc.inter_iInter_nonempty
    (fun g => {w : PrincipalSeries s | w g = v g})
    (fun g => isClosed_eq (eval_cont s g) continuous_const) hfin
  have he : w = v := by
    apply Subtype.ext
    funext g
    exact Set.mem_iInter.mp hw g
  exact he ▸ hwC

theorem character_average_mem_orbit_closure (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (ℓ : ℕ) (f v : PrincipalSeries s)
    (hint : ∀ g, Integrable (fun k : ComplexSU2 =>
      star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k)) μ)
    (hv : ∀ g, v g = characterAverage s μ ℓ f g) :
    v ∈ closure ((Submodule.span ℂ
      (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))) : Set (PrincipalSeries s)) := by
  letI : IsProbabilityMeasure μ := hprob
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  let d : ℂ := ((2 * ℓ + 1 : ℕ) : ℂ)
  let F : ComplexSU2 → PrincipalSeries s := fun k =>
    (d * star (su2HarmonicCharacter ℓ k)) •
      KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k)) f
  have hFc : Continuous F :=
    (continuous_const.mul (char_cont ℓ).star).smul
      ((pi_continuous s).comp
        ((proj_cont.comp su2_embed_cont).prodMk continuous_const))
  have hFe (k : ComplexSU2) (g : ComplexGL2) :
      F k g = d * (star (su2HarmonicCharacter ℓ k) *
        f (g * complexSU2Embedding k)) := by
    change (d * star (su2HarmonicCharacter ℓ k)) *
      f (g * complexSU2Embedding k) = _
    exact mul_assoc _ _ _
  have hFi (g : ComplexGL2) : Integrable (fun k => F k g) μ := by
    simp_rw [hFe]
    exact (hint g).const_mul d
  have hFv (g : ComplexGL2) : v g = ∫ k, F k g ∂μ := by
    rw [hv g, characterAverage_formula]
    simp_rw [hFe]
    exact (integral_const_mul d _).symm
  have hm := compact_average_mem s μ F hFc v hFi hFv
  let S := Submodule.span ℂ
    (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))
  have hFS : Set.range F ⊆ (S : Set (PrincipalSeries s)) := by
    rintro _ ⟨k, rfl⟩
    apply S.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨Matrix.ProjGenLinGroup.mk (complexSU2Embedding k), ⟨k, rfl⟩⟩, rfl⟩
  have hCS : convexHull ℝ (Set.range F) ⊆ (S : Set (PrincipalSeries s)) :=
    convexHull_min hFS (S.restrictScalars ℝ).convex
  exact closure_mono hCS hm

end DedekindZetaZeroFree.KPCplxHarmonicExtraction

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Cubic.ExceptionalImagesAndDualWhittaker
section






set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped MonoidAlgebra
namespace DedekindZetaZeroFree.KPRankOneShellRepair.ActualSourcePredicates
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPLocalJacquetImage KPRankOneShellRepair
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

local instance plusAdd : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
local instance minusAdd : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance

local instance reverseImageAdd :
    AddCommGroup (actualCanonicalReverseMap F ζ hζ q S P μ hμ).range.toSubmodule :=
  Submodule.addCommGroup _

private theorem actual_simple_of_length_two {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (h : Module.length R M = 2) (N : Submodule R M)
    [Nontrivial N] (hN : N ≠ ⊤) : IsSimpleModule R N := by
  have hf : IsFiniteLength R M := Module.length_ne_top_iff.mp (by rw [h]; norm_num)
  obtain ⟨hn, ha⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hf
  letI := hn
  letI := ha
  apply Module.length_eq_one_iff.mp
  have hl := Submodule.length_lt hN
  rw [h] at hl
  have hp := Module.length_pos (R := R) (M := N)
  exact le_antisymm (by simpa using hl) (ENat.one_le_iff_ne_zero.mpr hp.ne')

private theorem actual_irreducible_of_length_two {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V)
    (h : Module.length ℂ[G] ρ.asModule = 2) (S : Subrepresentation ρ)
    [Nontrivial S.toSubmodule] (hS : S ≠ ⊤) : S.toRepresentation.IsIrreducible := by
  let i : S.toRepresentation.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let j := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i
  have hj : Function.Injective j := Subtype.val_injective
  have hN : j.range ≠ ⊤ := by
    intro he
    apply hS
    apply top_unique
    intro v _
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp he v
    exact hx ▸ x.property
  letI : Nontrivial S.toRepresentation.asModule := inferInstanceAs (Nontrivial S.toSubmodule)
  letI : Nontrivial j.range := (LinearEquiv.ofInjective j hj).symm.toEquiv.nontrivial
  have hs := actual_simple_of_length_two h j.range hN
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  apply Module.length_eq_one_iff.mp
  rw [(LinearEquiv.ofInjective j hj).length_eq]
  exact Module.length_eq_one_iff.mpr hs

private theorem actual_image_simple {G V W : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap ρ)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hcomp : g.toLinearMap.comp f.toLinearMap = 0)
    (h : Module.length ℂ[G] σ.asModule = 2) :
    Nontrivial f.range.toSubmodule ∧ f.range.toRepresentation.IsIrreducible := by
  have hf' : f.toLinearMap ≠ 0 := fun he => hf (Representation.IntertwiningMap.ext he)
  haveI : Nontrivial f.range.toSubmodule :=
    Submodule.nontrivial_iff_ne_bot.mpr (by
      change f.toLinearMap.range ≠ ⊥
      exact fun he => hf' (LinearMap.range_eq_bot.mp he))
  have hp : f.range ≠ ⊤ := by
    intro he
    apply hg
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    have hw : w ∈ f.range := by rw [he]; trivial
    obtain ⟨v, rfl⟩ := hw
    exact LinearMap.congr_fun hcomp v
  exact ⟨inferInstance, actual_irreducible_of_length_two σ h f.range hp⟩

theorem actual_images_irreducible_of_length :
    ActualImageAlgebra.NonzeroIrreducible (actualCanonicalForwardMap F ζ hζ q S P μ hμ) ∧
    ActualImageAlgebra.NonzeroIrreducible (actualCanonicalReverseMap F ζ hζ q S P μ hμ) := by
  have hn := actual_zero_maps_nonzero F ζ hζ q S P μ hμ
  have hc := actual_zero_opposite_compositions F ζ hζ q S P μ hμ
  have hl := actual_principal_series_length_two F ζ hζ q S P
  exact ⟨actual_image_simple (IPlus S.borel P) (IMinus S.borel P) _ _ hn.1 hn.2 hc.2 hl.2,
    actual_image_simple (IMinus S.borel P) (IPlus S.borel P) _ _ hn.2 hn.1 hc.1 hl.1⟩

end DedekindZetaZeroFree.KPRankOneShellRepair.ActualSourcePredicates

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ArchimedeanFiniteProduct
section








section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting
open NumberField
open scoped Classical
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def insertion (g : ActualQuotient.ArchGroup F) : ActualQuotient.actualCover F ζ hζ :=
  ((Finset.univ : Finset (InfinitePlace F)).toList.map fun v =>
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inl v)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom (g v).out)))).prod

 def rawSection (v : InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ →* KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v) where
 toFun g := KPLocalCover.sectionMap F ζ hζ (Sum.inl v) (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom g)
 map_one' := by simp [KPLocalCover.sectionMap]; rfl
 map_mul' := by
  intro g h
  change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
  congr 1
  · simp
  · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]
theorem scalar_killed (v : InfinitePlace F) (u : ℂˣ) :
 KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v) (rawSection F ζ hζ v (Matrix.GeneralLinearGroup.scalar (Fin 2) u))) = 1 := by
 obtain ⟨j, _, _, hj⟩ := KPAdelicCoverRestrictedProduct.local_pgl_injection F ζ hζ (Sum.inl v)
 rw [← hj]
 have h : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl v) (rawSection F ζ hζ v (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom u, ?_⟩
  simp [rawSection, KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift, KPScalarSplitCentral.scalarMatrix, Matrix.GeneralLinearGroup.map_scalar]
 rw [h, map_one]
 def localHom (v : InfinitePlace F) : Matrix.ProjGenLinGroup (Fin 2) ℂ →* ActualQuotient.actualCover F ζ hζ :=
 Matrix.ProjGenLinGroup.lift
  ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
   ((KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)).comp (rawSection F ζ hζ v)))
  (by ext u; exact scalar_killed F ζ hζ v u)
private theorem localHom_out (v : InfinitePlace F) (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
 localHom F ζ hζ v g = KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v) (rawSection F ζ hζ v g.out)) := by
 conv_lhs => rw [← Quotient.out_eq g]
 rfl
private theorem local_commute : Pairwise (fun v w : InfinitePlace F => ∀ g h, Commute (localHom F ζ hζ v g) (localHom F ζ hζ w h)) := by
 intro v w hvw g h
 rw [localHom_out, localHom_out]
 apply Commute.map _ (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
 apply Commute.map _ (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)
 change Commute (KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl v) _) (KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl w) _)
 apply DFunLike.coe_injective
 exact Pi.mulSingle_commute (Sum.inl_injective.ne hvw) _ _

theorem insertion_hom :
    ∃ s : ActualQuotient.ArchGroup F →* ActualQuotient.actualCover F ζ hζ,
      ∀ a, s a = insertion F ζ hζ a := by
  let s := MonoidHom.noncommPiCoprod (localHom F ζ hζ) (local_commute F ζ hζ)
  refine ⟨s, ?_⟩
  intro a
  rw [MonoidHom.noncommPiCoprod_apply]
  have hn := Finset.noncommProd_toFinset (Finset.univ : Finset (InfinitePlace F)).toList
    (fun v => localHom F ζ hζ v (a v))
    (by intro v hv w hw h; exact local_commute F ζ hζ h _ _)
    (Finset.nodup_toList _)
  simpa [insertion, localHom_out, rawSection] using hn

end DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting
open NumberField KPAdelicCoverRestrictedProduct
open scoped Classical NumberField
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem centre_finite : (pglCentralInjection F ζ hζ).range ≤
    ActualQuotient.finiteSubgroup F ζ hζ := by
  obtain ⟨I, hI, hIm⟩ := Ring.exists_maximal_of_not_isField (RingOfIntegers.not_isField F)
  let q : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨I, hIm.isPrime, hI⟩
  rintro c ⟨ε, rfl⟩
  refine Subgroup.mem_map.mpr ⟨localToRestricted F ζ hζ (Sum.inr q)
    (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) ε), ?_, ?_⟩
  · intro w
    exact RestrictedProduct.mulSingle_eq_of_ne (compact F ζ hζ) _ (by simp)
  · change scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q)
      (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) ε)) = _
    rw [localInjection_central]
    rfl

private theorem gl_ext {a b : AdelicGL2 F}
    (h : ∀ v, matrixEval F v a = matrixEval F v b) : a = b := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Prod.ext
  · funext w
    exact congrArg (fun g : KPLocalCover.LocalGL2 F (Sum.inl w) => g i j) (h (Sum.inl w))
  · apply RestrictedProduct.ext
    intro q
    exact congrArg (fun g : KPLocalCover.LocalGL2 F (Sum.inr q) => g i j) (h (Sum.inr q))

theorem arch_kernel_le_finite :
    (ActualQuotient.archProjection F ζ hζ).ker ≤ ActualQuotient.finiteSubgroup F ζ hζ := by
  intro c hc
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) c
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (M F ζ hζ) a
  have hs : ∀ w : InfinitePlace F, ∃ u : w.Completionˣ,
      (x (Sum.inl w)).g = Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    intro w
    have hw := congrFun hc w
    change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (adeleEval F (Sum.inl w))) (restrictedProjection F ζ hζ x)) = 1 at hw
    rw [Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply] at hw
    change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
      (matrixEval F (Sum.inl w) (restrictedProjection F ζ hζ x))) = 1 at hw
    rw [restrictedProjection_eval] at hw
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar] at hw
    obtain ⟨u, hu⟩ := hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    refine ⟨Units.map e.symm.toRingHom u, ?_⟩
    change Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      Matrix.GeneralLinearGroup.map e.toRingHom (x (Sum.inl w)).g at hu
    have he := congrArg (Matrix.GeneralLinearGroup.map e.symm.toRingHom) hu
    rw [Matrix.GeneralLinearGroup.map_scalar] at he
    have hi : Matrix.GeneralLinearGroup.map e.symm.toRingHom
        (Matrix.GeneralLinearGroup.map e.toRingHom (x (Sum.inl w)).g) = (x (Sum.inl w)).g := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      simp [Matrix.GeneralLinearGroup.map_apply]
    rw [hi] at he
    exact he.symm
  choose s hs using hs
  let z : Ideles F :=
    ⟨(fun w => (s w).val, 1), (fun w => (s w).inv, 1),
      by
        apply Prod.ext
        · funext w; exact (s w).val_inv
        · change (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) * 1 = 1; exact one_mul _,
      by
        apply Prod.ext
        · funext w; exact (s w).inv_val
        · change (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) * 1 = 1; exact one_mul _⟩
  have hz (w : InfinitePlace F) : Units.map (adeleEval F (Sum.inl w)) z = s w := by
    apply Units.ext
    rfl
  let y := x * (scalarTuple F ζ hζ z)⁻¹
  have hy (w : InfinitePlace F) : (y (Sum.inl w)).g = 1 := by
    change KPLocalCover.projection F ζ hζ (Sum.inl w) (y (Sum.inl w)) = 1
    change KPLocalCover.projection F ζ hζ (Sum.inl w)
      (x (Sum.inl w) * (scalarCoordinates F ζ hζ z (Sum.inl w))⁻¹) = 1
    rw [map_mul, map_inv]
    change (x (Sum.inl w)).g *
      (KPLocalCover.projection F ζ hζ (Sum.inl w)
        (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w)
          (Units.map (adeleEval F (Sum.inl w)) z)))⁻¹ = 1
    rw [KPScalarSplitCentral.projection_scalarHom, hz, hs]
    exact mul_inv_cancel _
  let t : RestrictedCover F ζ hζ := ⟨fun v => match v with
    | Sum.inl _ => 1
    | Sum.inr q => y (Sum.inr q), by
      filter_upwards [y.property] with v hv
      cases v with
      | inl w => exact (compact F ζ hζ (Sum.inl w)).one_mem
      | inr q => exact hv⟩
  have ht : t ∈ ActualQuotient.finiteTuples F ζ hζ := by intro w; rfl
  have hp : restrictedProjection F ζ hζ y = restrictedProjection F ζ hζ t := by
    apply gl_ext F
    intro v
    rw [restrictedProjection_eval, restrictedProjection_eval]
    cases v with
    | inl w => change (y (Sum.inl w)).g = 1; exact hy w
    | inr q => rfl
  have hk : amalgamation F ζ hζ y * (amalgamation F ζ hζ t)⁻¹ ∈
      (projection F ζ hζ).ker := by
    change projection F ζ hζ (_ * _⁻¹) = 1
    rw [map_mul, map_inv, projection_amalgamation, projection_amalgamation, hp]
    exact mul_inv_cancel _
  rw [← range_centralInjection_eq_ker] at hk
  obtain ⟨ε, hε⟩ := hk
  have hscalar : scalarQuotient F ζ hζ (scalarHom F ζ hζ z) = 1 := by
    exact (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
  have hxy : scalarQuotient F ζ hζ (amalgamation F ζ hζ y) =
      scalarQuotient F ζ hζ (amalgamation F ζ hζ x) := by
    change scalarQuotient F ζ hζ (amalgamation F ζ hζ (x * (scalarTuple F ζ hζ z)⁻¹)) = _
    rw [map_mul, map_inv, map_mul, map_inv]
    change scalarQuotient F ζ hζ (amalgamation F ζ hζ x) *
      (scalarQuotient F ζ hζ (scalarHom F ζ hζ z))⁻¹ = _
    rw [hscalar, inv_one, mul_one]
  have heq : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) =
      pglCentralInjection F ζ hζ ε * scalarQuotient F ζ hζ (amalgamation F ζ hζ t) := by
    rw [← hxy]
    have he := congrArg (scalarQuotient F ζ hζ) hε
    simp only [map_mul, map_inv] at he
    change pglCentralInjection F ζ hζ ε = _ at he
    exact (eq_mul_inv_iff_mul_eq.mp he).symm
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ x) ∈ _
  rw [heq]
  exact (ActualQuotient.finiteSubgroup F ζ hζ).mul_mem
    (centre_finite F ζ hζ ⟨ε, rfl⟩) (Subgroup.mem_map.mpr ⟨t, ht, rfl⟩)

end DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting

theorem commuting_split_product
    {A G : Type*} [Group A] [Group G]
    [TopologicalSpace A] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup G]
    (p : G →* A) (s : A →* G) (H : Subgroup G)
    (hp : Continuous p) (hs : Continuous s)
    (hsec : ∀ a, p (s a) = a) (hker : p.ker = H)
    (hcomm : ∀ a (h : H), Commute (s a) (h : G)) :
    ∃ e : (A × H) ≃ₜ* G,
      (∀ a h, e (a, h) = s a * h) ∧
      (∀ g, (e.symm g).1 = p g) := by
  have hH : ∀ h : H, p (h : G) = 1 := by
    intro h
    have hm : (h : G) ∈ p.ker := by rw [hker]; exact h.property
    exact hm
  let r : G → H := fun g => ⟨(s (p g))⁻¹ * g, by
    rw [← hker]
    change p ((s (p g))⁻¹ * g) = 1
    simp only [map_mul, map_inv, hsec, inv_mul_cancel]⟩
  let e : (A × H) ≃ₜ* G :=
    { toFun := fun x => s x.1 * x.2
      invFun := fun g => (p g, r g)
      left_inv := by
        intro x
        apply Prod.ext
        · simp only [map_mul, hsec, hH, mul_one]
        · apply Subtype.ext
          change (s (p (s x.1 * (x.2 : G))))⁻¹ * (s x.1 * (x.2 : G)) = x.2
          simp only [map_mul, hsec, hH, mul_one, inv_mul_cancel_left]
      right_inv := by
        intro g
        change s (p g) * ((s (p g))⁻¹ * g) = g
        simp only [mul_inv_cancel_left]
      map_mul' := by
        intro x y
        change s (x.1 * y.1) * ((x.2 : G) * (y.2 : G)) =
          (s x.1 * (x.2 : G)) * (s y.1 * (y.2 : G))
        rw [map_mul]
        exact ((hcomm y.1 x.2).symm.mul_mul_mul_comm (s x.1) (y.2 : G)).symm
      continuous_toFun := (hs.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
      continuous_invFun := hp.prodMk
        (((hs.comp hp).inv.mul continuous_id).subtype_mk _) }
  exact ⟨e, fun _ _ => rfl, fun _ => rfl⟩

end DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem insertion_commutes_finite (a : ActualQuotient.ArchGroup F)
    (h : ActualQuotient.finiteSubgroup F ζ hζ) :
    Commute (insertion F ζ hζ a) (h : ActualQuotient.actualCover F ζ hζ) := by
  classical
  obtain ⟨g, hg, hge⟩ := Subgroup.mem_map.mp h.property
  change ∀ w : NumberField.InfinitePlace F, g (Sum.inl w) = 1 at hg
  rw [← hge]
  unfold insertion
  apply Commute.list_prod_left
  intro x hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  change Commute
    (((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))
      (KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ (Sum.inl v) _))
    (((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)) g)
  apply Commute.map
  change _ * g = g * _
  apply RestrictedProduct.ext
  intro w
  cases w with
  | inl w => simp [hg w]
  | inr q =>
    simp [KPAdelicCoverRestrictedProduct.localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply]

end DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting
open NumberField
open scoped Classical
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem local_insertion_continuous (w : InfinitePlace F) :
    Continuous (fun g : Matrix.ProjGenLinGroup (Fin 2) ℂ =>
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl w)
          (KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
            (Matrix.GeneralLinearGroup.map
              (InfinitePlace.Completion.ringEquivComplexOfIsComplex
                (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom g.out)))) := by
  letI := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI := KPAdelicCoverRestrictedProduct.pglLocalTopology F ζ hζ
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  let s : Matrix.GeneralLinearGroup (Fin 2) ℂ →*
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) := {
    toFun := fun g => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
      (Matrix.GeneralLinearGroup.map e.symm.toRingHom g)
    map_one' := by
      simp only [map_one]
      rfl
    map_mul' := by
      intro g h
      change KPLocalCover.CubicGL2Raw.mk _ 1 =
        KPLocalCover.CubicGL2Raw.mk _
          (1 * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) _ _)
      rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
      simp only [one_mul, map_mul, KPLocalCover.sectionMap_g] }
  have hs : Continuous s := by
    apply continuous_induced_rng.mpr
    change Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ =>
      (Matrix.GeneralLinearGroup.map e.symm.toRingHom g, (1 : rootsOfUnity 3 F)))
    exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.continuous.generalLinearGroup_map.prodMk
        continuous_const
  obtain ⟨j, _, hj, hformula⟩ :=
    KPAdelicCoverRestrictedProduct.local_pgl_injection F ζ hζ (Sum.inl w)
  let t := j.comp ((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)).comp s)
  have ht : Continuous t := hj.comp (QuotientGroup.continuous_mk.comp hs)
  have hk : Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) ≤ t.ker := by
    intro g hg
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨u, rfl⟩ := hg
    have hscalar : s (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
        KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w)
          (Units.map e.symm.toRingHom u) := by
      simp [s, Matrix.GeneralLinearGroup.map_scalar,
        KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
        KPScalarSplitCentral.scalarMatrix]
    change j (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
      (s (Matrix.GeneralLinearGroup.scalar (Fin 2) u))) = 1
    rw [hscalar]
    have hz : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
        (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w)
          (Units.map e.symm.toRingHom u)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    rw [hz, map_one]
  let l := QuotientGroup.lift (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)) t hk
  have hl : Continuous l :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ht
  change Continuous (fun g : Matrix.ProjGenLinGroup (Fin 2) ℂ => l g) at hl
  apply hl.congr
  intro g
  calc
    l g = l (Matrix.ProjGenLinGroup.mk g.out) :=
      congrArg l (Quotient.out_eq g).symm
    _ = _ := hformula _

theorem splitting_maps_continuous :
    Continuous (insertion F ζ hζ) ∧
      Continuous (ActualQuotient.archProjection F ζ hζ) := by
  constructor
  · letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
    apply continuous_list_prod
    intro w hw
    exact (local_insertion_continuous F ζ hζ w).comp (continuous_apply w)
  · have hp : Continuous (KPAdelicCoverRestrictedProduct.projection F ζ hζ) :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (KPAdelicCoverRestrictedProduct.restrictedProjection_continuous F ζ hζ)
    have hpg : Continuous (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ) :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp hp)
    have ha : Continuous (ActualQuotient.glArchProjection F ζ hζ) := by
      apply continuous_pi
      intro w
      apply QuotientGroup.continuous_mk.comp
      apply Continuous.generalLinearGroup_map
      exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).continuous.comp
          ((continuous_apply w).comp continuous_fst)
    have hdesc : Continuous (QuotientGroup.lift
        (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
        (ActualQuotient.glArchProjection F ζ hζ)
        (by
          intro g hg
          obtain ⟨u, rfl⟩ := hg
          ext w
          change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
            (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
          rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar])) :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ha
    exact hdesc.comp hpg

end DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem projective_t2 : T2Space (Matrix.ProjGenLinGroup (Fin 2) ℂ) := by
  have he : (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) =
      ⋂ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, {h | g * h = h * g} := by
    ext h
    simp [Subgroup.mem_center_iff]
  haveI : IsClosed (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) := by
    rw [he]
    exact isClosed_iInter (fun g => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const))
  exact inferInstanceAs (T2Space (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
    Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))

private theorem finite_le_kernel : ActualQuotient.finiteSubgroup F ζ hζ ≤
    (ActualQuotient.archProjection F ζ hζ).ker := by
  rintro c ⟨x, hx, rfl⟩
  change ActualQuotient.archProjection F ζ hζ
    (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) = 1
  ext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (restrictedProjection F ζ hζ x)) = 1
  rw [Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (matrixEval F (Sum.inl w) (restrictedProjection F ζ hζ x))) = 1
  rw [restrictedProjection_eval, hx w]
  simp

theorem finite_factor_locallyCompact :
    LocallyCompactSpace (ActualQuotient.finiteSubgroup F ζ hζ) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := projective_t2
  have hker : (ActualQuotient.archProjection F ζ hζ).ker =
      ActualQuotient.finiteSubgroup F ζ hζ :=
    le_antisymm (arch_kernel_le_finite F ζ hζ) (finite_le_kernel F ζ hζ)
  apply IsClosed.locallyCompactSpace
  rw [← hker]
  exact isClosed_singleton.preimage (splitting_maps_continuous F ζ hζ).2

end DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AdelicSlicesRaw
open MeasureTheory Topology NumberField
open scoped Classical Pointwise NumberField ENNReal Matrix.Norms.Operator
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ActualCover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ

abbrev rationalSplit := KPRationalAdelicSplitting.rationalPGLHom F ζ hζ

abbrev rationalSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (rationalSplit F ζ hζ).range

abbrev X := _root_.Quotient (QuotientGroup.rightRel (rationalSubgroup F ζ hζ))

instance : MeasurableSpace (ActualCover F ζ hζ) := borel _

instance : MeasurableSpace (X F ζ hζ) := borel _

instance : BorelSpace (ActualCover F ζ hζ) := ⟨rfl⟩

instance : BorelSpace (X F ζ hζ) := ⟨rfl⟩

def finiteTuples : Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) where
  carrier := {g | ∀ w : NumberField.InfinitePlace F, g (Sum.inl w) = 1}
  one_mem' := by simp
  mul_mem' := by intro g h hg hh w; simp [hg w, hh w]
  inv_mem' := by intro g hg w; simp [hg w]

def finiteSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (finiteTuples F ζ hζ).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

abbrev FiniteLevel := CompactOpenLevel (finiteSubgroup F ζ hζ)

def levelSubgroup (U : FiniteLevel F ζ hζ) : Subgroup (ActualCover F ζ hζ) :=
  U.toOpenSubgroup.toSubgroup.map (finiteSubgroup F ζ hζ).subtype

abbrev centreMap := KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ

def rightSubgroup (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    Subgroup (ActualCover F ζ hζ) :=
  if geometric then levelSubgroup F ζ hζ U ⊔ (centreMap F ζ hζ).range
  else levelSubgroup F ζ hζ U

abbrev LevelSpace (U : FiniteLevel F ζ hζ) (geometric : Bool) :=
  DoubleCoset.Quotient (rationalSubgroup F ζ hζ : Set (ActualCover F ζ hζ))
    (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    TopologicalSpace (LevelSpace F ζ hζ U geometric) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient _))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    MeasurableSpace (LevelSpace F ζ hζ U geometric) := borel _

abbrev ArchGroup := NumberField.InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

instance : TopologicalSpace (ArchGroup F) := Pi.topologicalSpace

instance : MeasurableSpace (ArchGroup F) := borel _

def glArchProjection : KPAdelicCoverRestrictedProduct.AdelicGL2 F →* ArchGroup F where
  toFun g w := Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w))) g)
  map_one' := by ext w; simp
  map_mul' := by intro g h; ext w; simp

theorem scalars_le_arch_kernel : KPAdelicCoverRestrictedProduct.scalarSubgroup F ≤
    (glArchProjection F ζ hζ).ker := by
  rintro g ⟨u, rfl⟩
  change glArchProjection F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1
  ext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar]

def archProjection : ActualCover F ζ hζ →* ArchGroup F :=
  (QuotientGroup.lift (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (glArchProjection F ζ hζ) (scalars_le_arch_kernel F ζ hζ)).comp
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

def archimedeanInsertion (g : ArchGroup F) : ActualCover F ζ hζ :=
  ((Finset.univ : Finset (InfinitePlace F)).toList.map fun v =>
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inl v)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom (g v).out)))).prod

open KPAdelicCoverRestrictedProduct
theorem archProjection_restricted_eval (x : RestrictedCover F ζ hζ) (w : InfinitePlace F) :
  archProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) w =
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom (x (Sum.inl w)).g) := by
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (projection F ζ hζ (amalgamation F ζ hζ x))) = _
  rw [projection_amalgamation]
  rw [Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  rw [show Matrix.GeneralLinearGroup.map (adeleEval F (Sum.inl w))
    (restrictedProjection F ζ hζ x) = (x (Sum.inl w)).g from
      restrictedProjection_eval F ζ hζ x (Sum.inl w)]
private theorem splitting_local_arch (v w : InfinitePlace F) (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v)) :
 archProjection F ζ hζ (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v) g)) w =
 Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
 (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
 ((localToRestricted F ζ hζ (Sum.inl v) g (Sum.inl w)).g)) := by
 change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _ _) = _
 rw [Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
 congr 2
private theorem splitting_local_arch_same (v : InfinitePlace F) (a : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
 archProjection F ζ hζ (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v)
 (KPLocalCover.sectionMap F ζ hζ (Sum.inl v) (Matrix.GeneralLinearGroup.map
 (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom a.out)))) v = a := by
 rw [splitting_local_arch]
 change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
   ((RestrictedProduct.mulSingle (compact F ζ hζ) (Sum.inl v) _ (Sum.inl v)).g)) = a
 rw [RestrictedProduct.mulSingle_eq_same, KPLocalCover.sectionMap_g]
 have he : Matrix.GeneralLinearGroup.map
     (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ v)).toRingHom
     (Matrix.GeneralLinearGroup.map
       (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom a.out) = a.out := by
   apply Matrix.GeneralLinearGroup.ext
   intro i j
   simp [Matrix.GeneralLinearGroup.map_apply]
 rw [he]
 exact Quotient.out_eq a
private theorem splitting_local_arch_ne (v w : InfinitePlace F) (hne : v ≠ w)
 (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v)) :
 archProjection F ζ hζ (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v) g)) w = 1 := by
 rw [splitting_local_arch]
 change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
   ((RestrictedProduct.mulSingle (compact F ζ hζ) (Sum.inl v) g (Sum.inl w)).g)) = 1
 have h : (RestrictedProduct.mulSingle (compact F ζ hζ) (Sum.inl v) g (Sum.inl w)) = 1 :=
   RestrictedProduct.mulSingle_eq_of_ne' (compact F ζ hζ) g (by simpa using hne)
 rw [h]
 simp

theorem archProjection_archimedeanInsertion (a : ArchGroup F) : archProjection F ζ hζ (archimedeanInsertion F ζ hζ a) = a := by
 ext w
 let f : InfinitePlace F → ActualCover F ζ hζ := fun v =>
   scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v)
     (KPLocalCover.sectionMap F ζ hζ (Sum.inl v) (Matrix.GeneralLinearGroup.map
       (InfinitePlace.Completion.ringEquivComplexOfIsComplex
         (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom (a v).out)))
 let p : ActualCover F ζ hζ →* Matrix.ProjGenLinGroup (Fin 2) ℂ :=
   (Pi.evalMonoidHom _ w).comp (archProjection F ζ hζ)
 change p ((Finset.univ.toList.map f).prod) = a w
 rw [map_list_prod]
 simp only [List.map_map, Function.comp_def]
 rw [List.prod_map_eq_pow_single w (fun v => p (f v)) (by
   intro v hv _
   exact splitting_local_arch_ne F ζ hζ v w hv _)]
 have hc : (Finset.univ : Finset (InfinitePlace F)).toList.count w = 1 := by
   exact List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)
 rw [hc, pow_one]
 exact splitting_local_arch_same F ζ hζ w (a w)

theorem centreMap_range_le_finiteSubgroup : (centreMap F ζ hζ).range ≤ finiteSubgroup F ζ hζ := by
 obtain ⟨I, hI, hIm⟩ := Ring.exists_maximal_of_not_isField (RingOfIntegers.not_isField F)
 let q : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨I, hIm.isPrime, hI⟩
 rintro c ⟨ε, rfl⟩
 refine Subgroup.mem_map.mpr ⟨localToRestricted F ζ hζ (Sum.inr q)
   (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) ε), ?_, ?_⟩
 · intro w
   exact RestrictedProduct.mulSingle_eq_of_ne (compact F ζ hζ) _ (by simp)
 · change scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q)
     (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) ε)) = _
   rw [localInjection_central]
   rfl

theorem finiteSubgroup_le_archProjection_ker : finiteSubgroup F ζ hζ ≤ (archProjection F ζ hζ).ker := by
 rintro c ⟨x, hx, rfl⟩
 change archProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) = 1
 ext w
 change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
   (restrictedProjection F ζ hζ x)) = 1
 rw [Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
 change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
   (matrixEval F (Sum.inl w) (restrictedProjection F ζ hζ x))) = 1
 rw [restrictedProjection_eval, hx w]
 simp

theorem actualArchFiniteSplitting :
    ∃ e : (ArchGroup F × finiteSubgroup F ζ hζ) ≃ₜ* ActualCover F ζ hζ,
      (∀ a h, e (a, h) = archimedeanInsertion F ζ hζ a * h) ∧
      (∀ g, (e.symm g).1 = archProjection F ζ hζ g) ∧
      (∀ a, archProjection F ζ hζ (archimedeanInsertion F ζ hζ a) = a) ∧
      (archProjection F ζ hζ).ker = finiteSubgroup F ζ hζ ∧
      (centreMap F ζ hζ).range ≤ finiteSubgroup F ζ hζ ∧
      LocallyCompactSpace (finiteSubgroup F ζ hζ) := by
  letI : IsTopologicalGroup (ActualCover F ζ hζ) :=
    (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
  obtain ⟨s, hs⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
  have hsraw : ∀ a, s a = archimedeanInsertion F ζ hζ a := hs
  have hker : (archProjection F ζ hζ).ker = finiteSubgroup F ζ hζ := by
    apply le_antisymm
    · exact RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ
    · exact finiteSubgroup_le_archProjection_ker F ζ hζ
  obtain ⟨hinsertion, hprojection⟩ :=
    RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ
  have hscont : Continuous s := by
    have heq : (s : ArchGroup F → ActualCover F ζ hζ) =
        RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ := funext hs
    rw [heq]
    exact hinsertion
  have hsec : ∀ a, archProjection F ζ hζ (s a) = a := by
    intro a
    rw [hsraw]
    exact archProjection_archimedeanInsertion F ζ hζ a
  have hcomm : ∀ a (h : finiteSubgroup F ζ hζ), Commute (s a) (h : ActualCover F ζ hζ) := by
    intro a h
    rw [hsraw]
    exact RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a h
  letI : IsTopologicalGroup (ArchGroup F) := inferInstanceAs
    (IsTopologicalGroup (NumberField.InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))
  obtain ⟨e, he, hep⟩ := RepresentationTheory.ArchFiniteSplitting.commuting_split_product
    (archProjection F ζ hζ) s (finiteSubgroup F ζ hζ)
    hprojection hscont hsec hker hcomm
  refine ⟨e, ?_, hep, archProjection_archimedeanInsertion F ζ hζ,
    hker, centreMap_range_le_finiteSubgroup F ζ hζ, ?_⟩
  · intro a h
    rw [he, hsraw]
  · exact RepresentationTheory.ArchFiniteSplitting.finite_factor_locallyCompact F ζ hζ

end DedekindZetaZeroFree.PGLComplex.AdelicSlicesRaw

end

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ProductHaarSliceTransport
section






noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AdelicSlicesRaw
open MeasureTheory Topology NumberField
open scoped Classical Pointwise NumberField ENNReal Matrix.Norms.Operator
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def quotientMap : ActualCover F ζ hζ → X F ζ hζ :=
  _root_.Quotient.mk _

def levelMap (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    ActualCover F ζ hζ → LevelSpace F ζ hζ U geometric :=
  DoubleCoset.mk (rationalSubgroup F ζ hζ) (rightSubgroup F ζ hζ U geometric)

def levelMeasure (μX : Measure (X F ζ hζ)) (U : FiniteLevel F ζ hζ)
    (geometric : Bool) : Measure (LevelSpace F ζ hζ U geometric) :=
  Measure.map (_root_.Quotient.lift (levelMap F ζ hζ U geometric) (by
    intro a b hab
    apply _root_.Quotient.sound
    obtain ⟨γ, hγ, hγeq⟩ : ∃ γ ∈ rationalSubgroup F ζ hζ, b = γ * a := by
      refine ⟨b * a⁻¹, ?_, by simp⟩
      exact QuotientGroup.rightRel_apply.mp hab
    exact DoubleCoset.rel_iff.mpr ⟨γ, hγ, 1,
      (rightSubgroup F ζ hζ U geometric).one_mem, by simpa using hγeq⟩)) μX

theorem productHaarTransport
    (μ : Measure (ActualCover F ζ hζ)) [μ.IsHaarMeasure]
    (μArch : Measure (ArchGroup F)) [μArch.IsHaarMeasure] :
    ∃ ν : Measure (finiteSubgroup F ζ hζ), ν.IsHaarMeasure ∧
      Measure.map (fun p : ArchGroup F × finiteSubgroup F ζ hζ =>
        archimedeanInsertion F ζ hζ p.1 * p.2) (μArch.prod ν) = μ := by
  obtain ⟨e, he, _, _, _, _, hLC⟩ := actualArchFiniteSplitting F ζ hζ
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI := hLC
  letI : BorelSpace (ArchGroup F) := ⟨rfl⟩
  letI : SecondCountableTopology (ArchGroup F × finiteSubgroup F ζ hζ) :=
    e.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (ArchGroup F) :=
    (isEmbedding_prodMkLeft (1 : finiteSubgroup F ζ hζ)).secondCountableTopology
  letI : SecondCountableTopology (finiteSubgroup F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : ArchGroup F)).secondCountableTopology
  letI : LocallyCompactSpace (ArchGroup F × finiteSubgroup F ζ hζ) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (ArchGroup F) :=
    (isOpenQuotientMap_fst (Y := finiteSubgroup F ζ hζ)).locallyCompactSpace
  letI : IsTopologicalGroup (ArchGroup F) := inferInstanceAs
    (IsTopologicalGroup (NumberField.InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ)))
  let ν₀ : Measure (finiteSubgroup F ζ hζ) := MeasureTheory.Measure.haar
  haveI : ν₀.IsHaarMeasure := inferInstance
  haveI : SFinite ν₀ := inferInstance
  haveI : SFinite μArch := inferInstance
  let μ₀ := Measure.map e (μArch.prod ν₀)
  let c := Measure.haarScalarFactor μ μ₀
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'
  letI : (c • ν₀).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul ν₀ hc
  refine ⟨c • ν₀, inferInstance, ?_⟩
  have heq : (fun p : ArchGroup F × finiteSubgroup F ζ hζ =>
      archimedeanInsertion F ζ hζ p.1 * p.2) = e := by
    funext p; exact (he p.1 p.2).symm
  rw [heq, Measure.prod_smul_right, Measure.map_smul]
  · exact (Measure.isMulLeftInvariant_eq_smul μ μ₀).symm
  · exact e.continuous.measurable.aemeasurable

namespace ProductHaarTransportProof
open Set Function
variable {G A : Type*} [_root_.Group G] [MulAction G A] [MeasurableSpace A]
  [Countable G] [MeasurableConstSMul G A]
  {μ : Measure A} [SMulInvariantMeasure G A μ]
lemma unfold_injective_slice {D S : Set A} (hD : IsFundamentalDomain G D μ)
    (hS : MeasurableSet S) (hd : Pairwise (Disjoint on fun g : G => g • S))
    (f : A → ℝ≥0∞) (hf : Measurable f) (hinv : ∀ (g : G) (x : A), f (g • x) = f x) :
    (∫⁻ x in S, f x ∂μ) = ∫⁻ x in (⋃ g : G, g • S) ∩ D, f x ∂μ := by
  rw [hD.setLIntegral_eq_tsum' f S]
  simp_rw [hinv]
  rw [← lintegral_iUnion₀ (fun g => (hS.nullMeasurableSet.smul g).inter hD.nullMeasurableSet)]
  · rw [iUnion_inter]
  · exact fun g k hne => ((hd hne).mono inter_subset_left inter_subset_left).aedisjoint
private lemma rightSubgroup_le_finite (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    rightSubgroup F ζ hζ U geometric ≤ finiteSubgroup F ζ hζ := by
  have hc := (actualArchFiniteSplitting F ζ hζ).choose_spec.2.2.2.2.1
  have hl : levelSubgroup F ζ hζ U ≤ finiteSubgroup F ζ hζ := by
    rintro _ ⟨u, hu, rfl⟩
    exact u.property
  cases geometric <;> simp only [rightSubgroup, Bool.false_eq_true, ↓reduceIte, sup_le_iff]
  · exact hl
  · exact ⟨hl, hc⟩
lemma slice_pairwise_disjoint
    (U : FiniteLevel F ζ hζ) (geometric : Bool) (h : finiteSubgroup F ζ hζ)
    (W : Set (ArchGroup F))
    (hinj : Function.Injective (fun y : W => levelMap F ζ hζ U geometric
      (archimedeanInsertion F ζ hζ y.val * h))) :
    Pairwise (Disjoint on fun γ : rationalSubgroup F ζ hζ =>
      γ • {g : ActualCover F ζ hζ | ∃ y ∈ W, ∃ k ∈ rightSubgroup F ζ hζ U geometric,
        g = archimedeanInsertion F ζ hζ y * h * k}) := by
  obtain ⟨e, he, _, ha, hker, _, _⟩ := actualArchFiniteSplitting F ζ hζ
  have hk (k : ActualCover F ζ hζ) (hk : k ∈ rightSubgroup F ζ hζ U geometric) :
      archProjection F ζ hζ k = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [hker]
    exact rightSubgroup_le_finite F ζ hζ U geometric hk
  have hh : archProjection F ζ hζ h = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [hker]
    exact h.property
  intro γ δ hne
  apply Set.disjoint_left.mpr
  intro g hg hd
  obtain ⟨s, ⟨y, hy, k, hkm, rfl⟩, hgs⟩ := hg
  obtain ⟨t, ⟨z, hz, l, hlm, rfl⟩, hgt⟩ := hd
  have heq : (γ : ActualCover F ζ hζ) * (archimedeanInsertion F ζ hζ y * h * k) =
      (δ : ActualCover F ζ hζ) * (archimedeanInsertion F ζ hζ z * h * l) := by
    exact hgs.trans hgt.symm
  have hlevel : levelMap F ζ hζ U geometric (archimedeanInsertion F ζ hζ y * h) =
      levelMap F ζ hζ U geometric (archimedeanInsertion F ζ hζ z * h) := by
    apply Quotient.sound
    apply DoubleCoset.rel_iff.mpr
    refine ⟨δ⁻¹ * γ, (rationalSubgroup F ζ hζ).mul_mem δ⁻¹.property γ.property,
      k * l⁻¹, (rightSubgroup F ζ hζ U geometric).mul_mem hkm
        ((rightSubgroup F ζ hζ U geometric).inv_mem hlm), ?_⟩
    have heq' := congrArg (fun g : ActualCover F ζ hζ => (δ : ActualCover F ζ hζ)⁻¹ * g * l⁻¹) heq
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel_right, mul_inv_cancel, mul_one] using heq'.symm
  have hyz : y = z := congrArg Subtype.val (hinj (a₁ := ⟨y, hy⟩) (a₂ := ⟨z, hz⟩) hlevel)
  have harch := congrArg (archProjection F ζ hζ) heq
  simp only [map_mul, ha, hh, hk k hkm, hk l hlm, mul_one] at harch
  rw [hyz] at harch
  have hγδ : archProjection F ζ hζ γ = archProjection F ζ hζ δ := mul_right_cancel harch
  have hi := ActualQuotient.actual_rational_arch_injective F ζ hζ
  exact hne (hi hγδ)
lemma slice_saturation (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (h : finiteSubgroup F ζ hζ) (W : Set (ArchGroup F)) :
    levelMap F ζ hζ U geometric ⁻¹'
      ((fun y : W => levelMap F ζ hζ U geometric
        (archimedeanInsertion F ζ hζ y.val * h)) '' Set.univ) =
      ⋃ γ : rationalSubgroup F ζ hζ,
        γ • {g : ActualCover F ζ hζ | ∃ y ∈ W, ∃ k ∈ rightSubgroup F ζ hζ U geometric,
          g = archimedeanInsertion F ζ hζ y * h * k} := by
  ext g
  constructor
  · rintro ⟨⟨y, hy⟩, _, heq⟩
    obtain ⟨γ, hγ, k, hk, hg⟩ := DoubleCoset.rel_iff.mp (Quotient.exact heq)
    exact mem_iUnion.mpr ⟨⟨γ, hγ⟩, ⟨archimedeanInsertion F ζ hζ y * h * k,
      ⟨y, hy, k, hk, rfl⟩, by simpa [mul_assoc] using hg.symm⟩⟩
  · intro hg
    obtain ⟨γ, t, ⟨y, hy, k, hk, ht⟩, heq⟩ := mem_iUnion.mp hg
    refine ⟨⟨y, hy⟩, mem_univ _, ?_⟩
    apply Quotient.sound
    apply DoubleCoset.rel_iff.mpr
    exact ⟨γ, γ.property, k, hk, by simpa [ht, mul_assoc, Subgroup.smul_def] using heq.symm⟩
lemma slice_isOpen (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (h : finiteSubgroup F ζ hζ) (W : Set (ArchGroup F)) (hW : IsOpen W) :
    IsOpen {g : ActualCover F ζ hζ | ∃ y ∈ W, ∃ k ∈ rightSubgroup F ζ hζ U geometric,
      g = archimedeanInsertion F ζ hζ y * h * k} := by
  obtain ⟨e, he, _, _, hker, hc, _⟩ := actualArchFiniteSplitting F ζ hζ
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let K := (rightSubgroup F ζ hζ U geometric).comap (finiteSubgroup F ζ hζ).subtype
  have hK : IsOpen (K : Set (finiteSubgroup F ζ hζ)) := by
    apply Subgroup.isOpen_mono (H₁ := U.toOpenSubgroup.toSubgroup) _ U.toOpenSubgroup.isOpen
    intro k hk
    change k.val ∈ rightSubgroup F ζ hζ U geometric
    have hl : k.val ∈ levelSubgroup F ζ hζ U := ⟨k, hk, rfl⟩
    cases geometric <;> simp only [rightSubgroup, Bool.false_eq_true, ↓reduceIte]
    · exact hl
    · exact (le_sup_left : levelSubgroup F ζ hζ U ≤ _ ) hl
  have hle : rightSubgroup F ζ hζ U geometric ≤ finiteSubgroup F ζ hζ := by
    have hl : levelSubgroup F ζ hζ U ≤ finiteSubgroup F ζ hζ := by
      rintro _ ⟨u, hu, rfl⟩; exact u.property
    cases geometric <;> simp only [rightSubgroup, Bool.false_eq_true, ↓reduceIte, sup_le_iff]
    · exact hl
    · exact ⟨hl, hc⟩
  have hset : {g : ActualCover F ζ hζ | ∃ y ∈ W, ∃ k ∈ rightSubgroup F ζ hζ U geometric,
      g = archimedeanInsertion F ζ hζ y * h * k} =
      e '' (W ×ˢ (h • (K : Set (finiteSubgroup F ζ hζ)))) := by
    ext g
    constructor
    · rintro ⟨y, hy, k, hk, rfl⟩
      refine ⟨(y, h * ⟨k, hle hk⟩), ⟨hy, ?_⟩, ?_⟩
      · exact ⟨⟨k, hle hk⟩, hk, rfl⟩
      · simpa [mul_assoc] using he y (h * ⟨k, hle hk⟩)
    · rintro ⟨⟨y, a⟩, ⟨hy, b, hb, hab⟩, heg⟩
      refine ⟨y, hy, b, hb, ?_⟩
      change h * b = a at hab
      rw [← heg, ← hab, he]
      simp [mul_assoc]
  rw [hset]
  exact e.toHomeomorph.isOpenMap _ (hW.prod (hK.smul h))
lemma levelMeasure_eq_map (μ : Measure (ActualCover F ζ hζ))
    (μX : Measure (X F ζ hζ)) (D : Set (ActualCover F ζ hζ))
    (hnorm : Measure.map (quotientMap F ζ hζ) (μ.restrict D) = μX)
    (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    levelMeasure F ζ hζ μX U geometric =
      Measure.map (levelMap F ζ hζ U geometric) (μ.restrict D) := by
  letI : BorelSpace (LevelSpace F ζ hζ U geometric) := ⟨rfl⟩
  have hl : Continuous (levelMap F ζ hζ U geometric) := continuous_quot_mk
  have hq : Continuous (quotientMap F ζ hζ) := continuous_quot_mk
  rw [levelMeasure, ← hnorm, Measure.map_map]
  · rfl
  · exact (hl.quotient_lift _).measurable
  · exact hq.measurable
lemma sliceImage_isOpen (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (h : finiteSubgroup F ζ hζ) (W : Set (ArchGroup F)) (hW : IsOpen W) :
    IsOpen ((fun y : W => levelMap F ζ hζ U geometric
      (archimedeanInsertion F ζ hζ y.val * h)) '' Set.univ) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (levelMap F ζ hζ U geometric ⁻¹' _)
  rw [slice_saturation F ζ hζ U geometric h W]
  apply isOpen_iUnion
  intro γ
  exact (slice_isOpen F ζ hζ U geometric h W hW).smul γ
lemma levelMap_mul_left (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (γ : rationalSubgroup F ζ hζ) (g : ActualCover F ζ hζ) :
    levelMap F ζ hζ U geometric (γ * g) = levelMap F ζ hζ U geometric g := by
  apply Quotient.sound
  apply DoubleCoset.rel_iff.mpr
  exact ⟨γ⁻¹, γ⁻¹.property, 1, (rightSubgroup F ζ hζ U geometric).one_mem, by simp⟩
lemma levelMap_mul_right (U : FiniteLevel F ζ hζ) (geometric : Bool)
    (k : ActualCover F ζ hζ) (hk : k ∈ rightSubgroup F ζ hζ U geometric)
    (g : ActualCover F ζ hζ) :
    levelMap F ζ hζ U geometric (g * k) = levelMap F ζ hζ U geometric g := by
  apply Quotient.sound
  apply DoubleCoset.rel_iff.mpr
  exact ⟨1, (rationalSubgroup F ζ hζ).one_mem, k⁻¹,
    (rightSubgroup F ζ hζ U geometric).inv_mem hk, by simp⟩
end ProductHaarTransportProof

theorem fixedProductHaarSliceIntegral
    (μ : Measure (ActualCover F ζ hζ)) [μ.IsHaarMeasure]
    (μArch : Measure (ArchGroup F)) [μArch.IsHaarMeasure]
    (ν : Measure (finiteSubgroup F ζ hζ)) [ν.IsHaarMeasure]
    (hproduct : Measure.map (fun p : ArchGroup F × finiteSubgroup F ζ hζ =>
      archimedeanInsertion F ζ hζ p.1 * p.2) (μArch.prod ν) = μ)
    (μX : Measure (X F ζ hζ)) (D : Set (ActualCover F ζ hζ))
    (hD : MeasurableSet D) (hfund : IsFundamentalDomain (rationalSubgroup F ζ hζ) D μ)
    (hnorm : Measure.map (quotientMap F ζ hζ) (μ.restrict D) = μX) :
    ∀ (U : FiniteLevel F ζ hζ) (geometric : Bool)
        (h : finiteSubgroup F ζ hζ) (W : Set (ArchGroup F)),
        IsOpen W →
        Function.Injective (fun y : W => levelMap F ζ hζ U geometric
          (archimedeanInsertion F ζ hζ y.val * h)) →
        ∀ q : LevelSpace F ζ hζ U geometric → ℝ≥0∞, Measurable q →
          (∫⁻ x in (fun y : W => levelMap F ζ hζ U geometric
            (archimedeanInsertion F ζ hζ y.val * h)) '' Set.univ,
              q x ∂levelMeasure F ζ hζ μX U geometric) =
          ν ((finiteSubgroup F ζ hζ).subtype ⁻¹'
            (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ))) *
          ∫⁻ y in W, q (levelMap F ζ hζ U geometric
            (archimedeanInsertion F ζ hζ y * h)) ∂μArch := by
  open ProductHaarTransportProof Set Function in
  intro U geometric h W hW hinj q hq
  obtain ⟨e, he, _, _, hker, hc, hLC⟩ := actualArchFiniteSplitting F ζ hζ
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI := hLC
  letI : BorelSpace (ArchGroup F) := ⟨rfl⟩
  letI : BorelSpace (LevelSpace F ζ hζ U geometric) := ⟨rfl⟩
  letI : SecondCountableTopology (ArchGroup F × finiteSubgroup F ζ hζ) :=
    e.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (ArchGroup F) :=
    (isEmbedding_prodMkLeft (1 : finiteSubgroup F ζ hζ)).secondCountableTopology
  letI : SecondCountableTopology (finiteSubgroup F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : ArchGroup F)).secondCountableTopology
  letI : LocallyCompactSpace (ArchGroup F × finiteSubgroup F ζ hζ) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (ArchGroup F) :=
    (isOpenQuotientMap_fst (Y := finiteSubgroup F ζ hζ)).locallyCompactSpace
  haveI : Countable (rationalSubgroup F ζ hζ) := by
    have hd := (ActualQuotient.actual_rational_closed_discrete F ζ hζ).2
    exact (IsLindelof.countable_of_isDiscrete (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1.isLindelof hd).to_subtype
  let S : Set (ActualCover F ζ hζ) := {g | ∃ y ∈ W, ∃ k ∈ rightSubgroup F ζ hζ U geometric,
    g = archimedeanInsertion F ζ hζ y * h * k}
  let K : Set (finiteSubgroup F ζ hζ) := (finiteSubgroup F ζ hζ).subtype ⁻¹'
    (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ))
  have hS : MeasurableSet S := (slice_isOpen F ζ hζ U geometric h W hW).measurableSet
  have hl : Measurable (levelMap F ζ hζ U geometric) :=
    (show Continuous (levelMap F ζ hζ U geometric) from continuous_quot_mk).measurable
  have hfun : Measurable (fun g => q (levelMap F ζ hζ U geometric g)) := hq.comp hl
  rw [levelMeasure_eq_map F ζ hζ μ μX D hnorm U geometric,
    setLIntegral_map (sliceImage_isOpen F ζ hζ U geometric h W hW).measurableSet hq
      hl,
    Measure.restrict_restrict ((sliceImage_isOpen F ζ hζ U geometric h W hW).measurableSet.preimage hl),
    slice_saturation F ζ hζ U geometric h W]
  have hinv : ∀ (γ : rationalSubgroup F ζ hζ) (g : ActualCover F ζ hζ),
      q (levelMap F ζ hζ U geometric (γ • g)) = q (levelMap F ζ hζ U geometric g) := by
    intro γ g
    simpa only [Subgroup.smul_def, smul_eq_mul] using congrArg q (levelMap_mul_left F ζ hζ U geometric γ g)
  rw [← unfold_injective_slice hfund hS (slice_pairwise_disjoint F ζ hζ U geometric h W hinj)
    _ hfun hinv]
  have heq : (fun p : ArchGroup F × finiteSubgroup F ζ hζ =>
      archimedeanInsertion F ζ hζ p.1 * p.2) = e := by
    funext p; exact (he p.1 p.2).symm
  rw [heq] at hproduct
  have hem : Measurable (e : ArchGroup F × finiteSubgroup F ζ hζ → ActualCover F ζ hζ) :=
    e.continuous.measurable
  rw [← hproduct, setLIntegral_map hS hfun hem]
  have hpre : e ⁻¹' S = W ×ˢ (h • K) := by
    ext p
    constructor
    · rintro ⟨y, hy, k, hk, hg⟩
      have hle : k ∈ finiteSubgroup F ζ hζ := by
        have hlev : levelSubgroup F ζ hζ U ≤ finiteSubgroup F ζ hζ := by
          rintro _ ⟨u, hu, rfl⟩; exact u.property
        cases geometric <;> simp only [rightSubgroup, Bool.false_eq_true, ↓reduceIte] at hk
        · exact hlev hk
        · exact (sup_le hlev hc) hk
      have hekg := he y (h * ⟨k, hle⟩)
      have hp : p = (y, h * ⟨k, hle⟩) := e.injective (hg.trans (by simpa [mul_assoc] using hekg.symm))
      rw [hp]
      exact ⟨hy, ⟨⟨k, hle⟩, hk, rfl⟩⟩
    · rintro ⟨hp, k, hk, hpk⟩
      refine ⟨p.1, hp, k, hk, ?_⟩
      rw [he, ← hpk]
      simp [mul_assoc]
  have hfe : Measurable (fun p : ArchGroup F × finiteSubgroup F ζ hζ =>
      q (levelMap F ζ hζ U geometric (e p))) := hfun.comp hem
  rw [hpre, setLIntegral_prod (μ := μArch) (ν := ν)
    (fun p => q (levelMap F ζ hζ U geometric (e p))) hfe.aemeasurable]
  have hK : MeasurableSet K := by
    have hcl := ActualQuotient.actual_right_compact F ζ hζ U geometric
    exact hcl.isClosed.measurableSet.preimage measurable_subtype_coe
  have hKh : MeasurableSet (h • K) := by
    exact (measurableEmbedding_const_smul h).measurableSet_image.mpr hK
  have hinner (y : ArchGroup F) :
      (∫⁻ k in h • K, q (levelMap F ζ hζ U geometric (e (y, k))) ∂ν) =
        ν K * q (levelMap F ζ hζ U geometric (archimedeanInsertion F ζ hζ y * h)) := by
    rw [setLIntegral_congr_fun hKh]
    · rw [setLIntegral_const, measure_smul]
      exact mul_comm _ _
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := ha
      change q (levelMap F ζ hζ U geometric (e (y, h * k))) = _
      rw [he]
      simp only [Subgroup.coe_mul]
      rw [← mul_assoc, levelMap_mul_right F ζ hζ U geometric k hk]
  simp_rw [hinner]
  have hm : Measurable (fun y : ArchGroup F => archimedeanInsertion F ζ hζ y * h) := by
    have hm' : Measurable (fun y : ArchGroup F => e (y, h)) :=
      hem.comp (measurable_id.prodMk measurable_const)
    simpa only [he] using hm'
  exact lintegral_const_mul _ (hfun.comp hm)

end DedekindZetaZeroFree.PGLComplex.AdelicSlicesRaw

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.AdelicFiniteFactorClosure
section






noncomputable section
namespace DedekindZetaZeroFree.ActualFiniteFactor
open NumberField IsDedekindDomain KPAdelicCoverRestrictedProduct
open scoped NumberField Classical Topology
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Cover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ
abbrev ArchGroup := InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

instance coverTopologicalGroup : IsTopologicalGroup (Cover F ζ hζ) :=
  (adelic_pgl_topological_cover F ζ hζ).2.2.1

def localInsertion (v : KPHilbert.Place F) :
    KPPGLLocalCover.CubicPGL2 F ζ hζ v →* Cover F ζ hζ :=
  (local_pgl_injection F ζ hζ v).choose

def finiteSubgroup : Subgroup (Cover F ζ hζ) :=
  (⨆ q : HeightOneSpectrum (𝓞 F), (localInsertion F ζ hζ (Sum.inr q)).range).topologicalClosure

abbrev tupleFactor := PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ
abbrev finiteTuples := PGLComplex.AdelicSlicesRaw.finiteTuples F ζ hζ
abbrev archProjection := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
abbrev archInsertion := PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ

 theorem localInsertion_coverQuotient (v : KPHilbert.Place F)
    (x : KPLocalCover.CubicGL2Raw F ζ hζ v) :
    localInsertion F ζ hζ v (KPPGLLocalCover.coverQuotient F ζ hζ v x) =
      scalarQuotient F ζ hζ (localInjection F ζ hζ v x) :=
  (local_pgl_injection F ζ hζ v).choose_spec.2.2 x

 theorem localInsertion_range (v : KPHilbert.Place F) :
    (localInsertion F ζ hζ v).range =
      ((scalarQuotient F ζ hζ).comp (localInjection F ζ hζ v)).range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
      (KPPGLLocalCover.splitScalarSubgroup F ζ hζ v) x
    exact ⟨y, (localInsertion_coverQuotient F ζ hζ v y).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨KPPGLLocalCover.coverQuotient F ζ hζ v y, localInsertion_coverQuotient F ζ hζ v y⟩

 def truncation (x : RestrictedCover F ζ hζ) (s : Finset (KPHilbert.Place F)) :
    RestrictedCover F ζ hζ :=
  ⟨fun i => if i ∈ s then x i else 1, by
    filter_upwards [s.finite_toSet.compl_mem_cofinite] with i hi
    simp_all⟩

private theorem truncation_tendsto (x : RestrictedCover F ζ hζ) :
    Filter.Tendsto (truncation F ζ hζ x) Filter.atTop (𝓝 x) := by
  let R := fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F ζ hζ v
  let B := compact F ζ hζ
  let S : Set (KPHilbert.Place F) := {i | x i ∈ B i}
  have hS : Filter.cofinite ≤ Filter.principal S := Filter.le_principal_iff.mpr x.property
  let xp : RestrictedProduct R (fun i => (B i : Set (R i))) (Filter.principal S) :=
    ⟨x, Filter.eventually_principal.mpr fun _ hi => hi⟩
  let tp (s : Finset (KPHilbert.Place F)) :
      RestrictedProduct R (fun i => (B i : Set (R i))) (Filter.principal S) :=
    ⟨fun i => if i ∈ s then x i else 1, by
      apply Filter.eventually_principal.mpr
      intro i hi
      dsimp
      split_ifs <;> simp_all [S]⟩
  have ht : Filter.Tendsto tp Filter.atTop (𝓝 xp) := by
    apply RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply Filter.tendsto_congr' (show (fun s : Finset (KPHilbert.Place F) => tp s i) =ᶠ[Filter.atTop]
        (fun _ => x i) from ?_) |>.mpr tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
    simp [tp, hs (Finset.mem_singleton_self i)]
  have heq : RestrictedProduct.inclusion R (fun i => (B i : Set (R i))) hS ∘ tp =
      truncation F ζ hζ x := rfl
  have hx : RestrictedProduct.inclusion R (fun i => (B i : Set (R i))) hS xp = x := by ext; rfl
  change Filter.Tendsto (truncation F ζ hζ x) Filter.atTop (𝓝 x)
  have hfinal := (RestrictedProduct.continuous_inclusion hS).tendsto xp |>.comp ht
  change Filter.Tendsto (RestrictedProduct.inclusion R (fun i => (B i : Set (R i))) hS ∘ tp) Filter.atTop
    (𝓝 (RestrictedProduct.inclusion R (fun i => (B i : Set (R i))) hS xp)) at hfinal
  rw [heq, hx] at hfinal
  exact hfinal

 theorem finiteSubgroup_le_tupleFactor : finiteSubgroup F ζ hζ ≤ tupleFactor F ζ hζ := by
  obtain ⟨_, _, _, _, hk, _, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  letI : IsClosed (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Set (Matrix.GeneralLinearGroup (Fin 2) ℂ)) := by
    simpa only [Set.centralizer_univ, Subgroup.coe_center] using
      (Set.isClosed_centralizer (M := Matrix.GeneralLinearGroup (Fin 2) ℂ) Set.univ)
  letI : T2Space (Matrix.ProjGenLinGroup (Fin 2) ℂ) := inferInstanceAs
    (T2Space (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _))
  letI : T2Space (PGLComplex.AdelicSlicesRaw.ArchGroup F) :=
    inferInstanceAs (T2Space (InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ))
  have hclosed : IsClosed (tupleFactor F ζ hζ : Set (Cover F ζ hζ)) := by
    change IsClosed (PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ : Set (Cover F ζ hζ))
    rw [← hk]
    exact isClosed_eq (RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ).2 continuous_const
  apply Subgroup.topologicalClosure_minimal _ _ hclosed
  apply iSup_le
  intro q
  rw [localInsertion_range]
  rintro _ ⟨x, rfl⟩
  refine ⟨localToRestricted F ζ hζ (Sum.inr q) x, ?_, rfl⟩
  intro w
  simp [localToRestricted, RestrictedProduct.mulSingleMonoidHom,
    RestrictedProduct.mulSingle_eq_of_ne]

 theorem tupleFactor_le_finiteSubgroup : tupleFactor F ζ hζ ≤ finiteSubgroup F ζ hζ := by
  rintro _ ⟨x, hx, rfl⟩
  let f := (scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)
  have hf : Continuous f :=
    QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
  apply (Subgroup.isClosed_topologicalClosure _).mem_of_tendsto
    (hf.tendsto x |>.comp (truncation_tendsto F ζ hζ x))
  apply Filter.Eventually.of_forall
  intro s
  apply Subgroup.le_topologicalClosure
  change f (truncation F ζ hζ x s) ∈ _
  induction s using Finset.induction_on with
  | empty =>
    have hz : truncation F ζ hζ x ∅ = 1 := by ext v; simp [truncation]
    rw [hz, map_one]
    exact Subgroup.one_mem _
  | @insert a s ha ih =>
    have hind : truncation F ζ hζ x (insert a s) =
        localToRestricted F ζ hζ a (x a) * truncation F ζ hζ x s := by
      ext v
      change (if v ∈ insert a s then x v else 1) =
        localToRestricted F ζ hζ a (x a) v * (if v ∈ s then x v else 1)
      by_cases hva : v = a
      · subst v; simp [localToRestricted, ha]
      · simp [localToRestricted, hva]
    rw [hind, map_mul]
    apply Subgroup.mul_mem _ _ ih
    cases a with
    | inl w =>
      change f (localToRestricted F ζ hζ (Sum.inl w) (x (Sum.inl w))) ∈ _
      rw [hx w, map_one, map_one]
      exact Subgroup.one_mem _
    | inr q =>
      apply le_iSup (fun q : HeightOneSpectrum (𝓞 F) => (localInsertion F ζ hζ (Sum.inr q)).range) q
      rw [localInsertion_range]
      exact ⟨x (Sum.inr q), rfl⟩

theorem finiteSubgroup_eq_tupleFactor : finiteSubgroup F ζ hζ = tupleFactor F ζ hζ :=
  le_antisymm (finiteSubgroup_le_tupleFactor F ζ hζ) (tupleFactor_le_finiteSubgroup F ζ hζ)

theorem finiteSubgroup_eq_ker : finiteSubgroup F ζ hζ = (archProjection F ζ hζ).ker := by
  rw [finiteSubgroup_eq_tupleFactor]
  exact (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.2.2.2.1.symm

theorem archInsertion_commutes (a : ArchGroup F) (u : finiteSubgroup F ζ hζ) :
    Commute (archInsertion F ζ hζ a) (u : Cover F ζ hζ) := by
  apply RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a
    ⟨u.val, by
      change u.val ∈ tupleFactor F ζ hζ
      rw [← finiteSubgroup_eq_tupleFactor]; exact u.property⟩

end DedekindZetaZeroFree.ActualFiniteFactor

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteProductLevels
section






noncomputable section
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.ActualFiniteFactor
open NumberField IsDedekindDomain KPAdelicCoverRestrictedProduct
open scoped NumberField Classical Topology
attribute [local instance] KPAdelicCoverRestrictedProduct.pglLocalTopology
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

structure FiniteCompactOpen where
  subgroup : OpenSubgroup (finiteSubgroup F ζ hζ)
  compact : IsCompact (subgroup : Set (finiteSubgroup F ζ hζ))

structure ProductLevelData where
  localLevel : ∀ q : HeightOneSpectrum (𝓞 F),
    CompactOpenLevel (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))
  cofinally_standard : ∀ᶠ q in Filter.cofinite,
    (localLevel q).toOpenSubgroup.toSubgroup = pglCompact F ζ hζ (Sum.inr q)

def productTuples (J : ProductLevelData F ζ hζ) : Subgroup (RestrictedCover F ζ hζ) :=
  finiteTuples F ζ hζ ⊓ ⨅ q : HeightOneSpectrum (𝓞 F),
    ((J.localLevel q).toOpenSubgroup.toSubgroup).comap
      ((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
        (RestrictedProduct.evalMonoidHom (KPLocalCover.CubicGL2Raw F ζ hζ)
          (B := compact F ζ hζ) (Sum.inr q)))

def productSubgroup (J : ProductLevelData F ζ hζ) : Subgroup (Cover F ζ hζ) :=
  (productTuples F ζ hζ J).map
    ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ))

theorem productSubgroup_le_finite (J : ProductLevelData F ζ hζ) :
    productSubgroup F ζ hζ J ≤ finiteSubgroup F ζ hζ := by
  rw [finiteSubgroup_eq_tupleFactor]
  exact Subgroup.map_mono inf_le_left

 theorem sum_eventually {P : HeightOneSpectrum (𝓞 F) → Prop}
    (h : ∀ᶠ q in Filter.cofinite, P q) :
    ∀ᶠ v : KPHilbert.Place F in Filter.cofinite, (match v with | Sum.inl _ => True | Sum.inr q => P q) := by
  apply Filter.eventually_cofinite.mpr
  have hh := Filter.eventually_cofinite.mp h
  apply (hh.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).subset
  rintro (w | q) hw
  · simp at hw
  · exact ⟨q, hw, rfl⟩

 def levelTuple (J : ProductLevelData F ζ hζ)
    (x : ∀ q, (J.localLevel q).toOpenSubgroup) : RestrictedPGLCover F ζ hζ :=
  ⟨fun v => match v with | Sum.inl _ => 1 | Sum.inr q => (x q).val, by
    filter_upwards [sum_eventually F J.cofinally_standard] with v hv
    cases v with
    | inl w => exact Subgroup.one_mem _
    | inr q => rw [← hv]; exact (x q).property⟩

private theorem levelTuple_continuous (J : ProductLevelData F ζ hζ) :
    Continuous (levelTuple F ζ hζ J) := by
  let S : Set (KPHilbert.Place F) := {v | match v with
    | Sum.inl _ => True
    | Sum.inr q => (J.localLevel q).toOpenSubgroup.toSubgroup = pglCompact F ζ hζ (Sum.inr q)}
  have hS : Filter.cofinite ≤ Filter.principal S :=
    Filter.le_principal_iff.mpr (sum_eventually F J.cofinally_standard)
  let t (x : ∀ q, (J.localLevel q).toOpenSubgroup) :
      RestrictedProduct (fun v => KPPGLLocalCover.CubicPGL2 F ζ hζ v)
        (fun v => (pglCompact F ζ hζ v : Set _)) (Filter.principal S) :=
    ⟨(levelTuple F ζ hζ J x).val, Filter.eventually_principal.mpr (by
      intro v hv
      cases v with
      | inl w => exact Subgroup.one_mem _
      | inr q =>
        change (J.localLevel q).toOpenSubgroup.toSubgroup = pglCompact F ζ hζ (Sum.inr q) at hv
        change (x q).val ∈ pglCompact F ζ hζ (Sum.inr q)
        rw [← hv]; exact (x q).property)⟩
  have ht : Continuous t := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro v
    cases v with
    | inl w => exact continuous_const
    | inr q => exact continuous_subtype_val.comp (continuous_apply q)
  exact (RestrictedProduct.continuous_inclusion hS).comp ht

private theorem levelTuple_lift (J : ProductLevelData F ζ hζ)
    (x : ∀ q, (J.localLevel q).toOpenSubgroup) :
    ∃ y ∈ productTuples F ζ hζ J,
      restrictedPGLQuotient F ζ hζ y = levelTuple F ζ hζ J x := by
  have hlift (q : HeightOneSpectrum (𝓞 F)) :
      ∃ g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q),
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g = (x q).val ∧
        ((x q).val ∈ pglCompact F ζ hζ (Sum.inr q) → g ∈ compact F ζ hζ (Sum.inr q)) := by
    by_cases hx : (x q).val ∈ pglCompact F ζ hζ (Sum.inr q)
    · obtain ⟨g, hg, he⟩ := hx
      exact ⟨g, he, fun _ => hg⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective
        (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inr q)) (x q).val
      exact ⟨g, hg, fun h => (hx h).elim⟩
  choose g hg hcompact using hlift
  let y : RestrictedCover F ζ hζ := ⟨fun v => match v with | Sum.inl _ => 1 | Sum.inr q => g q, by
    filter_upwards [sum_eventually F J.cofinally_standard] with v hv
    cases v with
    | inl w => exact Subgroup.one_mem _
    | inr q => exact hcompact q (by rw [← hv]; exact (x q).property)⟩
  refine ⟨y, ?_, ?_⟩
  · constructor
    · intro w; rfl
    · apply Subgroup.mem_iInf.mpr
      intro q
      change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g q) ∈ (J.localLevel q).toOpenSubgroup
      rw [hg]
      exact (x q).property
  · ext v
    cases v with
    | inl w => change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) 1 = 1; exact map_one _
    | inr q => exact hg q

private theorem compact_half (J : ProductLevelData F ζ hζ) :
    IsCompact ((productSubgroup F ζ hζ J).comap
      (finiteSubgroup F ζ hζ).subtype : Set (finiteSubgroup F ζ hζ)) := by
  obtain ⟨e, he, hei, herule⟩ := scalar_quotient_commutes_with_amalgamation F ζ hζ
  let f : (∀ q, (J.localLevel q).toOpenSubgroup) → Cover F ζ hζ :=
    fun x => e.symm (QuotientGroup.mk' (pglM F ζ hζ) (levelTuple F ζ hζ J x))
  have hf : Continuous f := hei.comp (QuotientGroup.continuous_mk.comp (levelTuple_continuous F ζ hζ J))
  have hmem (x : ∀ q, (J.localLevel q).toOpenSubgroup) : f x ∈ productSubgroup F ζ hζ J := by
    obtain ⟨y, hy, hye⟩ := levelTuple_lift F ζ hζ J x
    refine ⟨y, hy, ?_⟩
    apply e.injective
    change e (scalarQuotient F ζ hζ (amalgamation F ζ hζ y)) = e (e.symm _)
    rw [herule, hye, e.apply_symm_apply]
  let ff : (∀ q, (J.localLevel q).toOpenSubgroup) → finiteSubgroup F ζ hζ :=
    fun x => ⟨f x, productSubgroup_le_finite F ζ hζ J (hmem x)⟩
  have hff : Continuous ff := hf.subtype_mk _
  letI : ∀ q, CompactSpace (J.localLevel q).toOpenSubgroup := fun q =>
    isCompact_iff_compactSpace.mp (J.localLevel q).isCompact
  have hsurj : Set.range ff = ((productSubgroup F ζ hζ J).comap
      (finiteSubgroup F ζ hζ).subtype : Set (finiteSubgroup F ζ hζ)) := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩; exact hmem x
    · rintro ⟨y, hy, hye⟩
      have hq : ∀ q, KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (y (Sum.inr q)) ∈
          (J.localLevel q).toOpenSubgroup := by
        exact fun q => (Subgroup.mem_iInf.mp hy.2 q)
      let x : ∀ q, (J.localLevel q).toOpenSubgroup := fun q => ⟨_, hq q⟩
      refine ⟨x, Subtype.ext ?_⟩
      change f x = u.val
      change scalarQuotient F ζ hζ (amalgamation F ζ hζ y) = u.val at hye
      rw [← hye]
      apply e.injective
      change e (e.symm _) = e (scalarQuotient F ζ hζ (amalgamation F ζ hζ y))
      rw [herule, e.apply_symm_apply]
      congr 1
      ext v
      cases v with
      | inl w => change 1 = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) (y (Sum.inl w)); rw [hy.1 w, map_one]
      | inr q => rfl
  rw [← hsurj]
  exact isCompact_range hff

private theorem restricted_forall_open {ι : Type*} {R : ι → Type*}
    [∀ i, TopologicalSpace (R i)] (B U : ∀ i, Set (R i))
    (hU : ∀ i, IsOpen (U i)) (hBU : ∀ᶠ i in Filter.cofinite, B i ⊆ U i) :
    IsOpen {x : RestrictedProduct R B Filter.cofinite | ∀ i, x i ∈ U i} := by
  simp_rw +instances [RestrictedProduct.topologicalSpace_eq_iSup Filter.cofinite,
    isOpen_iSup_iff, isOpen_coinduced]
  intro S hS
  let T : Set ι := Sᶜ ∪ {i | ¬ B i ⊆ U i}
  have hT : T.Finite :=
    (Filter.eventually_cofinite.mp (Filter.le_principal_iff.mp hS)).union
      (Filter.eventually_cofinite.mp hBU)
  have heq : {x : RestrictedProduct R B (Filter.principal S) | ∀ i, x i ∈ U i} =
      (fun x : RestrictedProduct R B (Filter.principal S) => x.val) ⁻¹' Set.pi T U := by
    ext x
    constructor
    · intro hx i hi; exact hx i
    · intro hx i
      by_cases hi : i ∈ T
      · exact hx i hi
      · have hiS : i ∈ S := by
          by_contra h
          exact hi (Or.inl h)
        have hiB : B i ⊆ U i := by
          exact not_not.mp (fun h => hi (Or.inr h))
        exact hiB (Filter.eventually_principal.mp x.property i hiS)
  change IsOpen {x : RestrictedProduct R B (Filter.principal S) | ∀ i, x i ∈ U i}
  rw [heq]
  exact (isOpen_set_pi hT (fun i _ => hU i)).preimage RestrictedProduct.continuous_coe

 instance raw_group (v : KPHilbert.Place F) :
    IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
  | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _
      (depth_admissible F ζ hζ q)).2.2

private theorem raw_open (J : ProductLevelData F ζ hζ) :
    IsOpen {x : RestrictedCover F ζ hζ |
      (∀ w : InfinitePlace F, (x (Sum.inl w)).epsilon = 1) ∧
      (∀ q : HeightOneSpectrum (𝓞 F), KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (x (Sum.inr q)) ∈ (J.localLevel q).toOpenSubgroup)} := by
  let U : ∀ v : KPHilbert.Place F, Set (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    fun v => match v with
    | Sum.inl w => {g | g.epsilon = 1}
    | Sum.inr q => KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) ⁻¹' (J.localLevel q).toOpenSubgroup
  have hU : ∀ v, IsOpen (U v) := by
    intro v
    cases v with
    | inl w =>
      letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
      letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
      have hc : Continuous (KPLocalChartTopology.complexCoordinates F ζ hζ w) := continuous_induced_dom
      exact isOpen_discrete ({1} : Set (rootsOfUnity 3 F)) |>.preimage (continuous_snd.comp hc)
    | inr q => exact (J.localLevel q).toOpenSubgroup.isOpen.preimage QuotientGroup.continuous_mk
  have hBU : ∀ᶠ v in Filter.cofinite, (compact F ζ hζ v : Set _) ⊆ U v := by
    have hq : ∀ᶠ q in Filter.cofinite, (compact F ζ hζ (Sum.inr q) : Set _) ⊆ U (Sum.inr q) := by
      filter_upwards [J.cofinally_standard] with q hq
      intro g hg
      change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g ∈ (J.localLevel q).toOpenSubgroup
      change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g ∈ (J.localLevel q).toOpenSubgroup.toSubgroup
      rw [hq]
      exact ⟨g, hg, rfl⟩
    apply Filter.eventually_cofinite.mpr
    have hh := Filter.eventually_cofinite.mp hq
    apply ((Set.finite_range (Sum.inl : InfinitePlace F → KPHilbert.Place F)).union
      (hh.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F))).subset
    rintro (w | q) hw
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨q, hw, rfl⟩
  have ho := restricted_forall_open (fun v => (compact F ζ hζ v : Set _)) U hU hBU
  convert ho using 1
  ext x
  constructor
  · rintro ⟨hw, hq⟩ (w | q); exact hw w; exact hq q
  · intro hx; exact ⟨fun w => hx (Sum.inl w), fun q => hx (Sum.inr q)⟩

private theorem remove_arch (J : ProductLevelData F ζ hζ) (x : RestrictedCover F ζ hζ)
    (hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) ∈ finiteSubgroup F ζ hζ)
    (heps : ∀ w : InfinitePlace F, (x (Sum.inl w)).epsilon = 1)
    (hlevel : ∀ q : HeightOneSpectrum (𝓞 F), KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (x (Sum.inr q)) ∈ (J.localLevel q).toOpenSubgroup) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ x) ∈ productSubgroup F ζ hζ J := by
  rw [finiteSubgroup_eq_ker] at hx
  have hs : ∀ w : InfinitePlace F, ∃ u : w.Completionˣ,
      (x (Sum.inl w)).g = Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    intro w
    have hw := congrFun hx w
    rw [PGLComplex.AdelicSlicesRaw.archProjection_restricted_eval] at hw
    change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _ (x (Sum.inl w)).g) = 1 at hw
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar] at hw
    obtain ⟨u, hu⟩ := hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)
    refine ⟨Units.map e.symm.toRingHom u, ?_⟩
    change Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      Matrix.GeneralLinearGroup.map e.toRingHom (x (Sum.inl w)).g at hu
    have he := congrArg (Matrix.GeneralLinearGroup.map e.symm.toRingHom) hu
    rw [Matrix.GeneralLinearGroup.map_scalar] at he
    have hi : Matrix.GeneralLinearGroup.map e.symm.toRingHom
        (Matrix.GeneralLinearGroup.map e.toRingHom (x (Sum.inl w)).g) = (x (Sum.inl w)).g := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      simp [Matrix.GeneralLinearGroup.map_apply]
    rw [hi] at he
    exact he.symm
  choose s hs using hs
  let z : Ideles F :=
    ⟨(fun w => (s w).val, 1), (fun w => (s w).inv, 1),
      by apply Prod.ext; funext w; exact (s w).val_inv; exact one_mul _,
      by apply Prod.ext; funext w; exact (s w).inv_val; exact one_mul _⟩
  have hz (w : InfinitePlace F) : Units.map (adeleEval F (Sum.inl w)) z = s w := by
    apply Units.ext; rfl
  have hzf (q : HeightOneSpectrum (𝓞 F)) : Units.map (adeleEval F (Sum.inr q)).toMonoidHom z = 1 := by
    apply Units.ext; rfl
  let y := x * (scalarTuple F ζ hζ z)⁻¹
  have hy (w : InfinitePlace F) : y (Sum.inl w) = 1 := by
    have hscalar : scalarCoordinates F ζ hζ z (Sum.inl w) = x (Sum.inl w) := by
      change KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) (Units.map (adeleEval F (Sum.inl w)) z) = _
      rw [hz]
      have hg : (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) (s w)).g =
          (x (Sum.inl w)).g := (hs w).symm
      have hep : (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) (s w)).epsilon =
          (x (Sum.inl w)).epsilon := (heps w).symm
      cases h : x (Sum.inl w)
      simp only [h] at hg hep ⊢
      cases hg
      cases hep
      rfl
    change x (Sum.inl w) * (scalarCoordinates F ζ hζ z (Sum.inl w))⁻¹ = 1
    rw [hscalar, mul_inv_cancel]
  have hyf (q : HeightOneSpectrum (𝓞 F)) : y (Sum.inr q) = x (Sum.inr q) := by
    change x (Sum.inr q) * (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) (Units.map (adeleEval F (Sum.inr q)).toMonoidHom z))⁻¹ = _
    rw [hzf, map_one, inv_one, mul_one]
  refine ⟨y, ⟨hy, Subgroup.mem_iInf.mpr (fun q => ?_)⟩, ?_⟩
  · change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (y (Sum.inr q)) ∈ (J.localLevel q).toOpenSubgroup
    rw [hyf]; exact hlevel q
  · change scalarQuotient F ζ hζ (amalgamation F ζ hζ (x * (scalarTuple F ζ hζ z)⁻¹)) = _
    rw [map_mul, map_inv, map_mul, map_inv]
    have hscalar : scalarQuotient F ζ hζ (scalarHom F ζ hζ z) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
    change scalarQuotient F ζ hζ (amalgamation F ζ hζ x) *
      (scalarQuotient F ζ hζ (scalarHom F ζ hζ z))⁻¹ = _
    rw [hscalar, inv_one, mul_one]
private theorem open_half (J : ProductLevelData F ζ hζ) :
    IsOpen ((productSubgroup F ζ hζ J).comap
      (finiteSubgroup F ζ hζ).subtype : Set (finiteSubgroup F ζ hζ)) := by
  letI : Fact (∀ v : KPHilbert.Place F, IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) := ⟨fun v => compact_open F ζ hζ v⟩
  let A : Set (RestrictedCover F ζ hζ) := {x |
      (∀ w : InfinitePlace F, (x (Sum.inl w)).epsilon = 1) ∧
      (∀ q : HeightOneSpectrum (𝓞 F), KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (x (Sum.inr q)) ∈ (J.localLevel q).toOpenSubgroup)}
  let q := (scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)
  have ho : IsOpen (q '' A) :=
    (QuotientGroup.isOpenMap_coe.comp QuotientGroup.isOpenMap_coe) _ (raw_open F ζ hζ J)
  have he : ((productSubgroup F ζ hζ J).comap
      (finiteSubgroup F ζ hζ).subtype : Set (finiteSubgroup F ζ hζ)) =
      Subtype.val ⁻¹' (q '' A) := by
    ext u
    constructor
    · rintro ⟨x, hx, hxu⟩
      refine ⟨x, ⟨?_, fun v => Subgroup.mem_iInf.mp hx.2 v⟩, hxu⟩
      intro w
      rw [hx.1 w]
      rfl
    · rintro ⟨x, ⟨hxe, hxl⟩, hxu⟩
      change q x = u.val at hxu
      change u.val ∈ productSubgroup F ζ hζ J
      rw [← hxu]
      apply remove_arch F ζ hζ J x _ hxe hxl
      change q x ∈ finiteSubgroup F ζ hζ
      rw [hxu]
      exact u.property
  rw [he]
  exact ho.preimage continuous_subtype_val

theorem productSubgroup_compact_open (J : ProductLevelData F ζ hζ) :
    IsCompact ((productSubgroup F ζ hζ J).comap
      (finiteSubgroup F ζ hζ).subtype : Set (finiteSubgroup F ζ hζ)) ∧
    IsOpen ((productSubgroup F ζ hζ J).comap
      (finiteSubgroup F ζ hζ).subtype : Set (finiteSubgroup F ζ hζ)) := by
  exact ⟨compact_half F ζ hζ J, open_half F ζ hζ J⟩

private theorem pgl_standard (q : HeightOneSpectrum (𝓞 F)) :
    IsCompact (pglCompact F ζ hζ (Sum.inr q) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) ∧
      IsOpen (pglCompact F ζ hζ (Sum.inr q) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) := by
  letI := KPAdelicCoverRestrictedProduct.localTopology F ζ hζ (Sum.inr q)
  let hGroup : IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
    (KPLocalChartTopology.finite_topological_group F ζ hζ q _
      (depth_admissible F ζ hζ q)).2.2
  letI : ContinuousMul (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
    hGroup.toContinuousMul
  let hSep : SeparatelyContinuousMul (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
    { continuous_const_mul := continuous_const.mul continuous_id
      continuous_mul_const := continuous_id.mul continuous_const }
  change IsCompact ((finiteCompact F ζ hζ q).map
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) ∧ _
  exact ⟨(finiteCompact_compact_open F ζ hζ q).1.image QuotientGroup.continuous_mk,
    @QuotientGroup.isOpenMap_coe
      (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
      (KPAdelicCoverRestrictedProduct.localTopology F ζ hζ (Sum.inr q)) _ hSep
      (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inr q)) _
      (finiteCompact_compact_open F ζ hζ q).2⟩

theorem pgl_standard_compact_open (q : HeightOneSpectrum (𝓞 F)) :
    IsCompact (pglCompact F ζ hζ (Sum.inr q) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) ∧
      IsOpen (pglCompact F ζ hζ (Sum.inr q) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) :=
  pgl_standard F ζ hζ q

private theorem local_basis (q : HeightOneSpectrum (𝓞 F))
    (U : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) (hU : U ∈ 𝓝 1) :
    ∃ L : CompactOpenLevel (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)),
      (L.toOpenSubgroup : Set _) ⊆ U := by
  let m := depth F ζ hζ q
  have hm := depth_admissible F ζ hζ q
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ q m hm).2.2
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ q m hm).2.2.1
  obtain ⟨s, hs, hi, _⟩ := KPDeepRawSplitting.raw_section_splitting F ζ hζ q m
    (fun g hg h hh => KPDeepRawSplitting.sigmaTwo_eq_one_on_Gamma F ζ hζ q m hm.2 g h hg hh)
  have he : (s : KPLocalCube.Gamma F q m →
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) =
      KPLocalChartTopology.translatedChart F ζ hζ q m 1 := by
    funext k
    simp [KPLocalChartTopology.translatedChart, hs]
  have hsopen : Topology.IsOpenEmbedding s := by
    rw [he]
    exact KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ q m hm 1
  let Q := KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
  have hQ : Continuous Q := QuotientGroup.continuous_mk
  have hQo : IsOpenMap Q := QuotientGroup.isOpenMap_coe
  have hn : (fun k => Q (s k)) ⁻¹' U ∈ nhds (1 : KPLocalCube.Gamma F q m) := by
    exact (hQ.comp hsopen.continuous).continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [nhds_subtype] at hn
  obtain ⟨r, hr, hsub⟩ :=
    ((KPLocalCube.Gamma_nhds_basis F q m hm.1).comap Subtype.val).mem_iff.mp hn
  let J := (KPLocalCube.Gamma F q r).subgroupOf (KPLocalCube.Gamma F q m)
  have hJo : IsOpen (J : Set (KPLocalCube.Gamma F q m)) :=
    (KPLocalCube.Gamma_compact_open F q r (hm.1.trans hr)).2.preimage continuous_subtype_val
  letI : CompactSpace (KPLocalCube.Gamma F q m) :=
    isCompact_iff_compactSpace.mp (KPLocalCube.Gamma_compact_open F q m hm.1).1
  have hJc : IsCompact (J : Set (KPLocalCube.Gamma F q m)) :=
    isCompact_univ.of_isClosed_subset
      (show IsClosed (J : Set (KPLocalCube.Gamma F q m)) from
        (show OpenSubgroup (KPLocalCube.Gamma F q m) from ⟨J, hJo⟩).isClosed)
      (Set.subset_univ _)
  let L := J.map (Q.comp s)
  have hLo : IsOpen (L : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) := by
    rw [Subgroup.coe_map]
    exact (hQo.comp hsopen.isOpenMap) _ hJo
  have hLc : IsCompact (L : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) := by
    rw [Subgroup.coe_map]
    exact hJc.image (hQ.comp hsopen.continuous)
  refine ⟨⟨⟨L, hLo⟩, hLc⟩, ?_⟩
  rintro x ⟨k, hk, rfl⟩
  exact hsub hk

theorem productLevels_cofinal (W : Set (finiteSubgroup F ζ hζ)) (hW : W ∈ 𝓝 1) :
    ∃ J : ProductLevelData F ζ hζ,
      ((productSubgroup F ζ hζ J).comap (finiteSubgroup F ζ hζ).subtype :
        Set (finiteSubgroup F ζ hζ)) ⊆ W := by
  let J0 : ProductLevelData F ζ hζ :=
    ⟨fun q => ⟨⟨pglCompact F ζ hζ (Sum.inr q), (pgl_standard F ζ hζ q).2⟩,
      (pgl_standard F ζ hζ q).1⟩, Filter.Eventually.of_forall fun _ => rfl⟩
  obtain ⟨e, he, hei, herule⟩ := scalar_quotient_commutes_with_amalgamation F ζ hζ
  let f : (∀ q, (J0.localLevel q).toOpenSubgroup) → Cover F ζ hζ :=
    fun x => e.symm (QuotientGroup.mk' (pglM F ζ hζ) (levelTuple F ζ hζ J0 x))
  have hf : Continuous f := hei.comp (QuotientGroup.continuous_mk.comp (levelTuple_continuous F ζ hζ J0))
  have hmem (x : ∀ q, (J0.localLevel q).toOpenSubgroup) : f x ∈ productSubgroup F ζ hζ J0 := by
    obtain ⟨y, hy, hye⟩ := levelTuple_lift F ζ hζ J0 x
    refine ⟨y, hy, ?_⟩
    apply e.injective
    change e (scalarQuotient F ζ hζ (amalgamation F ζ hζ y)) = e (e.symm _)
    rw [herule, hye, e.apply_symm_apply]
  let ff : (∀ q, (J0.localLevel q).toOpenSubgroup) → finiteSubgroup F ζ hζ :=
    fun x => ⟨f x, productSubgroup_le_finite F ζ hζ J0 (hmem x)⟩
  have hff : Continuous ff := hf.subtype_mk _
  have h1 : ff 1 = 1 := by
    apply Subtype.ext
    change e.symm (QuotientGroup.mk' (pglM F ζ hζ) (levelTuple F ζ hζ J0 1)) = 1
    have ht : levelTuple F ζ hζ J0 1 = 1 := by
      ext v; cases v <;> rfl
    rw [ht, map_one, map_one]
  have hpre : ff ⁻¹' W ∈ 𝓝 1 := hff.continuousAt.preimage_mem_nhds (by simpa only [h1] using hW)
  rw [nhds_pi] at hpre
  obtain ⟨s, t, ht, hsub⟩ := Filter.mem_pi'.mp hpre
  have hl (q : HeightOneSpectrum (𝓞 F)) :
      ∃ L : CompactOpenLevel (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)),
        (L.toOpenSubgroup : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) ⊆
          (pglCompact F ζ hζ (Sum.inr q) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))) ∧
        ∀ g : (J0.localLevel q).toOpenSubgroup, g.val ∈ L.toOpenSubgroup → g ∈ t q := by
    obtain ⟨V, hV, hVs⟩ := (mem_nhds_subtype _ _ _).mp (ht q)
    have hn : V ∩ (pglCompact F ζ hζ (Sum.inr q) : Set _) ∈ 𝓝 1 :=
      Filter.inter_mem hV ((pgl_standard F ζ hζ q).2.mem_nhds (Subgroup.one_mem _))
    obtain ⟨L, hL⟩ := local_basis F ζ hζ q _ hn
    refine ⟨L, fun g hg => (hL hg).2, ?_⟩
    intro g hg
    exact hVs ((hL hg).1)
  choose L hL htL using hl
  let J : ProductLevelData F ζ hζ :=
    ⟨fun q => if q ∈ s then L q else J0.localLevel q, by
      filter_upwards [s.finite_toSet.compl_mem_cofinite] with q hq
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hq
      simp [hq, J0]⟩
  refine ⟨J, ?_⟩
  intro u hu
  obtain ⟨y, hy, hye⟩ := hu
  have hq : ∀ q, KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (y (Sum.inr q)) ∈
      (J.localLevel q).toOpenSubgroup := fun q => Subgroup.mem_iInf.mp hy.2 q
  have hstd (q : HeightOneSpectrum (𝓞 F)) :
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (y (Sum.inr q)) ∈
        (J0.localLevel q).toOpenSubgroup := by
    have h := hq q
    by_cases hs : q ∈ s
    · change _ ∈ (if q ∈ s then L q else J0.localLevel q).toOpenSubgroup at h
      rw [if_pos hs] at h
      exact hL q h
    · simpa only [J, if_neg hs] using h
  let x : ∀ q, (J0.localLevel q).toOpenSubgroup := fun q => ⟨_, hstd q⟩
  have hxu : ff x = u := by
    apply Subtype.ext
    change f x = u.val
    change scalarQuotient F ζ hζ (amalgamation F ζ hζ y) = u.val at hye
    rw [← hye]
    apply e.injective
    change e (e.symm _) = e (scalarQuotient F ζ hζ (amalgamation F ζ hζ y))
    rw [herule, e.apply_symm_apply]
    congr 1
    ext v
    cases v with
    | inl w => change 1 = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) (y (Sum.inl w)); rw [hy.1 w, map_one]
    | inr q => rfl
  rw [← hxu]
  apply hsub
  intro q hqs
  apply htL q (x q)
  have h := hq q
  change _ ∈ (if q ∈ s then L q else J0.localLevel q).toOpenSubgroup at h
  rwa [if_pos (Finset.mem_coe.mp hqs)] at h

def productLevel (J : ProductLevelData F ζ hζ) : FiniteCompactOpen F ζ hζ :=
  ⟨⟨(productSubgroup F ζ hζ J).comap (finiteSubgroup F ζ hζ).subtype,
      (productSubgroup_compact_open F ζ hζ J).2⟩,
    (productSubgroup_compact_open F ζ hζ J).1⟩

theorem finiteSubgroup_normal : (finiteSubgroup F ζ hζ).Normal := by
  rw [finiteSubgroup_eq_ker]
  infer_instance

end DedekindZetaZeroFree.ActualFiniteFactor

end

section

noncomputable section
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.ActualFiniteFactor
open NumberField IsDedekindDomain KPAdelicCoverRestrictedProduct
open scoped NumberField Classical Topology
attribute [local instance] KPAdelicCoverRestrictedProduct.pglLocalTopology
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem productLevel_rule (J : ProductLevelData F ζ hζ) (u : finiteSubgroup F ζ hζ) :
    u ∈ (productLevel F ζ hζ J).subgroup ↔
      ∃ x : RestrictedCover F ζ hζ,
        (∀ w : InfinitePlace F, x (Sum.inl w) = 1) ∧
        (∀ q : HeightOneSpectrum (𝓞 F),
          KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x (Sum.inr q)) ∈
            (J.localLevel q).toOpenSubgroup) ∧
        scalarQuotient F ζ hζ (amalgamation F ζ hζ x) = u.val := by
  change u.val ∈ productSubgroup F ζ hζ J ↔ _
  simp only [productSubgroup, Subgroup.mem_map, productTuples, Subgroup.mem_inf,
    Subgroup.mem_iInf, Subgroup.mem_comap]
  constructor
  · rintro ⟨x, ⟨hx, hq⟩, he⟩
    exact ⟨x, hx, hq, he⟩
  · rintro ⟨x, hx, hq, he⟩
    exact ⟨x, ⟨hx, hq⟩, he⟩

end DedekindZetaZeroFree.ActualFiniteFactor

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.IntegralCompletionCRT
section







namespace DedekindZetaZeroFree
noncomputable section
open NumberField IsDedekindDomain

abbrev finiteIntegralAdeles (F : Type*) [Field F] [NumberField F] :=
  (v : HeightOneSpectrum (𝓞 F)) → v.adicCompletionIntegers F

def integralDiagonal (F : Type*) [Field F] [NumberField F] :
    𝓞 F →+* finiteIntegralAdeles F :=
  Pi.ringHom (fun v => algebraMap (𝓞 F) (v.adicCompletionIntegers F))

theorem integralCompletion_dense (F : Type*) [Field F] [NumberField F] :
    DenseRange (integralDiagonal F) := by
  exact denseRange_ringOfIntegers_integralDiagonal F

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceBaseChange.IntegralApproximation
section








noncomputable section
open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TraceBaseChange

variable (F : Type*) [Field F] [NumberField F]

theorem integralProduct_dense :
    DenseRange (DedekindZetaZeroFree.integralDiagonal F) := by
  exact DedekindZetaZeroFree.integralCompletion_dense F

end DedekindZetaZeroFree.TraceBaseChange

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.TraceBaseChange.IntegralTensorEquivalence
section







noncomputable section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TraceBaseChange

variable (F : Type*) [Field F] [NumberField F]

abbrev PlacesAbove (p : Nat.Primes) :=
  FinitePlacesAbove ℚ F (Rat.HeightOneSpectrum.primesEquiv.symm p)

instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

noncomputable instance placesAboveFintype (p : Nat.Primes) : Fintype (PlacesAbove F p) :=
  finitePlacesAboveRationalPrimeFintype F p

abbrev IntegralProduct (p : Nat.Primes) :=
  (v : PlacesAbove F p) → v.val.adicCompletionIntegers F

abbrev FieldProduct (p : Nat.Primes) :=
  (v : PlacesAbove F p) → v.val.adicCompletion F

def fieldScalarMap (p : Nat.Primes) (v : PlacesAbove F p) :
    ℚ_[p] →+* v.val.adicCompletion F :=
  letI : Algebra ℚ ((Rat.HeightOneSpectrum.primesEquiv.symm p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  (finitePlaceAdicCompletionMap ℚ F _ v).comp
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).toRingEquiv.toRingHom

instance fieldAlgebra (p : Nat.Primes) (v : PlacesAbove F p) :
    Algebra ℚ_[p] (v.val.adicCompletion F) := (fieldScalarMap F p v).toAlgebra

def integerScalarMap (p : Nat.Primes) (v : PlacesAbove F p) :
    ℤ_[p] →+* v.val.adicCompletionIntegers F :=
  ((finitePlaceAdicCompletionMap ℚ F _ v).comp
    (((Rat.HeightOneSpectrum.primesEquiv.symm p).adicCompletionIntegers ℚ).subtype.comp
      (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toRingEquiv.toRingHom)).codRestrict
        (v.val.adicCompletionIntegers F) (by
          intro z
          apply mem_adicCompletionIntegers_of_norm_le_one
          apply (finitePlaceAdicCompletionMap_norm_le_one_iff ℚ F _ v _).mpr
          exact norm_le_one_of_mem_adicCompletionIntegers _
            ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p) z).property)

instance integerAlgebra (p : Nat.Primes) (v : PlacesAbove F p) :
    Algebra ℤ_[p] (v.val.adicCompletionIntegers F) := (integerScalarMap F p v).toAlgebra

instance integerTower (p : Nat.Primes) (v : PlacesAbove F p) :
    IsScalarTower ℤ ℤ_[p] (v.val.adicCompletionIntegers F) :=
  IsScalarTower.of_algebraMap_eq fun z => by simp

def integralDiagonalAt (p : Nat.Primes) : 𝓞 F →+* IntegralProduct F p :=
  Pi.ringHom fun v => algebraMap (𝓞 F) (v.val.adicCompletionIntegers F)

abbrev IntegralTensor (p : Nat.Primes) := ℤ_[p] ⊗[ℤ] 𝓞 F

instance integralTensorTopology (p : Nat.Primes) : TopologicalSpace (IntegralTensor F p) :=
  moduleTopology ℤ_[p] (IntegralTensor F p)

def integralTensorMap (p : Nat.Primes) :
    IntegralTensor F p →ₐ[ℤ_[p]] IntegralProduct F p :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (integralDiagonalAt F p).toIntAlgHom (fun _ _ => Commute.all _ _)

def fieldTensorEquiv (p : Nat.Primes) :
    (ℚ_[p] ⊗[ℚ] F) ≃+* FieldProduct F p :=
  letI : Algebra ℚ ((Rat.HeightOneSpectrum.primesEquiv.symm p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  (Algebra.TensorProduct.congr (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv
    (AlgEquiv.refl : F ≃ₐ[ℚ] F)).toRingEquiv.trans
      (finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := F) _)

def integralToFieldTensor (p : Nat.Primes) :
    IntegralTensor F p →ₗ[ℤ] (ℚ_[p] ⊗[ℚ] F) :=
  (TensorProduct.mapOfCompatibleSMul ℚ ℤ ℤ ℚ_[p] F).comp
    (TensorProduct.map (algebraMap ℤ_[p] ℚ_[p]).toIntAlgHom.toLinearMap
      (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)

theorem scalarMap_continuous (p : Nat.Primes) (v : PlacesAbove F p) :
    Continuous (integerScalarMap F p v) := by
  unfold integerScalarMap
  apply Continuous.subtype_mk
  refine (finitePlaceAdicCompletionMap_continuous (K := ℚ) (L := F)
    (Rat.HeightOneSpectrum.primesEquiv.symm p) v).comp ?_
  exact continuous_subtype_val.comp (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).continuous

theorem scalarMap_continuousSMul (p : Nat.Primes) (v : PlacesAbove F p) :
    ContinuousSMul ℤ_[p] (v.val.adicCompletionIntegers F) := by
  refine ⟨?_⟩
  have hcont := scalarMap_continuous F p v
  rw [show (fun q : ℤ_[p] × v.val.adicCompletionIntegers F => q.1 • q.2) =
      fun q => integerScalarMap F p v q.1 * q.2 from by
    funext q; rw [Algebra.smul_def]; rfl]
  exact (hcont.comp continuous_fst).mul continuous_snd

instance integralProduct_continuousSMul (p : Nat.Primes) :
    ContinuousSMul ℤ_[p] (IntegralProduct F p) := by
  haveI : ∀ v : PlacesAbove F p, ContinuousSMul ℤ_[p] (v.val.adicCompletionIntegers F) :=
    fun v => scalarMap_continuousSMul F p v
  exact inferInstance

theorem integralTensorMap_field_square (p : Nat.Primes) (x : IntegralTensor F p) :
    fieldTensorEquiv F p (integralToFieldTensor F p x) =
      fun v => ((integralTensorMap F p x v : v.val.adicCompletionIntegers F) :
        v.val.adicCompletion F) := by
  letI : Algebra ℚ ((Rat.HeightOneSpectrum.primesEquiv.symm p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  induction x using TensorProduct.induction_on with
  | zero => funext v; simp
  | add x y hx hy => funext v; simp_all
  | tmul a b =>
    funext v
    change finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := F) _
      (((Padic.adicCompletionEquiv (𝓞 ℚ) p) (a : ℚ_[p])) ⊗ₜ[ℚ] (b : F)) v = _
    rw [finitePlaceTensorRingEquivAboveAdic_tmul]
    simp only [integralTensorMap, Algebra.TensorProduct.lift_tmul,
      Algebra.ofId_apply, RingHom.toIntAlgHom_apply, integralDiagonalAt, Pi.ringHom_apply,
      Subring.coe_mul]
    change _ = (integerScalarMap F p v a : v.val.adicCompletion F) *
      algebraMap F (v.val.adicCompletion F) (b : F)
    congr 1
    exact (PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) p a).symm ▸ rfl

theorem integralTensorMap_topology_bijective (p : Nat.Primes) :
    Module.Free ℤ_[p] (IntegralTensor F p) ∧
    Module.Finite ℤ_[p] (IntegralTensor F p) ∧
    CompactSpace (IntegralTensor F p) ∧
    Continuous (integralTensorMap F p) ∧
    IsClosed (Set.range (integralTensorMap F p)) ∧
    DenseRange (integralTensorMap F p) ∧
    Function.Bijective (integralTensorMap F p) := by
  classical
  letI : IsModuleTopology ℤ_[p] (IntegralTensor F p) := ⟨rfl⟩
  letI := IsModuleTopology.toContinuousAdd ℤ_[p] (IntegralTensor F p)
  letI : CompactSpace (IntegralTensor F p) :=
    Module.Finite.compactSpace ℤ_[p] (IntegralTensor F p)
  letI : ∀ v : PlacesAbove F p, ContinuousSMul ℤ_[p] (v.val.adicCompletionIntegers F) :=
    fun v => ⟨by
      change Continuous (fun z : ℤ_[p] × v.val.adicCompletionIntegers F =>
        integerScalarMap F p v z.1 * z.2)
      have h : Continuous (integerScalarMap F p v) := by
        apply continuous_induced_rng.mpr
        exact (finitePlaceAdicCompletionMap_continuous ℚ F _ v).comp
          (continuous_subtype_val.comp (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).continuous)
      exact (h.comp continuous_fst).mul continuous_snd⟩
  have hc : Continuous (integralTensorMap F p) :=
    IsModuleTopology.continuous_of_linearMap (integralTensorMap F p).toLinearMap
  have hclosed : IsClosed (Set.range (integralTensorMap F p)) :=
    (isCompact_range hc).isClosed
  have hd : DenseRange (integralTensorMap F p) := by
    let r : DedekindZetaZeroFree.finiteIntegralAdeles F → IntegralProduct F p :=
      fun x v => x v.val
    have hr : Function.Surjective r := by
      intro y
      refine ⟨fun v => if h : finitePlaceBelow (K := ℚ) v =
        Rat.HeightOneSpectrum.primesEquiv.symm p then y ⟨v, h⟩ else 0, ?_⟩
      funext v
      simp [r, v.property]
    have hd := hr.denseRange.comp (integralProduct_dense F)
      (by fun_prop : Continuous r)
    apply Dense.mono _ hd
    rintro _ ⟨a, rfl⟩
    refine ⟨1 ⊗ₜ[ℤ] a, ?_⟩
    funext v
    simp [r, DedekindZetaZeroFree.integralDiagonal, integralTensorMap, integralDiagonalAt,
      Pi.ringHom_apply]
    rfl
  have hi : Function.Injective (integralToFieldTensor F p) := by
    letI : TensorProduct.CompatibleSMul ℤ ℚ ℚ_[p] F :=
      IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors ℤ) ℚ ℚ_[p] F
    apply Function.Injective.comp
      (TensorProduct.equivOfCompatibleSMul ℚ ℤ ℤ ℚ_[p] F).injective
    apply TensorProduct.map_injective_of_flat_flat
    · exact Subtype.coe_injective
    · exact RingOfIntegers.coe_injective
  refine ⟨inferInstance, inferInstance, inferInstance, hc, hclosed, hd, ?_, ?_⟩
  · intro x y hxy
    apply hi
    apply (fieldTensorEquiv F p).injective
    rw [integralTensorMap_field_square, integralTensorMap_field_square, hxy]
  · rw [← Set.range_eq_univ]
    rw [← hclosed.closure_eq]
    exact hd.closure_range

def integralTensorEquiv (p : Nat.Primes) :
    IntegralTensor F p ≃ₐ[ℤ_[p]] IntegralProduct F p :=
  AlgEquiv.ofBijective (integralTensorMap F p)
    (integralTensorMap_topology_bijective F p).2.2.2.2.2.2

end DedekindZetaZeroFree.TraceBaseChange

end

end
