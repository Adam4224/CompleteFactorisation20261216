-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0408
public import DZ436.P0418
public import DZ436.P0413
public import DZ436.P0419
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0367
public import DZ436.P0409
public import DZ436.P0219
public import DZ436.P0319
public import DZ436.P0417
public import DZ436.P0379
public import DZ436.P0302
public import DZ436.P0416
public import DZ436.P0394
public import DZ436.P0397
public import DZ436.P0435

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.LocalErrorBounds
section









noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

namespace LocalExponentHelpers

open scoped BigOperators

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def shellRestriction (C : Context Q) : Context Q :=
  { C with lam := fun b => if b ∈ Sieve.paperShell F c C.N then C.lam b else 0 }

theorem shellRestriction_support (C : Context Q) :
    Function.support (shellRestriction C).lam ⊆
      (Sieve.paperShell F c C.N : Set (Ideal (𝓞 F))) := by
  intro b hb
  change b ∈ Sieve.paperShell F c C.N
  by_contra h
  exact hb (by simp [shellRestriction, h])

theorem shellRestriction_energy (C : Context Q) :
    Sieve.energy F c C.N (shellRestriction C).lam =
      Sieve.energy F c C.N C.lam := by
  apply Finset.sum_congr rfl
  intro b hb
  simp [shellRestriction, hb]

theorem shellRestriction_validPair (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) :
    (shellRestriction C).ValidPair p ↔ C.ValidPair p := by
  constructor <;> intro h <;> cases h <;> constructor <;> assumption

theorem shellRestriction_pairs (C : Context Q) :
    (shellRestriction C).pairs = C.pairs := by
  ext p
  simp only [Context.pairs, Finset.mem_filter, Finset.mem_product,
    shellRestriction_validPair]
  rfl

theorem shellRestriction_E3 (C : Context Q) (B : ℝ) (unit : Bool) :
    E3 (shellRestriction C) B unit = E3 C B unit := by
  unfold E3 Context.pairSum
  rw [shellRestriction_pairs]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p ∈ C.pairs := hp
  have hpc := (Finset.mem_filter.mp hp').1
  have hc1 := (Finset.mem_product.mp hpc).1
  have hc2 := (Finset.mem_product.mp hpc).2
  have hs1 := (Finset.mem_filter.mp hc1).2.1
  have hs2 := (Finset.mem_filter.mp hc2).2.1
  have hv : C.ValidPair p := (Finset.mem_filter.mp hp).2
  have hv' := (shellRestriction_validPair C p).mpr hv
  rw [dif_pos hv', dif_pos hv]
  simp only [shellRestriction, Context.coefficient, hs1, hs2, if_pos]
  rfl

theorem finiteSup_mul_le (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (k R : ℝ) (hk : 0 < k) (hR : 0 ≤ R)
    (h : ∀ P ∈ S, k * f P ≤ R) :
    k * ErrorRectangles.finiteSup S f ≤ R := by
  rw [mul_comm, ← le_div_iff₀ hk]
  apply csSup_le
  · exact ⟨0, Or.inl rfl⟩
  rintro z (hz | ⟨P, hP, rfl⟩)
  · have hz0 : z = 0 := hz
    simpa only [hz0] using div_nonneg hR hk.le
  · exact (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using h P hP)

theorem prefix_U_nonneg (B X : ℝ) : 0 ≤ ErrorRectangles.U Q B X := by
  unfold ErrorRectangles.U
  dsimp only
  by_cases h : BddAbove ({0} ∪ {z : ℝ | ∃ lam : Ideal (𝓞 F) → ℂ,
    (∑ b ∈ Sieve.idealAdmissibleFinset F c (2 * X), ‖lam b‖ ^ 2) ≤ 1 ∧
    z = ∑ a ∈ Sieve.idealAdmissibleFinset F c (2 * B),
      ‖∑ b ∈ Sieve.idealAdmissibleFinset F c (2 * X), lam b * (Q.χ b) a‖ ^ 2})
  · exact le_csSup h (Or.inl rfl)
  · rw [Real.sSup_of_not_bddAbove h]

private theorem max_prefix_bound (B M N n P η A : ℝ)
    (hB : 1 ≤ B) (hBM : B ≤ M) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hP : 1 ≤ P) (hη : 0 ≤ η) (hA : 0 ≤ A) :
    A * (B * max 1 (N / (n * P))) ^ η ≤ A * (2 * (M*N)) ^ η := by
  have hnP : 1 ≤ n*P := by nlinarith
  have hN0 : 0 ≤ N := by linarith
  have hx : max 1 (N/(n*P)) ≤ 2*N := max_le (by linarith)
    ((div_le_self hN0 hnP).trans (by linarith))
  have hbase : B * max 1 (N/(n*P)) ≤ 2*(M*N) := by
    calc _ ≤ B*(2*N) := mul_le_mul_of_nonneg_left hx (by linarith)
         _ ≤ M*(2*N) := mul_le_mul_of_nonneg_right hBM (by positivity)
         _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hη) hA

private theorem rectangle_thresholds (C : Context Q) (B α η A : ℝ)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d)
    (hnN : norm C.d ≤ 2*C.N) (hB : 1 ≤ B) (hBM : B ≤ C.M)
    (hα : α ∈ Set.Icc (1:ℝ) 2) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hb : ∀ X, 0 < X → ErrorRectangles.U Q B X ≤
      A * (B * max 1 X)^η * (max 1 X + B^α))
    (P : ℝ × ℝ) (hP : P ∈ ErrorRectangles.rectangles C) :
    let L := A * (2*(C.M*C.N))^η
    (∀ a : ℝ, 0 < a → a*C.N/(norm C.d*Real.sqrt (B*C.M)) ≤ P.1*P.2 →
      Real.sqrt (C.M/B) * ErrorRectangles.largeScore C B P ≤
        L*(2*C.M/a + Real.sqrt C.M*B^(α-1/2))) ∧
    (∀ a t : ℝ, 0 < a → 1 ≤ t →
      a*Real.sqrt (C.M/B)/(norm C.d*t) ≤ P.1*P.2 →
      Real.sqrt (C.M/B) * ErrorRectangles.largeScore C B P ≤
        L*(2*C.N*t/a + Real.sqrt C.M*B^(α-1/2))) ∧
    (∀ t : ℝ, 1 ≤ t → P.1*P.2 ≤ t*C.N/Real.sqrt (B*C.M) →
      C.estimatePrefactor * ErrorRectangles.originScore C B P ≤
        L*(2*C.M + norm C.d*t*(Real.sqrt C.M*B^(α-1/2)))) := by
  obtain ⟨h1, h2, hp1, hp2⟩ := ErrorRectangles.rectangle_endpoints C P hP
  have hn0 : 0 < norm C.d := by linarith
  have bound : ∀ T : ℝ, 1 ≤ T →
      ErrorRectangles.U Q B (C.N/(norm C.d*T)) ≤
        (A*(2*(C.M*C.N))^η)*(max 1 ((C.N/norm C.d)/T)+B^α) := by
    intro T hT
    have ht0 : 0 < T := by linarith
    calc _ ≤ A*(B*max 1 (C.N/(norm C.d*T)))^η *
        (max 1 (C.N/(norm C.d*T))+B^α) := hb _ (by positivity)
      _ ≤ A*(2*(C.M*C.N))^η *
        (max 1 (C.N/(norm C.d*T))+B^α) :=
          mul_le_mul_of_nonneg_right
            (max_prefix_bound B C.M C.N (norm C.d) T η A hB hBM hN hn hT hη hA)
            (by positivity)
      _ = _ := by rw [div_div]
  have hh := Sieve.bilinear_rectangle_three_thresholds C.M C.N (norm C.d) B α
    P.1 P.2 (ErrorRectangles.U Q B (C.N/(norm C.d*P.1)))
    (ErrorRectangles.U Q B (C.N/(norm C.d*P.2))) (A*(2*(C.M*C.N))^η)
    hM hN hn hB hnN hα ⟨h1, by simpa [mul_div_assoc] using hp1⟩
    ⟨h2, by simpa [mul_div_assoc] using hp2⟩
    (prefix_U_nonneg _ _) (prefix_U_nonneg _ _) (by positivity)
    (bound _ h1) (bound _ h2)
  have hs : ErrorRectangles.largeScore C B P =
      Real.sqrt (ErrorRectangles.U Q B (C.N/(norm C.d*P.1)) *
      ErrorRectangles.U Q B (C.N/(norm C.d*P.2))/(P.1*P.2)) := by
    rw [ErrorRectangles.largeScore, Real.sqrt_div (mul_nonneg
      (prefix_U_nonneg _ _) (prefix_U_nonneg _ _))]
  have ho : ErrorRectangles.originScore C B P =
      Real.sqrt ((P.1*P.2)*ErrorRectangles.U Q B (C.N/(norm C.d*P.1))*
        ErrorRectangles.U Q B (C.N/(norm C.d*P.2))) := by
    rw [ErrorRectangles.originScore, ← Real.sqrt_mul (by nlinarith : 0 ≤ P.1*P.2)]
    congr 1; ring
  simpa only [hs, ho, Context.estimatePrefactor] using ⟨hh.1, hh.2.1, hh.2.2.1⟩

section
open MiddleFinite
private lemma middle_rectangle_bound (A η α B M N n θ Cq : ℝ)
    (hA : 0 < A) (hη : 0 ≤ η) (hB : 1 ≤ B) (hBM : B ≤ M)
    (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hU0 : ∀ X, 0 < X → 0 ≤ U Q B X)
    (hU : ∀ X, 0 < X → U Q B X ≤ A * (B * max 1 X) ^ η * (max 1 X + B ^ α))
    (ij : ℕ × ℕ) (hij : ij ∈ rectangles F B M N n θ Cq) :
    rectangleValue Q B N n ij ≤
      2 * A * (2 * (M*N)) ^ η *
        (N / n + B ^ α * (Cq*N*θ / Real.sqrt (B*M))) := by
  have hB0 : 0 < B := by linarith
  have hM : 1 ≤ M := hB.trans hBM
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨_, h1, h2, hp, _⟩ := (Finset.mem_filter.mp hij)
  let P := divisorScale ij.1
  let S := divisorScale ij.2
  have hP : 1 ≤ P := by dsimp [P, S, divisorScale]; exact one_le_pow₀ (by norm_num)
  have hS : 1 ≤ S := by dsimp [P, S, divisorScale]; exact one_le_pow₀ (by norm_num)
  have hP0 : 0 < P := by linarith
  have hS0 : 0 < S := by linarith
  have bound : ∀ T : ℝ, 1 ≤ T → T ≤ 2*N/n →
      U Q B (N/(n*T)) ≤ A * (2*(M*N))^η * (2*N/(n*T) + B^α) := by
    intro T hT hTn
    have hT0 : 0 < T := by linarith
    have hX : 0 < N/(n*T) := by positivity
    have ht : 1 ≤ 2*N/(n*T) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hn0).mp hTn
      nlinarith
    have hx : max 1 (N/(n*T)) ≤ 2*N/(n*T) := max_le ht (by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith)
    have hnT : 1 ≤ n*T := by nlinarith
    have hbx : B * max 1 (N/(n*T)) ≤ 2*(M*N) := by
      have hxx : 2*N/(n*T) ≤ 2*N := div_le_self (by positivity) hnT
      calc B * max 1 (N/(n*T)) ≤ B * (2*N) := mul_le_mul_of_nonneg_left (hx.trans hxx) hB0.le
           _ ≤ M * (2*N) := mul_le_mul_of_nonneg_right hBM (by positivity)
           _ = _ := by ring
    calc U Q B (N/(n*T)) ≤ A*(B*max 1 (N/(n*T)))^η*(max 1 (N/(n*T))+B^α) := hU _ hX
      _ ≤ A*(2*(M*N))^η*(2*N/(n*T)+B^α) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbx hη) hA.le
        · linarith
        · positivity
        · positivity
  have hu := bound P hP h1
  have hv := bound S hS h2
  have hu0 := hU0 _ (by positivity : 0 < N/(n*P))
  have hv0 := hU0 _ (by positivity : 0 < N/(n*S))
  have hps : 0 ≤ P*S := by positivity
  have hsum : P+S ≤ 2*(P*S) := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hS)]
  have hps1 : 1 ≤ P*S := by nlinarith
  have ht : 0 ≤ Cq*N*θ / Real.sqrt (B*M) := le_trans (by positivity : 0 ≤ P*S) hp
  have hprod : P*S*U Q B (N/(n*P))*U Q B (N/(n*S)) ≤
      (2*A*(2*(M*N))^η*(N/n+B^α*(P*S)))^2 := by
    calc P*S*U Q B (N/(n*P))*U Q B (N/(n*S))
        ≤ P*S*(A*(2*(M*N))^η*(2*N/(n*P)+B^α)) * (A*(2*(M*N))^η*(2*N/(n*S)+B^α)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hu hps) hv hv0 (by positivity)
      _ ≤ _ := by
        have hq : 0 ≤ N/n := by positivity
        have hb : 0 ≤ B^α := Real.rpow_nonneg hB0.le _
        have halg : P*S*(2*N/(n*P)+B^α)*(2*N/(n*S)+B^α) =
            4*(N/n)^2 + 2*(N/n)*B^α*(P+S) + (B^α)^2*(P*S) := by
          field_simp; ring
        have hs := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(N/n)*B^α)
        have hpp : P*S ≤ (P*S)^2 := by nlinarith
        have hh := mul_le_mul_of_nonneg_left hpp (sq_nonneg (B^α))
        have hvv : P*S*(2*N/(n*P)+B^α)*(2*N/(n*S)+B^α) ≤ (2*(N/n+B^α*(P*S)))^2 := by rw [halg]; nlinarith [sq_nonneg (B^α*(P*S)), mul_nonneg hq (mul_nonneg hb hps)]
        have hc := mul_le_mul_of_nonneg_left hvv (sq_nonneg (A*(2*(M*N))^η))
        nlinarith only [hc]
  unfold rectangleValue
  change Real.sqrt (P*S*U Q B (N/(n*P))*U Q B (N/(n*S))) ≤ _
  calc _ ≤ 2*A*(2*(M*N))^η*(N/n+B^α*(P*S)) := (Real.sqrt_le_left (by positivity)).mpr hprod
       _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hB0.le α)) _) (by positivity)
private lemma middle_R_bound (A η α B M N n θ Cq : ℝ)
    (hA : 0 < A) (hη : 0 ≤ η) (hB : 1 ≤ B) (hBM : B ≤ M)
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hθ : 1 ≤ θ) (hCq : 1 ≤ Cq)
    (hU0 : ∀ X, 0 < X → 0 ≤ U Q B X)
    (hU : ∀ X, 0 < X → U Q B X ≤ A * (B * max 1 X) ^ η * (max 1 X + B ^ α)) :
    (n*M/N) * MiddleFinite.R Q B M N n θ Cq ≤
      (2*A*2^η*Cq) * (M*N)^η * n * θ *
        (M + Real.sqrt M * B^(α-1/2)) := by
  have hM : 1 ≤ M := hB.trans hBM
  have hB0 : 0 < B := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hn0 : 0 < n := by linarith
  have hR : MiddleFinite.R Q B M N n θ Cq ≤
      2*A*(2*(M*N))^η*(N/n+B^α*(Cq*N*θ/Real.sqrt (B*M))) := by
    apply csSup_le
    · exact ⟨0, Or.inl (Set.mem_singleton 0)⟩
    · intro z hz
      rcases hz with hz | ⟨ij, hij, rfl⟩
      · simp only [Set.mem_singleton_iff] at hz
        subst z; positivity
      · exact middle_rectangle_bound A η α B M N n θ Cq hA hη hB hBM hN hn hU0 hU ij hij
  have hid : (n*M/N)*(N/n+B^α*(Cq*N*θ/Real.sqrt (B*M))) =
      M + Cq*n*θ*Real.sqrt M*B^(α-1/2) := by
    rw [Real.sqrt_mul hB0.le, Real.rpow_sub hB0, ← Real.sqrt_eq_rpow]
    have hsM : (Real.sqrt M)^2 = M := Real.sq_sqrt hM0.le
    have hsM0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
    have hsB0 : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB0).ne'
    field_simp
    linear_combination -(n * B ^ α * Cq * θ) * hsM
  have hnt : 1 ≤ n*θ := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hθ)]
  have hh : 1 ≤ Cq*n*θ := by nlinarith [mul_nonneg (sub_nonneg.mpr hCq) (sub_nonneg.mpr hnt)]
  calc (n*M/N)*MiddleFinite.R Q B M N n θ Cq ≤
      (n*M/N)*(2*A*(2*(M*N))^η*(N/n+B^α*(Cq*N*θ/Real.sqrt (B*M)))) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
    _ = 2*A*2^η*(M*N)^η*(M+Cq*n*θ*Real.sqrt M*B^(α-1/2)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      calc _ = 2*A*2^η*(M*N)^η*((n*M/N)*(N/n+B^α*(Cq*N*θ/Real.sqrt (B*M)))) := by ring
           _ = _ := by rw [hid]
    _ ≤ _ := by
      have hm : M ≤ Cq*n*θ*M := by nlinarith
      have ht := mul_le_mul_of_nonneg_left (add_le_add_right hm (Cq*n*θ*Real.sqrt M*B^(α-1/2))) (by positivity : 0 ≤ 2*A*2^η*(M*N)^η)
      convert ht using 1 <;> ring

end
private theorem loss_bound (X n ζ δ Cj C0 : ℝ) (hX : 1 ≤ X)
    (hn : 0 ≤ n) (hnX : n ≤ 2*X) (hζ : 0 < ζ) (hδ : 0 < δ)
    (hj : Cj ≤ C0) (h0 : 0 ≤ C0) :
    (X*n)^(ζ/4) * X^(Cj*δ) * (2*X)^(ζ/4) * X^δ ≤
      2^(ζ/2) * X^(8*ζ+(C0+2)*δ) := by
  have hx0 : 0 < X := by linarith
  have hp : (X*n)^(ζ/4) ≤ (2*(X*X))^(ζ/4) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  have he : (2*(X*X))^(ζ/4) * X^(Cj*δ) * (2*X)^(ζ/4) * X^δ =
      2^(ζ/2) * X^(3*ζ/4+(Cj+1)*δ) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
      Real.mul_rpow hx0.le hx0.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le]
    calc
      _ = (2^(ζ/4)*2^(ζ/4)) * (((X^(ζ/4)*X^(ζ/4))*X^(Cj*δ))*X^(ζ/4)*X^δ) := by ring
      _ = _ := by
        simp only [← Real.rpow_add hx0, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1 <;> (congr 1 <;> ring)
  calc _ ≤ (2*(X*X))^(ζ/4) * X^(Cj*δ) * (2*X)^(ζ/4) * X^δ := by gcongr
       _ = _ := he
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         apply Real.rpow_le_rpow_of_exponent_le hX
         nlinarith

private theorem shape_bound (M N n θ H a u : ℝ)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hn : 1 ≤ n) (ht : 1 ≤ θ)
    (hu : 0 ≤ u) (ha : 0 < a) (hH : 2/a+2 ≤ H) :
    2*M/a+u ≤ H*n*θ*(M+N+u) ∧
    2*N*θ/a+u ≤ H*n*θ*(M+N+u) := by
  have hnt : 1 ≤ n*θ := by nlinarith
  have h0 : 0 ≤ 2/a := by positivity
  have hh0 : 0 ≤ H := by linarith
  have hh1 : 1 ≤ H := by linarith
  have hHnt : H ≤ H*n*θ := by nlinarith
  have hHn : H ≤ H*n := by nlinarith
  have hMu : 2*M/a ≤ H*M := by rw [mul_div_right_comm]; nlinarith
  have hNu : 2*N*θ/a ≤ H*n*θ*N := by
    have : 2/a ≤ H*n := by linarith
    calc _ = (2/a)*(θ*N) := by ring
         _ ≤ (H*n)*(θ*N) := mul_le_mul_of_nonneg_right this (by positivity)
         _ = _ := by ring
  have hSu : u ≤ H*n*θ*u := by nlinarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hHnt) hM, mul_nonneg (by positivity : 0 ≤ H*n*θ) hN]
  · nlinarith [mul_nonneg (by positivity : 0 ≤ H*n*θ) hM]

private theorem upper_shape (M N n θ H t u : ℝ)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hn : 1 ≤ n) (ht : 1 ≤ θ)
    (hu : 0 ≤ u) (hH : 2 ≤ H) (htt : t ≤ H) :
    2*M+n*t*θ*u ≤ H*n*θ*(M+N+u) := by
  have hnt : 1 ≤ n*θ := by nlinarith
  have hHM : 2*M ≤ H*n*θ*M := by
    have : 2 ≤ H*n*θ := by nlinarith
    nlinarith
  have hHu : n*t*θ*u ≤ H*n*θ*u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htt) (by positivity : 0 ≤ n*θ*u)]
  nlinarith [mul_nonneg (by positivity : 0 ≤ H*n*θ) hN]

private theorem envelope_bounds (C : Context Q) (B α η A H : ℝ)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d)
    (hnN : norm C.d ≤ 2*C.N) (hB : 1 ≤ B) (hBM : B ≤ C.M)
    (hδ : 0 < C.δ) (hα : α ∈ Set.Icc (1:ℝ) 2) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hH4 : 4/ErrorRectangles.lowerConstant c + 2 ≤ H)
    (hHu : ErrorRectangles.upperConstant c ≤ H) (hH2 : 2 ≤ H)
    (hb : ∀ X, 0 < X → ErrorRectangles.U Q B X ≤
      A * (B * max 1 X)^η * (max 1 X + B^α)) :
    let R := A*(2*(C.M*C.N))^η*H*norm C.d*(C.M*C.N)^C.δ*
      (C.M+C.N+Real.sqrt C.M*B^(α-1/2))
    Real.sqrt (C.M/B)*ErrorRectangles.dualEnvelope C B ≤ R ∧
    C.estimatePrefactor*ErrorRectangles.originEnvelope C B ≤ R ∧
    Real.sqrt (C.M/B)*ErrorRectangles.directEnvelope C B ≤ R ∧
    Real.sqrt (C.M/B)*ErrorRectangles.middleEnvelope C B ≤ R := by
  let θ := (C.M*C.N)^C.δ
  let L := A*(2*(C.M*C.N))^η
  let S := C.M+C.N+Real.sqrt C.M*B^(α-1/2)
  have hM0 : 0 < C.M := by linarith
  have hN0 : 0 < C.N := by linarith
  have hn0 : 0 < norm C.d := by linarith
  have hB0 : 0 < B := by linarith
  have hMN : 1 ≤ C.M*C.N := by nlinarith
  have ht : 1 ≤ θ := Real.one_le_rpow hMN hδ.le
  have ht0 : 0 < θ := by linarith
  have ha : 0 < ErrorRectangles.lowerConstant c := by
    unfold ErrorRectangles.lowerConstant; positivity
  have hH : 2/ErrorRectangles.lowerConstant c + 2 ≤ H := by
    have hh : 0 ≤ 2 / ErrorRectangles.lowerConstant c := by positivity
    have hid : 4 / ErrorRectangles.lowerConstant c =
        2 * (2 / ErrorRectangles.lowerConstant c) := by ring
    rw [hid] at hH4
    linarith
  have ha5 : 0 < ErrorRectangles.lowerConstant c / 2 := by positivity
  have hH5 : 2 / (ErrorRectangles.lowerConstant c / 2) + 2 ≤ H := by
    convert hH4 using 1 <;> field_simp <;> ring
  have hsh5 := shape_bound C.M C.N (norm C.d) θ H (ErrorRectangles.lowerConstant c / 2)
    (Real.sqrt C.M*B^(α-1/2)) hM0.le hN0.le hn ht (by positivity) ha5 hH5
  have hR0 : 0 ≤ L*H*norm C.d*θ*S := by dsimp [L,S]; positivity
  have hsh := shape_bound C.M C.N (norm C.d) θ H (ErrorRectangles.lowerConstant c)
    (Real.sqrt C.M*B^(α-1/2)) hM0.le hN0.le hn ht (by positivity) ha hH
  have hS := fun P hP => rectangle_thresholds C B α η A hM hN hn hnN hB hBM hα hη hA hb P hP
  have scale : ∀ r, r ≤ H*norm C.d*θ*S → L*r ≤ L*H*norm C.d*θ*S := by
    intro r hr
    convert mul_le_mul_of_nonneg_left hr (show 0 ≤ L by dsimp [L]; positivity) using 1 <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply finiteSup_mul_le _ _ _ _ (by positivity) hR0
    intro P hP
    obtain ⟨hp, hthr⟩ := Finset.mem_filter.mp hP
    apply le_trans ((hS P hp).1 _ ha ?_) (scale _ hsh.1)
    exact le_trans (le_mul_of_one_le_right (by positivity) ht) hthr
  · apply finiteSup_mul_le _ _ _ _ (by dsimp [Context.estimatePrefactor]; positivity) hR0
    intro P hP
    obtain ⟨hp, hthr⟩ := Finset.mem_filter.mp hP
    have hu1 : 1 ≤ ErrorRectangles.upperConstant c := by
      unfold ErrorRectangles.upperConstant; have := le_max_left (1:ℝ) (norm c); linarith
    have hut : 1 ≤ ErrorRectangles.upperConstant c*θ := by nlinarith
    apply le_trans ((hS P hp).2.2 (ErrorRectangles.upperConstant c*θ) hut ?_) ?_
    · convert hthr using 1 <;> dsimp [θ] <;> ring
    · apply scale
      simpa only [S, mul_assoc, mul_left_comm, mul_comm] using
        upper_shape C.M C.N (norm C.d) θ H (ErrorRectangles.upperConstant c)
          (Real.sqrt C.M*B^(α-1/2)) hM0.le hN0.le hn ht (by positivity) hH2 hHu
  · apply finiteSup_mul_le _ _ _ _ (by positivity) hR0
    intro P hP
    obtain ⟨hp, hthr⟩ := Finset.mem_filter.mp hP
    apply le_trans ((hS P hp).2.1 _ 1 ha le_rfl ?_) (scale _ ?_)
    · simp only [mul_one]
      have hh := le_mul_of_one_le_right (show 0 ≤ ErrorRectangles.lowerConstant c * Real.sqrt (C.M/B)/norm C.d by positivity) ht
      exact le_trans hh (by convert hthr using 1; dsimp [θ]; ring)
    · simpa only [mul_one] using (shape_bound C.M C.N (norm C.d) θ H
        (ErrorRectangles.lowerConstant c) (Real.sqrt C.M*B^(α-1/2))
        hM0.le hN0.le hn ht (by positivity) ha hH).2.trans' (by
          have := ht
          have hh : 2*C.N/ErrorRectangles.lowerConstant c ≤
              2*C.N*θ/ErrorRectangles.lowerConstant c := by
                calc
                  _ ≤ (2*C.N/ErrorRectangles.lowerConstant c)*θ :=
                    le_mul_of_one_le_right (by positivity) ht
                  _ = _ := by ring
          linarith)
  · apply finiteSup_mul_le _ _ _ _ (by positivity) hR0
    intro P hP
    obtain ⟨hp, hthr⟩ := Finset.mem_filter.mp hP
    apply le_trans ((hS P hp).2.1 _ θ ha5 ht ?_) (scale _ hsh5.2)
    change (ErrorRectangles.lowerConstant c / 2)*Real.sqrt (C.M/B)*(C.M*C.N)^(-C.δ)/norm C.d ≤ P.1*P.2 at hthr
    rw [Real.rpow_neg (by positivity : 0 ≤ C.M*C.N)] at hthr
    convert hthr using 1 <;> dsimp [θ] <;> ring

private theorem combine_bound (X n ζ δ Cj C0 Ai A0 H S E e : ℝ)
    (hX : 1 ≤ X) (hn : 1 ≤ n) (hnX : n ≤ 2*X) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hj : Cj ≤ C0) (hC0 : 0 ≤ C0)
    (hAi : 0 ≤ Ai) (hA0 : 0 ≤ A0) (hH : 0 ≤ H)
    (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hb : e ≤ Ai*(X*n)^(ζ/4)*X^(Cj*δ)*
      (A0*(2*X)^(ζ/4)*H*n*X^δ*S)*E) :
    e ≤ Ai*A0*H*2^(ζ/2)*n*X^(8*ζ+(C0+2)*δ)*S*E := by
  have hp := loss_bound X n ζ δ Cj C0 hX (by linarith) hnX hζ hδ hj hC0
  have hs : 0 ≤ Ai*A0*H*n*S*E := by positivity
  calc
    e ≤ _ := hb
    _ = (Ai*A0*H*n*S*E) *
        ((X*n)^(ζ/4)*X^(Cj*δ)*(2*X)^(ζ/4)*X^δ) := by ring
    _ ≤ (Ai*A0*H*n*S*E) *
        (2^(ζ/2)*X^(8*ζ+(C0+2)*δ)) := mul_le_mul_of_nonneg_left hp hs
    _ = _ := by ring

end LocalExponentHelpers

theorem bilinear_error_local_exponent_bound
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c)
    (hF : NumberField.IsTotallyComplex F)
    (W : ℝ → ℝ) (hW : Sieve.SieveWeight W) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ (α : ℝ), α ∈ Set.Icc (1 : ℝ) 2 →
      Sieve.HasSieveExponent F c Q α →
      ∀ (ζ δ : ℝ), 0 < ζ → 0 < δ →
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ (M N K : ℝ), 1 ≤ M → 1 ≤ N → 1 ≤ K → K ≤ M →
        ∀ (d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥) (hd : Squarefree d)
          (hdc : d ⊔ c = ⊤),
        1 ≤ (Ideal.absNorm d : ℝ) → (Ideal.absNorm d : ℝ) ≤ 2 * N →
        ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ) (B : ℝ) (unit : Bool),
        1 ≤ B → B ≤ K → (unit = true → B = 1) →
        let C : Context Q := {
          D := D, core := core, hF := hF,
          M := M, N := N, K := K, δ := δ, W := W, hW := hW,
          d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
        ‖E1 C B unit‖ + ‖E2 C B unit‖ + ‖E3 C B unit‖ +
            ‖E4 C B unit‖ + ‖E5 C B unit‖ ≤
          A * (Ideal.absNorm d : ℝ) * Real.rpow (M * N) (8 * ζ + (C0 + 2) * δ) *
            (M + N + Real.sqrt M * Real.rpow B (α - 1 / 2)) *
            Sieve.energy F c N lam := by
  obtain ⟨C5, hC5, h5⟩ := bilinear_error_middle_direct D core hF W hW
  obtain ⟨Cq, hCq, C3, hC3, h3⟩ :=
    bilinear_error_middle_dual F c Q D core hF W hW
  let C0 := max C3 C5
  refine ⟨C0, le_trans hC3 (le_max_left _ _), ?_⟩
  intro α hα hE ζ δ hζ hδ
  have hη : 0 < ζ/4 := by linarith
  obtain ⟨A1, hA1, he1⟩ := bilinear_error_large_dual D W δ hδ (ζ/4) hη
  obtain ⟨A2, hA2, he2⟩ := bilinear_error_origin D W δ hδ (ζ/4) hη
  obtain ⟨A4, hA4, he4⟩ := bilinear_error_large_direct D W δ hδ (ζ/4) hη
  obtain ⟨A5, hA5, he5⟩ := h5 (ζ/4) hη
  obtain ⟨A3, hA3, he3⟩ := h3 (ζ/4) hη
  have hrec := (DedekindZetaZeroFree.LargeSieve.algebra_normalized_reciprocity F c Q D.bad
    D.bad_ne_bot D.original_dvd_bad (fun a ha hac =>
      ⟨D.index_dvd_conductor a ha hac, D.conductor_dvd_index_bad a ha hac⟩)).2.1
  rw [core] at hrec
  obtain ⟨Ap, hAp, hp⟩ := ErrorRectangles.U_le_of_exponent Q D.original_ne_bot
    hrec α hα hE (ζ/4) hη
  obtain ⟨As, hAs, hs⟩ := ErrorRectangles.U_le_of_exponent Q D.original_ne_bot
    hrec α hα hE (ζ/4) hη
  let A0 := max Ap As
  let H := 4/ErrorRectangles.lowerConstant c + 2 + ErrorRectangles.upperConstant c + 2*Cq
  have ha : 0 < ErrorRectangles.lowerConstant c := by
    unfold ErrorRectangles.lowerConstant; positivity
  have hu : 0 ≤ ErrorRectangles.upperConstant c := by
    unfold ErrorRectangles.upperConstant; positivity
  have hH : 4/ErrorRectangles.lowerConstant c + 2 ≤ H := by
    dsimp [H]
    have hh : 0 ≤ 4 / ErrorRectangles.lowerConstant c := by positivity
    linarith
  have hHu : ErrorRectangles.upperConstant c ≤ H := by
    dsimp [H]
    have hh : 0 ≤ 4 / ErrorRectangles.lowerConstant c := by positivity
    linarith
  have hHC : 2*Cq ≤ H := by
    dsimp [H]
    have hh : 0 ≤ 4 / ErrorRectangles.lowerConstant c := by positivity
    linarith
  have hH2 : 2 ≤ H := by
    dsimp [H]
    have hh : 0 ≤ 4 / ErrorRectangles.lowerConstant c := by positivity
    linarith
  have hH0 : 0 ≤ H := by linarith
  have hA0 : 0 ≤ A0 := le_trans (by linarith : 0 ≤ Ap) (le_max_left _ _)
  let T := A0*H*2^(ζ/2)
  refine ⟨(A1+A2+A3+A4+A5)*T, by dsimp [T]; positivity, ?_⟩
  intro M N K hM hN hK hKM d hd0 hd hdc hn hnN g lam B unit hB hBK huB
  let C : Context Q := {
    D := D, core := core, hF := hF,
    M := M, N := N, K := K, δ := δ, W := W, hW := hW,
    d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
  let X := M*N
  let n := norm d
  let S := M+N+Real.sqrt M*B^(α-1/2)
  let E := Sieve.energy F c N lam
  have hx : 1 ≤ X := by dsimp [X]; nlinarith
  have hx0 : 0 < X := by linarith
  have hn' : 1 ≤ n := hn
  have hnX : n ≤ 2*X := by dsimp [X,n]; change (Ideal.absNorm d : ℝ) ≤ _; nlinarith
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hEn : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hBM : B ≤ M := hBK.trans hKM
  have hub : ∀ Z, 0 < Z → ErrorRectangles.U Q B Z ≤
      A0*(B*max 1 Z)^(ζ/4)*(max 1 Z+B^α) := by
    intro Z hZ
    calc _ ≤ Ap*(B*max 1 Z)^(ζ/4)*
          min (B+(max 1 Z)^α) (max 1 Z+B^α) := hp B Z hB hZ
         _ ≤ _ := by gcongr; exact le_max_left _ _; exact min_le_right _ _
  obtain ⟨eb1, eb2, eb4, eb5⟩ := LocalExponentHelpers.envelope_bounds C B α (ζ/4)
    A0 H hM hN hn hnN hB hBM hδ hα hη.le hA0 hH hHu hH2 hub
  change ‖E1 C B unit‖+‖E2 C B unit‖+‖E3 C B unit‖+
    ‖E4 C B unit‖+‖E5 C B unit‖ ≤ _
  have comb := LocalExponentHelpers.combine_bound X n ζ δ
  have hC0 : 0 ≤ C0 := le_trans hC3 (le_max_left _ _)
  have zC : 0 ≤ C0 := hC0
  have b1 : ‖E1 C B unit‖ ≤ A1*T*n*X^(8*ζ+(C0+2)*δ)*S*E := by
    simp only [T, ← mul_assoc]
    apply comb 0 C0 A1 A0 H S E _ hx hn' hnX hζ hδ zC hC0
      hA1.le hA0 hH0 hS hEn
    have hh := he1 C rfl rfl rfl B unit huB hM hN hB hBK hKM hn hnN
    calc _ ≤ A1*(X*n)^(ζ/4)* (Real.sqrt (M/B)*ErrorRectangles.dualEnvelope C B)*E := by
           simpa only [Real.rpow_eq_pow,C,X,n,E,mul_assoc] using hh
         _ ≤ _ := by simpa only [zero_mul,Real.rpow_eq_pow,Real.rpow_zero,mul_one,C,X,n,S,E] using
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eb1
             (show 0 ≤ A1*(X*n)^(ζ/4) by positivity)) hEn
  have b2 : ‖E2 C B unit‖ ≤ A2*T*n*X^(8*ζ+(C0+2)*δ)*S*E := by
    simp only [T, ← mul_assoc]
    apply comb 0 C0 A2 A0 H S E _ hx hn' hnX hζ hδ zC hC0
      hA2.le hA0 hH0 hS hEn
    have hh := he2 C rfl rfl rfl B unit huB hM hN hB hBK hKM hn hnN
    calc _ ≤ A2*(X*n)^(ζ/4)* (C.estimatePrefactor*ErrorRectangles.originEnvelope C B)*E := by
           simpa only [Real.rpow_eq_pow,C,X,n,E,mul_assoc] using hh
         _ ≤ _ := by simpa only [zero_mul,Real.rpow_eq_pow,Real.rpow_zero,mul_one,C,X,n,S,E] using
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eb2
             (show 0 ≤ A2*(X*n)^(ζ/4) by positivity)) hEn
  have b4 : ‖E4 C B unit‖ ≤ A4*T*n*X^(8*ζ+(C0+2)*δ)*S*E := by
    simp only [T, ← mul_assoc]
    apply comb 0 C0 A4 A0 H S E _ hx hn' hnX hζ hδ zC hC0
      hA4.le hA0 hH0 hS hEn
    have hh := he4 C rfl rfl rfl B unit huB hM hN hB hBK hKM hn hnN
    calc _ ≤ A4*(X*n)^(ζ/4)* (Real.sqrt (M/B)*ErrorRectangles.directEnvelope C B)*E := by
           simpa only [Real.rpow_eq_pow,C,X,n,E,mul_assoc] using hh
         _ ≤ _ := by simpa only [zero_mul,Real.rpow_eq_pow,Real.rpow_zero,mul_one,C,X,n,S,E] using
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eb4
             (show 0 ≤ A4*(X*n)^(ζ/4) by positivity)) hEn
  have b5 : ‖E5 C B unit‖ ≤ A5*T*n*X^(8*ζ+(C0+2)*δ)*S*E := by
    simp only [T, ← mul_assoc]
    apply comb C5 C0 A5 A0 H S E _ hx hn' hnX hζ hδ (le_max_right _ _) hC0
      hA5.le hA0 hH0 hS hEn
    have hh := he5 δ hδ C rfl rfl rfl B unit huB hM hN hB hBK hKM hn hnN
    calc _ ≤ A5*(X*n)^(ζ/4)*X^(C5*δ)*
          (Real.sqrt (M/B)*ErrorRectangles.middleEnvelope C B)*E := by
           simpa only [Real.rpow_eq_pow,C,X,n,E,mul_assoc] using hh
         _ ≤ _ := by simpa only [C,X,n,S,E] using
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eb5
             (show 0 ≤ A5*(X*n)^(ζ/4)*X^(C5*δ) by positivity)) hEn
  have b3 : ‖E3 C B unit‖ ≤ A3*T*n*X^(8*ζ+(C0+2)*δ)*S*E := by
    simp only [T, ← mul_assoc]
    apply comb C3 C0 A3 A0 H S E _ hx hn' hnX hζ hδ (le_max_left _ _) hC0
      hA3.le hA0 hH0 hS hEn
    have hUs : ∀ Z, 0 < Z → MiddleFinite.U Q B Z ≤
        As*(B*max 1 Z)^(ζ/4)*(max 1 Z+B^α) := by
      intro Z hZ
      apply le_trans (hs B Z hB hZ)
      apply mul_le_mul_of_nonneg_left (min_le_right _ _)
      exact mul_nonneg (le_trans zero_le_one hAs)
        (Real.rpow_nonneg (mul_nonneg (by linarith)
          (le_trans zero_le_one (le_max_left _ _))) _)
    have hr := LocalExponentHelpers.middle_R_bound As (ζ/4) α B M N n
      (X^δ) Cq (by linarith) hη.le hB hBM hN hn'
      (Real.one_le_rpow hx hδ.le) hCq
      (fun Z _ => Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩) hUs
    have hr' : (n*M/N)*MiddleFinite.R Q B M N n (X^δ) Cq ≤
        A0*(2*X)^(ζ/4)*H*n*X^δ*S := by
      calc _ ≤ (2*As*2^(ζ/4)*Cq)*X^(ζ/4)*n*X^δ*
          (M+Real.sqrt M*B^(α-1/2)) := hr
           _ = As*(2*X)^(ζ/4)*(2*Cq)*n*X^δ*
             (M+Real.sqrt M*B^(α-1/2)) := by
               rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le]; ring
           _ ≤ _ := by
             have hsS : M+Real.sqrt M*B^(α-1/2) ≤ S := by dsimp [S]; linarith
             gcongr
             · exact le_max_right _ _
    let lam' := (LocalExponentHelpers.shellRestriction C).lam
    have hh := (he3 M N K δ hM hN hδ hK hKM d hd0 hd hdc hn hnN g lam'
      (LocalExponentHelpers.shellRestriction_support C) B unit hB hBK huB).1
    have hEeq := LocalExponentHelpers.shellRestriction_E3 C B unit
    have heeq := LocalExponentHelpers.shellRestriction_energy C
    have hh' : ‖E3 C B unit‖ ≤ A3*(X*n)^(ζ/4)*X^(C3*δ)*
        ((n*M/N)*MiddleFinite.R Q B M N n (X^δ) Cq)*E := by
      rw [← hEeq]
      change ‖E3 (LocalExponentHelpers.shellRestriction C) B unit‖ ≤
        A3*(X*n)^(ζ/4)*X^(C3*δ)*
        ((n*M/N)*MiddleFinite.R Q B M N n (X^δ) Cq)*Sieve.energy F c N C.lam
      rw [← heeq]
      simpa only [Real.rpow_eq_pow,C,X,n,E,lam',LocalExponentHelpers.shellRestriction,mul_assoc] using hh
    exact le_trans hh' (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr' (by positivity)) hEn)
  have hh := add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5
  convert hh using 1 <;> dsimp [T,X,n,S,E,norm] <;> ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Errors.DyadicSummation
section






noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

theorem error_dyadic_internal_exponents
    (ε C0 : ℝ) (hε : 0 < ε) (hC0 : 0 ≤ C0) :
    0 < ε / 64 ∧ 0 < ε / (8 * (C0 + 2)) ∧
      8 * (ε / 64) + (C0 + 2) * (ε / (8 * (C0 + 2))) + ε / 4 ≤ ε := by
  have hpos : 0 < C0 + 2 := by linarith
  have hne : C0 + 2 ≠ 0 := ne_of_gt hpos
  constructor
  · positivity
  constructor
  · positivity
  · have heq : (C0 + 2) * (ε / (8 * (C0 + 2))) = ε / 8 := by
      field_simp
    rw [heq]
    linarith

theorem error_dyadic_sum_of_card_bound
    (α ε A C0 : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hε : 0 < ε) (hA : 0 ≤ A) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M N K n E : ℝ), 1 ≤ M → 1 ≤ N → 1 ≤ K → 1 ≤ n →
      K ≤ M → n ≤ 2 * N → 0 ≤ E →
      ∀ {ι : Type*} (J : Finset ι) (B e : ι → ℝ),
      J.card ≤ Vendor.dyadicLength K + 2 →
      (∀ j ∈ J, 1 ≤ B j ∧ B j ≤ K) →
      (∀ j ∈ J, 0 ≤ e j) →
      (∀ j ∈ J, e j ≤
        A * n * Real.rpow (M * N)
          (8 * (ε / 64) + (C0 + 2) * (ε / (8 * (C0 + 2)))) *
          (M + N + Real.sqrt M * Real.rpow (B j) (α - 1 / 2)) * E) →
      ∑ j ∈ J, e j ≤
        C * n ^ (4 : ℕ) * Real.rpow (M * N) ε *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2)) * E := by
  let η := ε / 4
  let q := 8 * (ε / 64) + (C0 + 2) * (ε / (8 * (C0 + 2)))
  let L := 3 + 1 / (η * Real.log 2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hL : 0 ≤ L := by
    have := Vendor.dyadicLength_small_power_constant_pos hη
    dsimp [L]
    linarith
  refine ⟨L * A, mul_nonneg hL hA, ?_⟩
  intro M N K n E hM hN hK hn hKM hnN hE ι J B e hcard hB he heBound
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hMN : 1 ≤ M * N := by nlinarith
  have hRq : 0 ≤ Real.rpow (M * N) q := Real.rpow_nonneg (by positivity) _
  have hRη : 0 ≤ Real.rpow (M * N) η := Real.rpow_nonneg (by positivity) _
  have hRε : 0 ≤ Real.rpow (M * N) ε := Real.rpow_nonneg (by positivity) _
  have hKMN : K ≤ M * N := hKM.trans (le_mul_of_one_le_right hM0 hN)
  have hp : 0 ≤ α - 1 / 2 := by linarith [hα.1]
  have hcount : (J.card : ℝ) ≤ L * Real.rpow (M * N) η := by
    have hc : (J.card : ℝ) ≤ (Vendor.dyadicLength K : ℝ) + 2 := by
      exact_mod_cast hcard
    have hl := Vendor.dyadicLength_small_power hη hK
    have hkpow : 1 ≤ Real.rpow K η := Real.one_le_rpow hK hη.le
    have hkp : Real.rpow K η ≤ Real.rpow (M * N) η :=
      Real.rpow_le_rpow hK0 hKMN hη.le
    have hfirst : (J.card : ℝ) ≤ L * Real.rpow K η := by
      dsimp [L]
      push_cast at hl
      change (Vendor.dyadicLength K : ℝ) + 1 ≤
        (2 + 1 / (η * Real.log 2)) * Real.rpow K η at hl
      rw [Real.rpow_eq_pow] at hkpow hl
      nlinarith
    exact hfirst.trans (mul_le_mul_of_nonneg_left hkp hL)
  let S := M + N + Real.sqrt M * Real.rpow K (α - 1 / 2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hU : 0 ≤ A * n * Real.rpow (M * N) q * S * E := by positivity
  have hsum : (∑ j ∈ J, e j) ≤ (J.card : ℝ) *
      (A * n * Real.rpow (M * N) q * S * E) := by
    calc
      (∑ j ∈ J, e j) ≤ ∑ j ∈ J, (A * n * Real.rpow (M * N) q * S * E) := by
        apply Finset.sum_le_sum
        intro j hj
        apply (heBound j hj).trans
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [S]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith [(hB j hj).1]) (hB j hj).2 hp)
          (Real.sqrt_nonneg M)) _
      _ = _ := by simp
  have hnp : n ≤ n ^ (4 : ℕ) := by
    calc
      n = n ^ (1 : ℕ) := by simp
      _ ≤ n ^ (4 : ℕ) := pow_le_pow_right₀ hn (by norm_num)
  have hexp : q + η ≤ ε := (error_dyadic_internal_exponents ε C0 hε hC0).2.2
  have hpow : Real.rpow (M * N) q * Real.rpow (M * N) η ≤ Real.rpow (M * N) ε := by
    change (M * N) ^ q * (M * N) ^ η ≤ (M * N) ^ ε
    rw [← Real.rpow_add (by positivity : 0 < M * N)]
    exact Real.rpow_le_rpow_of_exponent_le hMN hexp
  calc
    (∑ j ∈ J, e j) ≤ (L * Real.rpow (M * N) η) *
        (A * n * Real.rpow (M * N) q * S * E) :=
      hsum.trans (mul_le_mul_of_nonneg_right hcount hU)
    _ = (L * A) * n * (Real.rpow (M * N) q * Real.rpow (M * N) η) * S * E := by ring
    _ ≤ (L * A) * n ^ (4 : ℕ) * Real.rpow (M * N) ε * S * E := by
      apply mul_le_mul_of_nonneg_right _ hE
      apply mul_le_mul_of_nonneg_right _ hS
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnp (mul_nonneg hL hA))
        hpow (by positivity) (by positivity)

theorem bilinear_error_dyadic_sum
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c)
    (hF : NumberField.IsTotallyComplex F)
    (W : ℝ → ℝ) (hW : Sieve.SieveWeight W) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ (α : ℝ), α ∈ Set.Icc (1 : ℝ) 2 →
      Sieve.HasSieveExponent F c Q α →
      ∀ (ε : ℝ), 0 < ε →
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ (M N K : ℝ), 1 ≤ M → 1 ≤ N → 1 ≤ K → K ≤ M →
        ∀ (d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥) (hd : Squarefree d)
          (hdc : d ⊔ c = ⊤),
        1 ≤ (Ideal.absNorm d : ℝ) → (Ideal.absNorm d : ℝ) ≤ 2 * N →
        ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
        let C : Context Q := {
          D := D, core := core, hF := hF,
          M := M, N := N, K := K, δ := ε / (8 * (C0 + 2)), W := W, hW := hW,
          d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
        (‖E1 C 1 true‖ + ‖E2 C 1 true‖ + ‖E3 C 1 true‖ +
            ‖E4 C 1 true‖ + ‖E5 C 1 true‖) +
          (∑ B ∈ dyadicScales C,
            (‖E1 C B‖ + ‖E2 C B‖ + ‖E3 C B‖ + ‖E4 C B‖ + ‖E5 C B‖)) ≤
          A * (Ideal.absNorm d : ℝ) ^ (4 : ℕ) * Real.rpow (M * N) ε *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2)) *
            Sieve.energy F c N lam := by
  obtain ⟨C0, hC0, hlocal⟩ :=
    bilinear_error_local_exponent_bound F c Q D core hF W hW
  refine ⟨C0, hC0, ?_⟩
  intro α hα hSieve ε hε
  obtain ⟨hζ, hδ, _⟩ := error_dyadic_internal_exponents ε C0 hε hC0
  obtain ⟨A, hA, hblocks⟩ := hlocal α hα hSieve (ε / 64)
    (ε / (8 * (C0 + 2))) hζ hδ
  obtain ⟨Csum, hCsum, hsum⟩ := error_dyadic_sum_of_card_bound α ε A C0 hα hε hA hC0
  refine ⟨Csum, hCsum, ?_⟩
  intro M N K hM hN hK hKM d hd0 hd hdc hn hnN g lam
  let ctx : Context Q := {
    D := D, core := core, hF := hF,
    M := M, N := N, K := K, δ := ε / (8 * (C0 + 2)), W := W, hW := hW,
    d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
  let mass : ℝ → Bool → ℝ := fun B unit =>
    ‖E1 ctx B unit‖ + ‖E2 ctx B unit‖ + ‖E3 ctx B unit‖ +
      ‖E4 ctx B unit‖ + ‖E5 ctx B unit‖
  let J : Finset (Option ℝ) := insert none ((dyadicScales ctx).image some)
  let B : Option ℝ → ℝ := fun j => j.elim 1 id
  let e : Option ℝ → ℝ := fun j => j.elim (mass 1 true) (fun b => mass b false)
  have hcard : J.card ≤ Vendor.dyadicLength K + 2 := by
    dsimp [J]
    calc
      (insert none ((dyadicScales ctx).image some)).card ≤
          ((dyadicScales ctx).image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ (dyadicScales ctx).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ Vendor.dyadicLength K + 2 := by
        have hc : (dyadicScales ctx).card ≤ Vendor.dyadicLength K := by
          unfold dyadicScales
          exact (Finset.card_image_le).trans (by simp [ctx])
        omega
  have hscale : ∀ b ∈ dyadicScales ctx, 1 ≤ b ∧ b ≤ K := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hjK : j < Vendor.dyadicLength K := by simpa [ctx] using hj
    exact ⟨one_le_pow₀ (by norm_num), (Vendor.pow_lt_of_lt_dyadicLength hK hjK).le⟩
  have hB : ∀ j ∈ J, 1 ≤ B j ∧ B j ≤ K := by
    intro j hj
    cases j with
    | none => exact ⟨le_rfl, hK⟩
    | some b => exact hscale b (by simpa [J] using hj)
  have he : ∀ j ∈ J, 0 ≤ e j := by
    intro j hj
    cases j <;> dsimp [e, mass] <;> positivity
  have hbound : ∀ j ∈ J, e j ≤
      A * (Ideal.absNorm d : ℝ) * Real.rpow (M * N)
        (8 * (ε / 64) + (C0 + 2) * (ε / (8 * (C0 + 2)))) *
        (M + N + Real.sqrt M * Real.rpow (B j) (α - 1 / 2)) *
        Sieve.energy F c N lam := by
    intro j hj
    cases j with
    | none =>
      exact hblocks M N K hM hN hK hKM d hd0 hd hdc hn hnN g lam 1 true
        le_rfl hK (fun _ => rfl)
    | some b =>
      obtain ⟨hb1, hbK⟩ := hB (some b) hj
      exact hblocks M N K hM hN hK hKM d hd0 hd hdc hn hnN g lam b false
        hb1 hbK (by simp)
  have hE : 0 ≤ Sieve.energy F c N lam := by unfold Sieve.energy; positivity
  have hs := hsum M N K (Ideal.absNorm d : ℝ) (Sieve.energy F c N lam)
    hM hN hK hn hKM hnN hE J B e hcard hB he hbound
  have heq : (∑ j ∈ J, e j) = mass 1 true + ∑ b ∈ dyadicScales ctx, mass b false := by
    dsimp [J]
    rw [Finset.sum_insert (by simp), Finset.sum_image]
    · rfl
    · intro a ha b hb hab
      exact Option.some.inj hab
  rw [heq] at hs
  exact hs

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.BilinearErrorOptimization
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical BigOperators

open DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

theorem bilinear_error_optimization
    {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) {c : Ideal (𝓞 F)}
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : AllIndexNormalizedFamilyData Q) (hcore : D.bad = c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ ε : ℝ, 0 < ε → ∃ δ A : ℝ,
      0 < δ ∧ δ < ε / (8 * (α + 1)) ∧ 0 ≤ A ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N →
        max 1 (N ^ 2 / M * Real.rpow (M * N) ε) ≤ K →
        K ≤ M * Real.rpow (M * N) (-ε) →
      ∀ (d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥) (hd : Squarefree d)
        (hdc : d ⊔ c = ⊤), (Ideal.absNorm d : ℝ) ≤ 2 * N →
      ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
      let ctx : Context Q :=
        { D := D, core := hcore, hF := hF,
          M := M, N := N, K := K, δ := δ, W := W, hW := hW,
          d := d, hd0 := hd0, hd := hd, hdc := hdc, g := g, lam := lam }
      let errorMass : ℝ → Bool → ℝ := fun B unit =>
        ‖E1 ctx B unit‖ + ‖E2 ctx B unit‖ + ‖E3 ctx B unit‖ +
          ‖E4 ctx B unit‖ + ‖E5 ctx B unit‖
      errorMass 1 true + (∑ B ∈ dyadicScales ctx, errorMass B false) ≤
        A * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N) * energy F c N lam := by
  obtain ⟨C0, hC0, hsum⟩ :=
    bilinear_error_dyadic_sum F c Q D hcore hF W hW
  intro ε hε
  let ε' := ε / (α + 2)
  have hα2 : 0 < α + 2 := by linarith
  have hε' : 0 < ε' := div_pos hε hα2
  have hε'le : ε' ≤ ε := by
    dsimp [ε']
    exact (div_le_self hε.le (by linarith))
  obtain ⟨A, hA, hbound⟩ := hsum α ⟨hα₁, hα₂⟩ hExponent ε' hε'
  refine ⟨ε' / (8 * (C0 + 2)), A, by positivity, ?_, hA, ?_⟩
  · have hden : 8 * (α + 1) < (α + 2) * (8 * (C0 + 2)) := by
      nlinarith
    dsimp [ε']
    rw [div_div]
    exact div_lt_div_of_pos_left hε (by positivity) hden
  · intro M N K hM hN hKlow hKhigh d hd0 hd hdc hnN g lam
    have hM0 : 0 ≤ M := by linarith
    have hMN : 1 ≤ M * N := by nlinarith
    have hK : 1 ≤ K := (le_max_left _ _).trans hKlow
    have hK0 : 0 ≤ K := by linarith
    have hN0 : 0 ≤ N := by linarith
    have hpow : Real.rpow (M * N) (-ε) ≤ 1 := by
      simpa using (Real.rpow_le_rpow_of_exponent_le hMN (show -ε ≤ 0 by linarith))
    have hKM : K ≤ M := hKhigh.trans (by nlinarith)
    have hn : 1 ≤ (Ideal.absNorm d : ℝ) := by
      have hn' : 1 ≤ Ideal.absNorm d := Nat.one_le_iff_ne_zero.mpr
        (fun hz => hd0 (Ideal.absNorm_eq_zero_iff.mp hz))
      exact_mod_cast hn'
    have hs := hbound M N K hM hN hK hKM d hd0 hd hdc hn hnN g lam
    have hpow' : Real.rpow (M * N) ε' ≤ Real.rpow (M * N) ε :=
      Real.rpow_le_rpow_of_exponent_le hMN hε'le
    have hE : 0 ≤ energy F c N lam := by unfold energy; positivity
    have hRp : 0 ≤ Real.rpow K (α - 1 / 2) := Real.rpow_nonneg hK0 _
    have hRε : 0 ≤ Real.rpow (M * N) ε := Real.rpow_nonneg (by nlinarith) _
    have hbase : 0 ≤ M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) := by
      positivity
    have hextra : 0 ≤ Real.sqrt (M / K) * N := by positivity
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left hpow' (by positivity))
        (le_add_of_nonneg_right hextra) hbase (by positivity)) hE)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.ReducedExteriorFractionSeparation
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain

namespace ProbeSeparation

variable (F : Type) [Field F] [NumberField F]

abbrev Integers (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  (S : Set (HeightOneSpectrum (𝓞 F))).integer F

def productNorm (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : ℝ :=
  (∏ v : NumberField.InfinitePlace F, v x ^ v.mult) *
    ∏ v ∈ S, NumberField.FinitePlace.mk v x

structure Presentation (S : Finset (HeightOneSpectrum (𝓞 F))) where
  generator : (I : Ideal (Integers F S)) → I ≠ ⊥ → Integers F S
  generator_nonzero : ∀ I hI, generator I hI ≠ 0
  generator_span : ∀ I hI, Ideal.span {generator I hI} = I
  lift : (I : Ideal (Integers F S)) → ((Integers F S) ⧸ I)ˣ → Integers F S
  lift_spec : ∀ I d, Ideal.Quotient.mk I (lift I d) = (d : (Integers F S) ⧸ I)

abbrev ReducedPair (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  (I : {I : Ideal (Integers F S) // I ≠ ⊥}) × ((Integers F S) ⧸ I.val)ˣ

def value {S : Finset (HeightOneSpectrum (𝓞 F))}
    (p : Presentation F S) (α : ReducedPair F S) : F :=
  (p.lift α.1.val α.2 : F) / (p.generator α.1.val α.1.property : F)

def fractionClass {S : Finset (HeightOneSpectrum (𝓞 F))}
    (p : Presentation F S) (α : ReducedPair F S) : F ⧸ (Integers F S).toSubring.toAddSubgroup :=
  QuotientAddGroup.mk' (Integers F S).toSubring.toAddSubgroup (value F p α)

def denominatorNorm {S : Finset (HeightOneSpectrum (𝓞 F))}
    (α : ReducedPair F S) : ℝ :=
  Nat.card ((Integers F S) ⧸ α.1.val)

end ProbeSeparation

open ProbeSeparation in
private theorem probeDenominatorLe (F : Type) [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (p : Presentation F S)
    (a b : ReducedPair F S) (r : Integers F S)
    (h : value F p a + (r : F) = value F p b) : b.1.val ≤ a.1.val := by
  let s := p.generator a.1.val a.1.property
  let t := p.generator b.1.val b.1.property
  let d := p.lift a.1.val a.2
  let e := p.lift b.1.val b.2
  have hs : (s : F) ≠ 0 := by exact_mod_cast p.generator_nonzero a.1.val a.1.property
  have ht : (t : F) ≠ 0 := by exact_mod_cast p.generator_nonzero b.1.val b.1.property
  change (d : F) / (s : F) + (r : F) = (e : F) / (t : F) at h
  have hc : d * t + r * s * t = e * s := by
    apply Subtype.val_injective
    change (d : F) * (t : F) + (r : F) * (s : F) * (t : F) = (e : F) * (s : F)
    field_simp at h
    linear_combination h
  have hqs : Ideal.Quotient.mk a.1.val s = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← p.generator_span a.1.val a.1.property]
    exact Ideal.subset_span (Set.mem_singleton s)
  have hqt : Ideal.Quotient.mk a.1.val t = 0 := by
    have hcq := congrArg (Ideal.Quotient.mk a.1.val) hc
    simp only [RingHom.map_add, RingHom.map_mul, hqs, mul_zero, zero_mul, add_zero, p.lift_spec] at hcq
    rw [show Ideal.Quotient.mk a.1.val d = (a.2 : (Integers F S) ⧸ a.1.val) from
      p.lift_spec _ _] at hcq
    have hcancel := congrArg (fun x => (↑a.2⁻¹ : (Integers F S) ⧸ a.1.val) * x) hcq
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hcancel
  rw [← p.generator_span b.1.val b.1.property]
  exact Ideal.span_le.mpr (by simpa using Ideal.Quotient.eq_zero_iff_mem.mp hqt)

open ProbeSeparation in

theorem probe_reduced_fraction_injective (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (p : ProbeSeparation.Presentation F S) :
    Function.Injective (ProbeSeparation.fractionClass F p) := by
  letI := Classical.decEq F
  intro a b hab
  obtain ⟨r, hr, h⟩ := (QuotientAddGroup.mk'_eq_mk' _).mp hab
  let r' : Integers F S := ⟨r, hr⟩
  have h' : value F p a + (r' : F) = value F p b := h
  have hI : a.1 = b.1 := by
    apply Subtype.ext
    apply le_antisymm
    · apply probeDenominatorLe F p b a (-r')
      change value F p b + -(r' : F) = value F p a
      linear_combination -h'
    · exact probeDenominatorLe F p a b r' h'
  cases a with
  | mk I d =>
    cases b with
    | mk J e =>
      dsimp only at hI
      subst J
      congr 1
      apply Units.ext
      rw [← p.lift_spec, ← p.lift_spec]
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      have hmem : p.lift I.val d - p.lift I.val e ∈
          Ideal.span {p.generator I.val I.property} := by
        rw [Ideal.mem_span_singleton]
        refine ⟨-r', ?_⟩
        apply Subtype.val_injective
        change (p.lift I.val d : F) - (p.lift I.val e : F) =
          (p.generator I.val I.property : F) * -(r' : F)
        change (p.lift I.val d : F) / (p.generator I.val I.property : F) + (r' : F) =
          (p.lift I.val e : F) / (p.generator I.val I.property : F) at h'
        have hs : (p.generator I.val I.property : F) ≠ 0 := by
          exact_mod_cast p.generator_nonzero I.val I.property
        field_simp at h'
        linear_combination h'
      exact SetLike.le_def.mp (le_of_eq (p.generator_span I.val I.property)) hmem

theorem probe_sinteger_product_norm_lower_bound (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : ProbeSeparation.Integers F S) (hr : r ≠ 0) :
    1 ≤ ProbeSeparation.productNorm F S (r : F) := by
  classical
  have hrF : (r : F) ≠ 0 := by exact_mod_cast hr
  let f : NumberField.FinitePlace F → ℝ :=
    fun w => if w.maximalIdeal ∈ S then w (r : F) else 1
  have hf : Function.HasFiniteMulSupport f := by
    apply (S.finite_toSet.preimage
      NumberField.FinitePlace.maximalIdeal_injective.injOn).subset
    intro w hw
    simp only [Function.mem_mulSupport, f] at hw
    by_contra h
    exact hw (if_neg h)
  have hle : (∏ᶠ w : NumberField.FinitePlace F, w (r : F)) ≤ ∏ᶠ w, f w := by
    apply finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport hrF)
      (fun w => apply_nonneg w _) hf
    intro w
    dsimp [f]
    split_ifs with hw
    · exact le_rfl
    · rw [← NumberField.FinitePlace.mk_maximalIdeal w,
        NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding']
      change ((WithZeroMulInt.toNNReal _ _) : ℝ) ≤ 1
      norm_cast
      apply (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).2
      exact Set.integer_valuation_le_one _ F r hw
  have heq : (∏ᶠ w, f w) = ∏ v ∈ S, NumberField.FinitePlace.mk v (r : F) := by
    rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm]
    simp only [f, NumberField.FinitePlace.equivHeightOneSpectrum,
      Equiv.coe_fn_symm_mk, NumberField.FinitePlace.maximalIdeal_mk]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · exact Finset.prod_congr rfl fun v hv => if_pos hv
    · intro v hv
      simp only [Function.mem_mulSupport] at hv
      by_contra h
      exact hv (if_neg h)
  rw [heq] at hle
  have hnonneg : 0 ≤ ∏ w : NumberField.InfinitePlace F, w (r : F) ^ w.mult := by
    positivity
  rw [← NumberField.prod_abs_eq_one hrF]
  exact mul_le_mul_of_nonneg_left hle hnonneg

open ProbeSeparation in
private theorem probeProductNormMul (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (x y : F) :
    productNorm F S (x*y) = productNorm F S x * productNorm F S y := by
  simp only [productNorm, map_mul, mul_pow, Finset.prod_mul_distrib]
  ring

open ProbeSeparation in

theorem probe_reduced_fraction_separation (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (p : ProbeSeparation.Presentation F S)
    (V : ℝ) (hV : 1 ≤ V) (P : Finset (ProbeSeparation.ReducedPair F S))
    (hP : ∀ α ∈ P, ProbeSeparation.denominatorNorm F α ≤ V)
    (α β : ProbeSeparation.ReducedPair F S) (hα : α ∈ P) (hβ : β ∈ P)
    (hne : α ≠ β) (r : ProbeSeparation.Integers F S) :
    V ^ (-2 : ℝ) ≤ ProbeSeparation.productNorm F S
      (ProbeSeparation.value F p α - ProbeSeparation.value F p β + (r : F)) := by
  let s := p.generator α.1.val α.1.property
  let t := p.generator β.1.val β.1.property
  let x := value F p α - value F p β + (r : F)
  let n : Integers F S :=
    p.lift α.1.val α.2 * t - p.lift β.1.val β.2 * s + r * s * t
  have hs : s ≠ 0 := p.generator_nonzero _ _
  have ht : t ≠ 0 := p.generator_nonzero _ _
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs
  have htF : (t : F) ≠ 0 := by exact_mod_cast ht
  have hx : x ≠ 0 := by
    intro hx
    apply hne
    apply probe_reduced_fraction_injective F S p
    apply (QuotientAddGroup.mk'_eq_mk' _).mpr
    refine ⟨r, r.property, ?_⟩
    dsimp [x] at hx
    linear_combination hx
  have hnx : (n : F) = x * (s : F) * (t : F) := by
    change (p.lift α.1.val α.2 : F) * (t : F) -
      (p.lift β.1.val β.2 : F) * (s : F) + (r : F) * (s : F) * (t : F) =
      ((p.lift α.1.val α.2 : F) / (s : F) -
        (p.lift β.1.val β.2 : F) / (t : F) + (r : F)) * (s : F) * (t : F)
    field_simp [hsF, htF]
    <;> ring
  have hn : n ≠ 0 := by
    intro hn
    have hnF : (n : F) = 0 := by exact_mod_cast hn
    rw [hnx] at hnF
    exact mul_ne_zero (mul_ne_zero hx hsF) htF hnF
  have hnlow := probe_sinteger_product_norm_lower_bound F S n hn
  have hsNorm : productNorm F S (s : F) = denominatorNorm F α := by
    have h := (sProductModulus_eq_principalIdeal_index F S s hs).2
    change productNorm F S (s : F) = _ at h
    simpa only [s, p.generator_span, denominatorNorm] using h
  have htNorm : productNorm F S (t : F) = denominatorNorm F β := by
    have h := (sProductModulus_eq_principalIdeal_index F S t ht).2
    change productNorm F S (t : F) = _ at h
    simpa only [t, p.generator_span, denominatorNorm] using h
  rw [hnx, probeProductNormMul, probeProductNormMul, hsNorm, htNorm] at hnlow
  have hapos : 0 ≤ denominatorNorm F α := Nat.cast_nonneg _
  have hbpos : 0 ≤ denominatorNorm F β := Nat.cast_nonneg _
  have hxpos : 0 ≤ productNorm F S x := by dsimp [productNorm]; positivity
  have hprod : denominatorNorm F α * denominatorNorm F β ≤ V * V :=
    mul_le_mul (hP α hα) (hP β hβ) hbpos (by linarith)
  have hl : 1 ≤ productNorm F S x * (V*V) := by
    calc
      1 ≤ productNorm F S x * (denominatorNorm F α * denominatorNorm F β) := by
        nlinarith [hnlow]
      _ ≤ productNorm F S x * (V*V) := mul_le_mul_of_nonneg_left hprod hxpos
  have hVpos : 0 < V := by linarith
  rw [Real.rpow_neg (by linarith : 0 ≤ V), Real.rpow_two]
  apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < V^2)).mpr
  nlinarith [hl]

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.FiniteWindowLatticeNormalization
section










namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps
noncomputable section
open NumberField IsDedekindDomain Topology
open scoped Classical FourierTransform nonZeroDivisors

 theorem arch_pairing_complex (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] (x y : InfiniteAdeleRing F) :
    PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F x)
      (PoissonArch.infiniteAdeleToSpace F y) =
    ∑ v : InfinitePlace F, 2 *
      (InfinitePlace.Completion.extensionEmbedding v (x v * y v)).re := by
  rw [PoissonArch.tracePairing,
    PoissonArch.infiniteAdeleToSpace_coordinates,
    PoissonArch.infiniteAdeleToSpace_coordinates,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  haveI : IsEmpty {v : InfinitePlace F // v.IsReal} :=
    ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr
      (IsTotallyComplex.isComplex v.val)) v.property⟩
  simp only [Finset.sum_empty, Finset.univ_eq_empty, zero_add]
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun v => IsTotallyComplex.isComplex v))
  intro v
  simp only [map_mul]
  rfl

 theorem trace_modulation_of_shifts (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (χ : SLocalProduct F S → ℂ)
    (hχ : ∀ x, χ x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((∑ v : InfinitePlace F, 2 *
        (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
      ∏ v : S, (e v (x.2 v) : ℂ))
    (htrace : ∀ m : sIntegerRing F S, χ (sIntegerDiagonal F S m) = 1)
    (k : (v : S) → ℤ) (r : F → ProbeSeparation.Integers F S)
    (hr : ∀ (a : F) (x : PoissonFinite.Space F S),
      x ∈ PoissonS.finiteBall F S k → ∀ v : S,
      e v (x v * algebraMap F (v.val.adicCompletion F) (a + (r a : F))) = 1)
    (a : F) (m : ProbeSeparation.Integers F S)
    (hm : (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k) :
    χ (sLocalDiagonal F S ((m : F) * a)) =
      (𝐞 (inner ℝ (PoissonArch.infiniteAdeleToSpace F
        (sLocalDiagonal F S (m : F)).1) (normalizedFrequency F S r a)) : ℂ) := by
  let T : F → ℝ := fun t => ∑ v : InfinitePlace F, 2 *
    (InfinitePlace.Completion.extensionEmbedding v
      (algebraMap F v.Completion t)).re
  let P : F → ℂ := fun t => ∏ v : S,
    (e v (algebraMap F (v.val.adicCompletion F) t) : ℂ)
  let A : F → ℂ := fun t => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T t : ℂ))
  have hc (t : F) : χ (sLocalDiagonal F S t) = A t * P t := by
    simpa only [A, T, P, sLocalDiagonal_infinite, sLocalDiagonal_finite,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      hχ (sLocalDiagonal F S t)
  have hT (x y : F) : T (x + y) = T x + T y := by
    simp [T, map_add, mul_add, Finset.sum_add_distrib]
  have hA (x y : F) : A (x + y) = A x * A y := by
    simp only [A, hT, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hP (x y : F) : P (x + y) = P x * P y := by
    simp only [P, map_add, AddChar.map_add_eq_mul, Circle.coe_mul,
      Finset.prod_mul_distrib]
  have hPr : P ((m : F) * (a + (r a : F))) = 1 := by
    dsimp [P]
    apply Finset.prod_eq_one
    intro v _
    rw [map_mul]
    simpa only [sLocalDiagonal_finite, Circle.coe_one] using congrArg
      (fun z : Circle => (z : ℂ)) (hr a _ hm v)
  have hmr : A ((m : F) * (r a : F)) * P ((m : F) * (r a : F)) = 1 := by
    exact (hc _).symm.trans (htrace (m * r a))
  have hAr : A ((m : F) * (a + (r a : F))) = A ((m : F) * a) * P ((m : F) * a) := by
    have h := hP ((m : F) * a) ((m : F) * (r a : F))
    rw [← mul_add, hPr] at h
    rw [mul_add, hA]
    have hAr' : A ((m : F) * (r a : F)) = P ((m : F) * a) := by
      calc
        A ((m : F) * (r a : F)) =
            A ((m : F) * (r a : F)) * (P ((m : F) * a) * P ((m : F) * (r a : F))) := by rw [← h, mul_one]
        _ = P ((m : F) * a) * (A ((m : F) * (r a : F)) * P ((m : F) * (r a : F))) := by ring
        _ = P ((m : F) * a) := by rw [hmr, mul_one]
    rw [hAr']
  rw [hc, ← hAr]
  rw [normalizedFrequency, ← PoissonArch.tracePairing_eq_inner, arch_pairing_complex]
  simp only [sLocalDiagonal_infinite, ← map_mul]
  rw [Real.fourierChar_apply]
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T _ : ℂ)) =
    Complex.exp (((2 * Real.pi * T _) : ℝ) * Complex.I)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

theorem finite_window_phase_representatives (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (k : S → ℤ) :
    ∃ r : F → ProbeSeparation.Integers F S,
      ∀ a x, x ∈ PoissonS.finiteBall F S k → ∀ v : S,
        e v (x v * algebraMap F (v.val.adicCompletion F) (a + (r a : F))) = 1 := by
  have hK : IsCompact (PoissonS.finiteBall F S k) := by
    have heq : PoissonS.finiteBall F S k =
        Set.pi Set.univ (fun v : S => (PoissonSLocalBalls.ball F v.val (k v) : Set _)) := by
      ext x
      simp [PoissonS.finiteBall, PoissonSLocalBalls.ball_eq_normBall]
    rw [heq]
    exact isCompact_univ_pi fun v => PoissonSLocalBalls.ball_isCompact F v.val (k v)
  obtain ⟨U, hU, hp⟩ := PoissonFinite.BallExpansion.exists_open_phase_annihilator F S e he _ hK
  have hr (a : F) : ∃ r : ProbeSeparation.Integers F S,
      (fun v : S => algebraMap F (v.val.adicCompletion F) (a + (r : F))) ∈ U := by
    let A : PoissonFinite.Space F S := fun v => algebraMap F (v.val.adicCompletion F) a
    obtain ⟨r, hr⟩ := (PoissonSFiniteDensity.diagonal_denseRange F S).exists_mem_open
      (hU.preimage (continuous_id.add continuous_const))
      (show Set.Nonempty ((fun x : PoissonFinite.Space F S => x + A) ⁻¹' (U : Set _)) from
        ⟨-A, by simp [U.zero_mem]⟩)
    refine ⟨r, ?_⟩
    have heq : (fun v : S => algebraMap F (v.val.adicCompletion F) (a + (r : F))) =
        PoissonSFiniteDensity.diagonal F S r + A := by
      funext v
      simp only [Pi.add_apply, PoissonSFiniteDensity.diagonal_apply, A, map_add, add_comm]
    rw [heq]
    exact hr
  choose r hr using hr
  refine ⟨r, ?_⟩
  intro a x hx v
  let y : PoissonFinite.Space F S := Pi.single v (-x v)
  have hy : y ∈ PoissonS.finiteBall F S k := by
    intro w
    by_cases hw : w = v
    · subst w
      simpa [y] using hx v
    · simp [y, Pi.single_eq_of_ne hw]
      positivity
  have h := hp _ (hr a) y hy
  have hh : (e v (x v * algebraMap F (v.val.adicCompletion F) (a + (r a : F))) : ℂ) = 1 := by
    rw [Finset.prod_eq_single v] at h
    · simpa only [y, Pi.single_eq_same, neg_neg] using h
    · intro w _ hw
      simp [y, Pi.single_eq_of_ne hw]
    · simp
  exact Circle.coe_injective (by simpa using hh)

theorem finite_window_lattice_equiv (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : S → ℤ) :
    ∃ E : {m : ProbeSeparation.Integers F S //
      (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k} ≃
      PoissonS.ballArchLattice F S k,
      ∀ m, (E m : PoissonArch.Space F) =
        PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (m.val : F)).1 := by
  have hcoord (a : F) :
      PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S a).1 =
      PoissonArch.minkowskiEmbedding F a := by
    apply (mixedEmbedding.euclidean.toMixed F).injective
    rw [PoissonArch.infiniteAdeleToSpace_coordinates]
    ext v <;> simp [PoissonArch.minkowskiEmbedding, sLocalDiagonal_infinite, mixedEmbedding,
      AbsoluteValue.Completion.algebraMap_def] <;> rfl
  have hmem (m : ProbeSeparation.Integers F S) :
      (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k ↔
        (m : F) ∈ PoissonS.ballFractionalIdeal F S k :=
    PoissonS.ScaleShift.finiteBall_diagonal_mem F S k m
  let I : PoissonArch.NonzeroFractionalIdeal F :=
    Units.mk0 (PoissonS.ballFractionalIdeal F S k) (PoissonS.ballFractionalIdeal_ne_zero F S k)
  have hlat : PoissonS.ballArchLattice F S k = PoissonArch.idealLattice F I :=
    PoissonS.ballArchLattice_eq F S k
  let f : {m : ProbeSeparation.Integers F S //
      (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k} →
      PoissonS.ballArchLattice F S k := fun m =>
    ⟨PoissonArch.minkowskiEmbedding F (m.val : F), by
      rw [hlat, PoissonArch.mem_idealLattice]
      exact ⟨m.val, (hmem m.val).mp m.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro m n h
      apply Subtype.ext
      apply Subtype.ext
      apply mixedEmbedding_injective F
      have h' := congrArg (fun y : PoissonS.ballArchLattice F S k =>
        mixedEmbedding.euclidean.toMixed F (y : PoissonArch.Space F)) h
      simpa [f, PoissonArch.minkowskiEmbedding] using h'
    · intro y
      have hy : (y : PoissonArch.Space F) ∈ PoissonArch.idealLattice F I := by
        rw [← hlat]
        exact y.property
      obtain ⟨a, ha, he⟩ := (PoissonArch.mem_idealLattice F I _).mp hy
      let m : ProbeSeparation.Integers F S :=
        ⟨a, PoissonS.ScaleShift.ballFractionalIdeal_le_sIntegers F S k ha⟩
      exact ⟨⟨m, (hmem m).mpr ha⟩, Subtype.ext he⟩
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  intro m
  exact (hcoord _).symm

theorem finite_window_lattice_normalization
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (χ : SLocalProduct F S → ℂ)
    (hχ : ∀ x, χ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
        ∏ v : S, (e v (x.2 v) : ℂ))
    (htrace : ∀ m : sIntegerRing F S, χ (sIntegerDiagonal F S m) = 1)
    (k : (v : S) → ℤ) (hk : ∀ v, k v ≤ 0) :
    ∃ hd : DiscreteTopology (PoissonS.ballArchLattice F S k),
    letI := hd;
    IsZLattice ℝ (PoissonS.ballArchLattice F S k) ∧
    ∃ r : F → ProbeSeparation.Integers F S,
      (∀ (a : F) (x : PoissonFinite.Space F S),
        x ∈ PoissonS.finiteBall F S k → ∀ v : S,
          e v (x v * algebraMap F (v.val.adicCompletion F) (a + (r a : F))) = 1) ∧
      (∀ (a : F) (m : ProbeSeparation.Integers F S),
        (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k →
        χ (sLocalDiagonal F S ((m : F) * a)) =
          (𝐞 (inner ℝ
            (PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (m : F)).1)
            (normalizedFrequency F S r a)) : ℂ)) ∧
      (∃ E : {m : ProbeSeparation.Integers F S //
          (sLocalDiagonal F S (m : F)).2 ∈ PoissonS.finiteBall F S k} ≃
          PoissonS.ballArchLattice F S k,
        ∀ m, (E m : PoissonArch.Space F) =
          PoissonArch.infiniteAdeleToSpace F
            (sLocalDiagonal F S (m.val : F)).1) := by
  letI : IsTotallyComplex F := primitive12_totallyComplex F ζ12 hζ12
  have hlat : ∃ hd : DiscreteTopology (PoissonS.ballArchLattice F S k),
      letI := hd; IsZLattice ℝ (PoissonS.ballArchLattice F S k) := by
    rw [PoissonS.ballArchLattice_eq]
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨hd, hL⟩ := hlat
  refine ⟨hd, ?_⟩
  letI := hd
  refine ⟨hL, ?_⟩
  obtain ⟨r, hr⟩ := finite_window_phase_representatives F S e he k
  refine ⟨r, hr, ?_, finite_window_lattice_equiv F S k⟩
  intro a m hm
  exact trace_modulation_of_shifts F S e χ hχ htrace k r hr a m hm

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.CodifferentDualAliasPacking
section







section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking
noncomputable section
open NumberField
open scoped Classical nonZeroDivisors

theorem codifferent_finite_colors (F : Type) [Field F] [NumberField F] :
    ∃ n : ℕ, 0 < n ∧ ∃ col : F → Fin n,
      ∀ u v : F, u ∈ (PoissonArch.codifferentIdeal F :
        FractionalIdeal (𝓞 F)⁰ F) →
        v ∈ (PoissonArch.codifferentIdeal F :
        FractionalIdeal (𝓞 F)⁰ F) →
        col u = col v → ∃ m : 𝓞 F, u - v = (m : F) := by
  let I : FractionalIdeal (𝓞 F)⁰ F := PoissonArch.codifferentIdeal F
  obtain ⟨d, hd, hden⟩ := I.isFractional
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hnum : ∀ u : F, u ∈ I → ∃ a : 𝓞 F, (a : F) = (d : F) * u := by
    intro u hu
    obtain ⟨a, ha⟩ := hden u hu
    exact ⟨a, ha⟩
  let num : F → 𝓞 F := fun u => if hu : u ∈ I then (hnum u hu).choose else 0
  have hnum_eq (u : F) (hu : u ∈ I) : (num u : F) = (d : F) * u := by
    dsimp [num]
    rw [dif_pos hu]
    exact (hnum u hu).choose_spec
  let J : Ideal (𝓞 F) := Ideal.span {d}
  have hJ : J ≠ ⊥ := fun h => hd0 (Ideal.span_singleton_eq_bot.mp h)
  letI : Finite ((𝓞 F) ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  letI : Fintype ((𝓞 F) ⧸ J) := Fintype.ofFinite _
  let e := Fintype.equivFin ((𝓞 F) ⧸ J)
  refine ⟨Fintype.card ((𝓞 F) ⧸ J), Fintype.card_pos,
    fun u => e (Ideal.Quotient.mk J (num u)), ?_⟩
  intro u v hu hv hcol
  have hq : Ideal.Quotient.mk J (num u) = Ideal.Quotient.mk J (num v) :=
    e.injective hcol
  have hsub : num u - num v ∈ J := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hq
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hsub
  refine ⟨m, ?_⟩
  have hcast := congrArg (fun a : 𝓞 F => (a : F)) hm
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd0
  apply mul_left_cancel₀ hdF
  rw [mul_sub]
  rw [← hnum_eq u hu, ← hnum_eq v hv]
  simpa only [map_mul, map_sub, mul_comm] using hcast.symm

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking

end

section
open scoped ENNReal

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking
noncomputable section

private theorem ball_count
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (x : ι → E) (T : Finset ι)
    (a : E) (ρ r : ℝ) (hρ : 0 ≤ ρ) (hr : 0 < r)
    (hb : ∀ i ∈ T, ‖x i - a‖ ≤ ρ)
    (hs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * r ≤ ‖x i - x j‖) :
    (T.card : ℝ) * r ^ Module.finrank ℝ E ≤ (ρ + r) ^ Module.finrank ℝ E := by
  classical
  borelize E
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  have D : Set.Pairwise (T : Set ι) (fun i j => Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    simpa [two_mul] using hs i hi j hj hij
  have hsub : (⋃ i ∈ T, Metric.ball (x i) r) ⊆ Metric.ball a (ρ + r) := by
    refine Set.iUnion₂_subset fun i hi => ?_
    apply Metric.ball_subset_ball'
    rw [dist_eq_norm]
    linarith [hb i hi]
  have hI : (T.card : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (Metric.ball 0 1) ≤
      ENNReal.ofReal ((ρ + r) ^ Module.finrank ℝ E) * μ (Metric.ball 0 1) := by
    calc
      _ = μ (⋃ i ∈ T, Metric.ball (x i) r) := by
        rw [MeasureTheory.measure_biUnion_finset D (fun i _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (Metric.ball a (ρ + r)) := MeasureTheory.measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ (by linarith)
  have hJ := (ENNReal.mul_le_mul_iff_left
    (Metric.measure_ball_pos μ (0 : E) zero_lt_one).ne'
    MeasureTheory.measure_ball_lt_top.ne).1 hI
  have hK := ENNReal.toReal_le_of_le_ofReal (pow_nonneg (by linarith : 0 ≤ ρ + r) _) hJ
  simpa [ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using hK

theorem colored_euclidean_power_packing
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E)
    (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {ι : Type*}
      (x : ι → E) (col : ι → Fin n) (T : Finset ι)
      (a : E) (ρ W : ℝ), 0 ≤ ρ → 0 < W →
      (∀ i ∈ T, ‖x i - a‖ ≤ ρ) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → col i = col j →
        c ≤ ‖x i - x j‖ ^ Module.finrank ℝ E * W) →
      (T.card : ℝ) ≤ K * (n : ℝ) *
        (1 + ρ ^ Module.finrank ℝ E * W) := by
  classical
  let d := Module.finrank ℝ E
  let q : ℝ := c / 2 ^ d
  have hq : 0 < q := by dsimp [q]; positivity
  let K : ℝ := 2 ^ d * (1 + 1 / q)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n ι x col T a ρ W hρ hW hb hs
  let s : ℝ := (c / W) ^ ((d : ℝ)⁻¹)
  have hspos : 0 < s := by dsimp [s]; positivity
  have hspow : s ^ d = c / W := Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_of_gt hd)
  let r : ℝ := s / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrpow : r ^ d * W = q := by
    dsimp [r, q]
    rw [div_pow, hspow]
    field_simp
  have hcolor (k : Fin n) : ((T.filter (fun i => col i = k)).card : ℝ) ≤
      K * (1 + ρ ^ d * W) := by
    let U := T.filter (fun i => col i = k)
    have hp : (U.card : ℝ) * r ^ d ≤ (ρ + r) ^ d := by
      apply ball_count x U a ρ r hρ hr
      · intro i hi
        exact hb i (Finset.mem_filter.mp hi).1
      · intro i hi j hj hij
        have hi' := Finset.mem_filter.mp hi
        have hj' := Finset.mem_filter.mp hj
        have hsep := hs i hi'.1 j hj'.1 hij (hi'.2.trans hj'.2.symm)
        have hpow : s ^ d ≤ ‖x i - x j‖ ^ d := by
          rw [hspow]
          exact (div_le_iff₀ hW).2 hsep
        have hle : s ≤ ‖x i - x j‖ := le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd) (norm_nonneg _) hpow
        dsimp [r]
        linarith
    have hadd : (ρ + r) ^ d ≤ 2 ^ d * (ρ ^ d + r ^ d) := by
      calc
        _ ≤ 2 ^ (d - 1) * (ρ ^ d + r ^ d) := add_pow_le hρ hr.le d
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le d 1)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (hp.trans hadd) hW.le
    have hbnd : (U.card : ℝ) * q ≤ 2 ^ d * (ρ ^ d * W + q) := by
      simpa only [mul_add, add_mul, mul_assoc, hrpow] using hmul
    have hz : 0 ≤ ρ ^ d * W := by positivity
    have hlast : 2 ^ d * (ρ ^ d * W + q) ≤ K * (1 + ρ ^ d * W) * q := by
      dsimp [K]
      field_simp
      nlinarith [mul_nonneg hq.le hz]
    exact (mul_le_mul_iff_left₀ hq).1 (hbnd.trans hlast)
  have hcard : T.card = ∑ k : Fin n, (T.filter (fun i => col i = k)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (s := T) (t := Finset.univ)
      (f := col) (by intro i hi; simp))
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ k : Fin n, K * (1 + ρ ^ d * W) := Finset.sum_le_sum (fun k _ => hcolor k)
    _ = _ := by simp [d, mul_comm, mul_left_comm, mul_assoc]

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking

end

section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open ArithmeticGramSteps

 def aliasTrace (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : F →+ PoissonArch.Space F :=
  (PoissonArch.traceAdapter F).toAddMonoidHom.comp
    ((PoissonArch.infiniteAdeleToSpace F).toAddMonoidHom.comp
      ((RingHom.fst _ _).comp (sLocalDiagonal F S)).toAddMonoidHom)

private theorem aliasTrace_coordinates (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) :
    mixedEmbedding.euclidean.toMixed F
      ((PoissonArch.traceAdapter F).symm (aliasTrace F S t)) = mixedEmbedding F t := by
  change mixedEmbedding.euclidean.toMixed F
    ((PoissonArch.traceAdapter F).symm ((PoissonArch.traceAdapter F) _)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change mixedEmbedding.euclidean.toMixed F
    (PoissonArch.infiniteAdeleToSpace F (algebraMap F (InfiniteAdeleRing F) t)) = _
  rw [PoissonArch.infiniteAdeleToSpace_coordinates]
  exact (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp (K := F) (x := t)).symm

private theorem place_le_mixed_norm (F : Type) [Field F] [NumberField F]
    (x : mixedEmbedding.mixedSpace F) (v : InfinitePlace F) :
    mixedEmbedding.normAtPlace v x ≤ ‖x‖ := by
  by_cases hv : v.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv]
    exact (norm_le_pi_norm x.1 ⟨v, hv⟩).trans (norm_fst_le x)
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hv)]
    exact (norm_le_pi_norm x.2 ⟨v, InfinitePlace.not_isReal_iff_isComplex.mp hv⟩).trans
      (norm_snd_le x)

theorem same_color_alias_power_separation
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (k : (v : S) → ℤ)
    (C : ℝ) (hC : 0 < C)
    (hfinite : ∀ t : F,
      (∀ (x : PoissonFinite.Space F S), x ∈ PoissonS.finiteBall F S k →
        ∀ v : S, e v (x v * algebraMap F (v.val.adicCompletion F) t) = 1) →
      (∏ v : S, NumberField.FinitePlace.mk v.val t) ≤ C)
    (g : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k) → F)
    (hg : ∀ ν, PoissonArch.traceAdapter F
      (PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (g ν)).1) =
        (ν : PoissonArch.Space F))
    (hgfinite : ∀ ν (x : PoissonFinite.Space F S),
      x ∈ PoissonS.finiteBall F S k → ∀ v : S,
        e v (x v * algebraMap F (v.val.adicCompletion F) (g ν)) = 1)
    {n : ℕ} (col : F → Fin n)
    (hcolor : ∀ ν μ, col (g ν) = col (g μ) →
      ∃ m : sIntegerRing F S, g ν - g μ = (m : F)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : ℝ), 1 ≤ V →
      ∀ (p : ProbeSeparation.Presentation F S)
        (P : Finset (ProbeSeparation.ReducedPair F S)),
        (∀ α ∈ P, ProbeSeparation.denominatorNorm F α ≤ V) →
      ∀ (r : F → ProbeSeparation.Integers F S),
        (∀ (a : F) (x : PoissonFinite.Space F S),
          x ∈ PoissonS.finiteBall F S k → ∀ v : S,
            e v (x v * algebraMap F (v.val.adicCompletion F) (a + (r a : F))) = 1) →
      ∀ (β γ : ProbeSeparation.ReducedPair F S)
        (ν μ : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)),
        β ∈ P → γ ∈ P → (β, ν) ≠ (γ, μ) →
        col (g ν) = col (g μ) →
        c ≤ ‖(normalizedFrequency F S r (ProbeSeparation.value F p β) +
                  (ν : PoissonArch.Space F)) -
              (normalizedFrequency F S r (ProbeSeparation.value F p γ) +
                  (μ : PoissonArch.Space F))‖ ^ Module.finrank ℚ F * V ^ 2 := by
  let L := (mixedEmbedding.euclidean.toMixed F).toContinuousLinearMap.comp
    (PoissonArch.traceAdapter F).symm.toContinuousLinearMap
  let M : ℝ := max ‖L‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD : 0 < M ^ Module.finrank ℚ F * C := mul_pos (pow_pos hM _) hC
  refine ⟨(M ^ Module.finrank ℚ F * C)⁻¹, inv_pos.mpr hD, ?_⟩
  intro V hV p P hP r hr β γ ν μ hβ hγ hne hcol
  let a := ProbeSeparation.value F p β
  let b := ProbeSeparation.value F p γ
  let t := (a + (r a : F) + g ν) - (b + (r b : F) + g μ)
  obtain ⟨m, hm⟩ := hcolor ν μ hcol
  let q : ProbeSeparation.Integers F S := r a - r b + m
  have ht : t = a - b + (q : F) := by
    change (a + (r a : F) + g ν) - (b + (r b : F) + g μ) =
      a - b + ((r a : F) - (r b : F) + (m : F))
    rw [← hm]
    ring
  have htfinite : ∀ x : PoissonFinite.Space F S,
      x ∈ PoissonS.finiteBall F S k → ∀ v : S,
        e v (x v * algebraMap F (v.val.adicCompletion F) t) = 1 := by
    intro x hx v
    dsimp [t]
    rw [map_sub, mul_sub, AddChar.map_sub_eq_div]
    have ha := hr a x hx v
    have hb := hr b x hx v
    rw [map_add, mul_add, AddChar.map_add_eq_mul, ha, hgfinite ν x hx v,
      map_add, mul_add, AddChar.map_add_eq_mul, hb, hgfinite μ x hx v]
    simp
  have hfin := hfinite t htfinite
  have hlow : 1 ≤ ProbeSeparation.productNorm F S t * V ^ 2 := by
    by_cases hbg : β = γ
    · subst γ
      have ht' : t = g ν - g μ := by dsimp [t, a, b]; ring
      have hq : q ≠ 0 := by
        intro hq
        have htzero : t = 0 := by simpa [hq, a, b] using ht
        have hgzero : g ν = g μ := sub_eq_zero.mp (ht'.symm.trans htzero)
        have hv : ν = μ := by
          apply Subtype.ext
          rw [← hg ν, ← hg μ, hgzero]
        exact hne (by rw [hv])
      have hp := probe_sinteger_product_norm_lower_bound F S q hq
      have htq : t = (q : F) := by simpa [a, b] using ht
      rw [← htq] at hp
      have hVs : 1 ≤ V ^ 2 := by nlinarith
      exact le_trans hp (le_mul_of_one_le_right (by linarith) hVs)
    · have hp := probe_reduced_fraction_separation F S p V hV P hP β γ hβ hγ hbg q
      rw [← ht] at hp
      rw [Real.rpow_neg (by linarith : 0 ≤ V), Real.rpow_two] at hp
      exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < V ^ 2)).mp hp
  have harch : (∏ v : InfinitePlace F, v t ^ v.mult) ≤
      M ^ Module.finrank ℚ F * ‖aliasTrace F S t‖ ^ Module.finrank ℚ F := by
    have hplace (v : InfinitePlace F) : v t ≤ M * ‖aliasTrace F S t‖ := by
      calc
        v t = mixedEmbedding.normAtPlace v (mixedEmbedding F t) :=
          (mixedEmbedding.normAtPlace_apply v t).symm
        _ ≤ ‖mixedEmbedding F t‖ := place_le_mixed_norm F _ v
        _ = ‖L (aliasTrace F S t)‖ := by
          congr 1
          exact (aliasTrace_coordinates F S t).symm
        _ ≤ ‖L‖ * ‖aliasTrace F S t‖ := L.le_opNorm _
        _ ≤ M * ‖aliasTrace F S t‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    calc
      (∏ v : InfinitePlace F, v t ^ v.mult) ≤
          ∏ v : InfinitePlace F, (M * ‖aliasTrace F S t‖) ^ v.mult := by
        apply Finset.prod_le_prod₀
        · intro v _; positivity
        · intro v _; exact pow_le_pow_left₀ (apply_nonneg _ _) (hplace v) _
      _ = M ^ Module.finrank ℚ F * ‖aliasTrace F S t‖ ^ Module.finrank ℚ F := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_pow]
  have hup : ProbeSeparation.productNorm F S t ≤
      (M ^ Module.finrank ℚ F * C) * ‖aliasTrace F S t‖ ^ Module.finrank ℚ F := by
    rw [ProbeSeparation.productNorm]
    have heq : (∏ v ∈ S, FinitePlace.mk v t) = ∏ v : S, FinitePlace.mk v.val t := by
      exact (Finset.prod_coe_sort S (fun v => FinitePlace.mk v t)).symm
    rw [heq]
    calc
      _ ≤ (M ^ Module.finrank ℚ F * ‖aliasTrace F S t‖ ^ Module.finrank ℚ F) * C :=
        mul_le_mul harch hfin (by positivity) (by positivity)
      _ = _ := by ring
  have hfreq : aliasTrace F S t =
      (normalizedFrequency F S r a + (ν : PoissonArch.Space F)) -
        (normalizedFrequency F S r b + (μ : PoissonArch.Space F)) := by
    simp only [t, map_sub]
    rw [map_add (aliasTrace F S) (a + (r a : F)) (g ν),
      map_add (aliasTrace F S) (b + (r b : F)) (g μ)]
    change (normalizedFrequency F S r a +
      PoissonArch.traceAdapter F (PoissonArch.infiniteAdeleToSpace F
        (sLocalDiagonal F S (g ν)).1)) -
      (normalizedFrequency F S r b +
      PoissonArch.traceAdapter F (PoissonArch.infiniteAdeleToSpace F
        (sLocalDiagonal F S (g μ)).1)) = _
    rw [hg ν, hg μ]
  apply (inv_le_iff_one_le_mul₀ hD).mpr
  rw [← hfreq]
  calc
    1 ≤ ProbeSeparation.productNorm F S t * V ^ 2 := hlow
    _ ≤ ((M ^ Module.finrank ℚ F * C) *
        ‖aliasTrace F S t‖ ^ Module.finrank ℚ F) * V ^ 2 :=
      mul_le_mul_of_nonneg_right hup (sq_nonneg V)
    _ = _ := by ring

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking

end

section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

private theorem coordinates (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : S → ℤ) :
    ∃ g : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k) → F,
      (∀ ν, g ν ∈ (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) * (PoissonS.ballFractionalIdeal F S k)⁻¹) ∧
      (∀ ν, PoissonArch.traceAdapter F (PoissonArch.minkowskiEmbedding F (g ν)) = (ν : PoissonArch.Space F)) := by
  let I : PoissonArch.NonzeroFractionalIdeal F := Units.mk0 (PoissonS.ballFractionalIdeal F S k) (PoissonS.ballFractionalIdeal_ne_zero F S k)
  have h (ν : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)) :
      (PoissonArch.traceAdapter F).symm (ν : PoissonArch.Space F) ∈ PoissonArch.idealTraceDual F I := by
    intro x hx
    have hv : (ν : PoissonArch.Space F) ∈ PoissonArch.dualLattice (PoissonArch.idealLattice F I) := by
      simpa only [I, ← PoissonS.ballArchLattice_eq] using ν.property
    rw [PoissonArch.dualLattice, LinearMap.BilinForm.mem_dualSubmodule] at hv
    have hm := (PoissonArch.mem_idealLattice F I _).mpr ⟨x, hx, rfl⟩
    have hh := hv _ hm
    simp only [innerₗ_apply_apply, Submodule.mem_one] at hh
    change ∃ n : ℤ, (n : ℝ) = _ at hh ⊢
    simpa only [PoissonArch.tracePairing_eq_inner, ContinuousLinearEquiv.apply_symm_apply, real_inner_comm] using hh
  have hex (ν : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)) :
      ∃ t : F, t ∈ (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) * (PoissonS.ballFractionalIdeal F S k)⁻¹ ∧
        PoissonArch.minkowskiEmbedding F t = (PoissonArch.traceAdapter F).symm (ν : PoissonArch.Space F) := by
    have hh := h ν
    rw [PoissonArch.idealTraceDual_eq] at hh
    exact (PoissonArch.mem_idealLattice F _ _).mp hh
  choose g hg heq using hex
  exact ⟨g, hg, fun ν => by rw [heq]; simp⟩
private theorem dual_le (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : S → ℤ) (hk : ∀ v, k v ≤ 0) :
    (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) * (PoissonS.ballFractionalIdeal F S k)⁻¹ ≤
      (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) := by
  have h : 1 ≤ PoissonS.ballFractionalIdeal F S k := by
    apply Finset.one_le_prod
    intro v _
    exact one_le_zpow_of_nonpos₀ (bot_lt_iff_ne_bot.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot)) FractionalIdeal.coeIdeal_le_one (hk v)
  have hi : (PoissonS.ballFractionalIdeal F S k)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ h
  simpa using mul_le_mul_of_nonneg_left hi (show 0 ≤ (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) from bot_le)
private theorem finite_bound (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (hne : ∀ v, ∃ y, e v y ≠ 1) (k : S → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : F,
      (∀ x : PoissonFinite.Space F S, x ∈ PoissonS.finiteBall F S k →
        ∀ v : S, e v (x v * algebraMap F (v.val.adicCompletion F) t) = 1) →
      (∏ v : S, FinitePlace.mk v.val t) ≤ C := by
  choose y hy using hne
  let R : S → ℝ := fun v => (v.val.asIdeal.absNorm : ℝ) ^ (-k v)
  have hR (v : S) : 0 < R v := zpow_pos (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.val.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.val.ne_bot⟩)) _
  let B : S → ℝ := fun v => ‖y v‖ / R v
  have hB (v : S) : 0 < B v := div_pos (norm_pos_iff.mpr (fun hz => hy v (by simp [hz]))) (hR v)
  refine ⟨∏ v, B v, Finset.prod_pos (fun v _ => hB v), ?_⟩
  intro t ht
  apply Finset.prod_le_prod₀
  · intro v _; rw [FinitePlace.mk_apply]; exact norm_nonneg _
  · intro v _
    rw [FinitePlace.mk_apply]
    change ‖algebraMap F (v.val.adicCompletion F) t‖ ≤ B v
    by_contra! hlarge
    let z := algebraMap F (v.val.adicCompletion F) t
    have hz : z ≠ 0 := by
      intro h0
      have : ‖z‖ = 0 := by rw [h0, norm_zero]
      change B v < ‖z‖ at hlarge
      rw [this] at hlarge
      exact (not_lt_of_ge (hB v).le) hlarge
    have hsmall : ‖y v / z‖ ≤ R v := by
      rw [norm_div]
      exact ((div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
        (le_of_lt (by simpa only [mul_comm] using (div_lt_iff₀ (hR v)).mp hlarge)))
    have hx : (Pi.single v (y v / z) : PoissonFinite.Space F S) ∈ PoissonS.finiteBall F S k := by
      intro w
      by_cases hw : w = v
      · subst w; simpa only [Pi.single_eq_same, R] using hsmall
      · rw [Pi.single_eq_of_ne hw, norm_zero]
        exact (hR w).le
    have hh := ht _ hx v
    exact hy v (by simpa [z, hz] using hh)

private theorem arch_product (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] (x : InfiniteAdeleRing F) :
    (∏ v : InfinitePlace F, (archTraceCharacter v (x v) : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x v)).re) : ℂ)) := by
  simp only [archTraceCharacter_of_isComplex _ (IsTotallyComplex.isComplex _),
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply, Circle.coe_exp]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem canonical_diagonal (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m : sIntegerRing F S) :
    (∏ v : InfinitePlace F, archTraceCharacter v (algebraMap F v.Completion (m : F))) *
      (∏ v : S, localFiniteCharacter F v.val
        (algebraMap F (v.val.adicCompletion F) (m : F))) = 1 := by
  have hfinite : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (m : F)) = 1 :=
    fun v hv => localFiniteCharacter_eq_one_of_mem_integers F v _
      ((mem_sIntegerRing_iff F S (m : F)).mp m.property v hv)
  have hsub : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 F) =>
        localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (m : F))) ⊆
      (S : Set (HeightOneSpectrum (𝓞 F))) :=
    Function.mulSupport_subset_iff'.mpr hfinite
  have hfin := finprod_eq_prod_of_mulSupport_subset _ hsub
  have hcoe :
      (∏ v : S, localFiniteCharacter F v.val (algebraMap F (v.val.adicCompletion F) (m : F))) =
      ∏ v ∈ S, localFiniteCharacter F v (algebraMap F (v.adicCompletion F) (m : F)) :=
    (Finset.prod_subtype S (fun _ => Iff.rfl)
      (fun w => localFiniteCharacter F w (algebraMap F (w.adicCompletion F) (m : F)))).symm
  rw [hcoe, ← hfin]
  exact traceCharacter_diagonal_product_formula F (m : F)

theorem trace_coordinates_and_finite_annihilator
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (χ : SLocalProduct F S → ℂ)
    (hχ : ∀ x, χ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
        ∏ v : S, (e v (x.2 v) : ℂ))
    (htrace : ∀ m : sIntegerRing F S, χ (sIntegerDiagonal F S m) = 1)
    (k : (v : S) → ℤ) (hk : ∀ v, k v ≤ 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t : F,
        (∀ (x : PoissonFinite.Space F S), x ∈ PoissonS.finiteBall F S k →
          ∀ v : S, e v (x v * algebraMap F (v.val.adicCompletion F) t) = 1) →
        (∏ v : S, NumberField.FinitePlace.mk v.val t) ≤ C) ∧
    ∃ g : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k) → F,
      (∀ ν, g ν ∈ (PoissonArch.codifferentIdeal F :
          FractionalIdeal (𝓞 F)⁰ F) * (PoissonS.ballFractionalIdeal F S k)⁻¹) ∧
      (∀ ν, g ν ∈ (PoissonArch.codifferentIdeal F :
          FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ ν, PoissonArch.traceAdapter F
        (PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (g ν)).1) =
          (ν : PoissonArch.Space F)) ∧
      (∀ ν (x : PoissonFinite.Space F S),
        x ∈ PoissonS.finiteBall F S k → ∀ v : S,
          e v (x v * algebraMap F (v.val.adicCompletion F) (g ν)) = 1) := by
  letI : IsTotallyComplex F := primitive12_totallyComplex F ζ12 hζ12
  have heq : ∀ v : S, e v = localFiniteCharacter F v.val := by
    let P : PoissonFinite.Space F S → ℂ := fun x => ∏ v : S, (e v (x v) : ℂ)
    let Q : PoissonFinite.Space F S → ℂ := fun x =>
      ∏ v : S, (localFiniteCharacter F v.val (x v) : ℂ)
    have hP : Continuous P := by
      exact continuous_finsetProd _ (fun v _ => continuous_subtype_val.comp
        ((he v).comp (continuous_apply v)))
    have hQ : Continuous Q := by
      exact continuous_finsetProd _ (fun v _ => continuous_subtype_val.comp
        ((continuous_localFiniteCharacter F v.val).comp (continuous_apply v)))
    have hPQ : P = Q := by
      apply (PoissonSFiniteDensity.diagonal_denseRange F S).equalizer hP hQ
      funext m
      let A := ∏ v : InfinitePlace F, (archTraceCharacter v
        (algebraMap F v.Completion (m : F)) : ℂ)
      have hA : A ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro v _
        exact Circle.coe_ne_zero _
      have hp : A * P (PoissonSFiniteDensity.diagonal F S m) = 1 := by
        have ha := arch_product F (fun v => algebraMap F v.Completion (m : F))
        change A = _ at ha
        rw [ha]
        simpa only [P, PoissonSFiniteDensity.diagonal_apply,
          sIntegerDiagonal_apply, sLocalDiagonal_infinite, sLocalDiagonal_finite] using
          (hχ (sIntegerDiagonal F S m)).symm.trans (htrace m)
      have hq : A * Q (PoissonSFiniteDensity.diagonal F S m) = 1 := by
        have h := congrArg Circle.coeHom (canonical_diagonal F S m)
        simp only [map_mul, map_prod, map_one] at h
        exact h
      exact mul_left_cancel₀ hA (hp.trans hq.symm)
    intro v
    apply AddChar.ext
    intro x
    apply Subtype.ext
    have h := congrFun hPQ (Pi.single v x)
    have hp : P (Pi.single v x) = (e v x : ℂ) := by
      dsimp only [P]
      rw [Finset.prod_eq_single v]
      · simp
      · intro w _ hw
        simp [Pi.single_eq_of_ne hw]
      · simp
    have hq : Q (Pi.single v x) = (localFiniteCharacter F v.val x : ℂ) := by
      dsimp only [Q]
      rw [Finset.prod_eq_single v]
      · simp
      · intro w _ hw
        simp [Pi.single_eq_of_ne hw]
      · simp
    exact hp.symm.trans (h.trans hq)
  obtain ⟨g, hg, hcoord⟩ := coordinates F S k
  have hcodiff (ν : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)) :
      g ν ∈ (PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) :=
    dual_le F S k hk (hg ν)
  have hcoord' (ν : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)) :
      PoissonArch.traceAdapter F
        (PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (g ν)).1) =
          (ν : PoissonArch.Space F) := by
    have hd : PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F S (g ν)).1 =
        PoissonArch.minkowskiEmbedding F (g ν) := by
      apply (mixedEmbedding.euclidean.toMixed F).injective
      rw [PoissonArch.infiniteAdeleToSpace_coordinates]
      change InfiniteAdeleRing.ringEquiv_mixedSpace F ((sLocalDiagonal F S) (g ν)).1 =
        mixedEmbedding F (g ν)
      rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      ext v <;> simp [sLocalDiagonal_infinite, mixedEmbedding,
        AbsoluteValue.Completion.algebraMap_def] <;> rfl
    rw [hd]
    exact hcoord ν
  have hne : ∀ v : S, ∃ y, e v y ≠ 1 := by
    intro v
    by_contra! h
    have hz : (1 : v.val.adicCompletion F) = 0 := by
      apply (localFiniteCharacter_nondegenerate F v.val 1).mp
      intro y
      simpa [← heq v] using h y
    exact one_ne_zero hz
  obtain ⟨C, hC, hbound⟩ := finite_bound F S e hne k
  refine ⟨C, hC, hbound, g, hg, hcodiff, hcoord', ?_⟩
  intro ν x hx v
  have hdual : PoissonFinite.diagonal F S (g ν) ∈
      PoissonS.finiteBallAnnihilator F S k := by
    rw [PoissonS.finiteBallAnnihilator_eq]
    intro w
    apply (PoissonS.ScaleShift.norm_ball_iff_valuation F w.val
      (-PoissonS.differentExponent F w.val - k w) _).mpr
    have hval := (PoissonS.ScaleShift.fractionalIdeal_mem_iff_valuations F _
      (mul_ne_zero (Units.ne_zero (PoissonArch.codifferentIdeal F))
        (inv_ne_zero (PoissonS.ballFractionalIdeal_ne_zero F S k))) (g ν)).mp (hg ν) w.val
    have hc : FractionalIdeal.count F w.val
        ((PoissonArch.codifferentIdeal F : FractionalIdeal (𝓞 F)⁰ F) *
          (PoissonS.ballFractionalIdeal F S k)⁻¹) =
        -PoissonS.differentExponent F w.val - k w := by
      rw [FractionalIdeal.count_mul F w.val
        (Units.ne_zero (PoissonArch.codifferentIdeal F))
        (inv_ne_zero (PoissonS.ballFractionalIdeal_ne_zero F S k)),
        PoissonArch.codifferentIdeal_eq_inv_different, FractionalIdeal.count_inv,
        FractionalIdeal.count_inv, PoissonS.ScaleShift.count_ballFractionalIdeal,
        dif_pos w.property]
      rfl
    rw [hc] at hval
    exact (HeightOneSpectrum.adicCompletion.valued_coe F w.val (g ν)).trans_le hval
  have hs : (Pi.single v (x v) : PoissonFinite.Space F S) ∈
      PoissonS.finiteBall F S k := by
    intro w
    by_cases hw : w = v
    · subst w
      simpa using hx v
    · rw [Pi.single_eq_of_ne hw, norm_zero]
      exact (zpow_pos (by exact_mod_cast
        (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w.val))) _).le
  have ht := hdual (Pi.single v (x v)) hs
  rw [PoissonS.finiteBallTraceCharacter_apply] at ht
  have hp : (∏ w : S, localFiniteCharacter F w.val
      ((Pi.single v (x v) : PoissonFinite.Space F S) w *
        PoissonFinite.diagonal F S (g ν) w)) =
      localFiniteCharacter F v.val (x v * algebraMap F (v.val.adicCompletion F) (g ν)) := by
    rw [Finset.prod_eq_single v]
    · rw [Pi.single_eq_same]
      rfl
    · intro w _ hw
      simp [Pi.single_eq_of_ne hw]
    · simp
  rw [heq v]
  exact hp.symm.trans ht

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramPacking

end

section

namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

theorem dual_alias_ball_finite
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : (v : S) → ℤ)
    (c : PoissonArch.Space F) (ρ : ℝ) :
    {z : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k) |
       ‖(z : PoissonArch.Space F) - c‖ ≤ ρ}.Finite := by
  rw [PoissonS.ballArchLattice_eq F S k]
  let L := PoissonArch.idealLattice F
      (Units.mk0 (PoissonS.ballFractionalIdeal F S k)
        (PoissonS.ballFractionalIdeal_ne_zero F S k))
  change {z : PoissonArch.dualLattice L | ‖(z : PoissonArch.Space F) - c‖ ≤ ρ}.Finite
  letI : DiscreteTopology L := inferInstance
  letI : IsZLattice ℝ L := inferInstance
  letI : DiscreteTopology (PoissonArch.dualLattice L).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (PoissonArch.dualLattice L))
  letI : DiscreteTopology ↥(PoissonArch.dualLattice L : Set (PoissonArch.Space F)) :=
    inferInstanceAs (DiscreteTopology (PoissonArch.dualLattice L))
  have hclosed : IsClosed (PoissonArch.dualLattice L : Set (PoissonArch.Space F)) :=
    AddSubgroup.isClosed_of_discreteTopology (U := (PoissonArch.dualLattice L).toAddSubgroup)
  have hd : DiscreteTopology ↥(PoissonArch.dualLattice L) := inferInstance
  have hfin : (Metric.closedBall c ρ ∩
      (PoissonArch.dualLattice L : Set (PoissonArch.Space F))).Finite :=
    Metric.finite_isBounded_inter_isClosed
      (DiscreteTopology.isDiscrete (s := (PoissonArch.dualLattice L : Set (PoissonArch.Space F))))
      Metric.isBounded_closedBall hclosed
  have hpre := hfin.preimage (f := fun z : PoissonArch.dualLattice L =>
      (z : PoissonArch.Space F)) Subtype.val_injective.injOn
  apply hpre.subset
  intro z hz
  exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hz, z.property⟩

theorem dual_alias_family_finite
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (k : (v : S) → ℤ)
    {ι : Type*} [Finite ι] (b : ι → PoissonArch.Space F) (α : ι) (ρ : ℝ) :
    ∃ T : Finset (ι × PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)),
      ∀ z, z ∈ T ↔ ‖(z.2 : PoissonArch.Space F) - (b α - b z.1)‖ ≤ ρ := by
  classical
  let A := fun i : ι => {z : PoissonArch.dualLattice (PoissonS.ballArchLattice F S k) |
      ‖(z : PoissonArch.Space F) - (b α - b i)‖ ≤ ρ}
  have hA : ∀ i, (A i).Finite := fun i => dual_alias_ball_finite F S k (b α - b i) ρ
  have hf : (⋃ i : ι, (fun z => (i, z)) '' A i).Finite :=
    Set.finite_iUnion (fun i => (hA i).image (fun z => (i, z)))
  refine ⟨hf.toFinset, fun z => ?_⟩
  rw [Set.Finite.mem_toFinset]
  simp only [Set.mem_iUnion, Set.mem_image, Prod.mk.injEq, A, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨z.1, z.2, hz, rfl⟩

theorem trace_dual_alias_packing
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (χ : SLocalProduct F S → ℂ)
    (hχ : ∀ x, χ x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ v : InfinitePlace F, 2 *
          (InfinitePlace.Completion.extensionEmbedding v (x.1 v)).re) : ℂ)) *
        ∏ v : S, (e v (x.2 v) : ℂ))
    (htrace : ∀ m : sIntegerRing F S, χ (sIntegerDiagonal F S m) = 1)
    (k : (v : S) → ℤ) (hk : ∀ v, k v ≤ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (V ρ : ℝ), 1 ≤ V → 0 ≤ ρ →
      ∀ (p : ProbeSeparation.Presentation F S)
        (P : Finset (ProbeSeparation.ReducedPair F S)),
        (∀ α ∈ P, ProbeSeparation.denominatorNorm F α ≤ V) →
        ∀ r : F → ProbeSeparation.Integers F S,
        (∀ (a : F) (x : PoissonFinite.Space F S),
          x ∈ PoissonS.finiteBall F S k → ∀ v : S,
            e v (x v * algebraMap F (v.val.adicCompletion F) (a + (r a : F))) = 1) →
        let b := fun α : ↥P => normalizedFrequency F S r (ProbeSeparation.value F p α.val);
        ∀ α : ↥P, ∃ T : Finset (↥P ×
            PoissonArch.dualLattice (PoissonS.ballArchLattice F S k)),
          (∀ z, z ∈ T ↔ ‖(z.2 : PoissonArch.Space F) - (b α - b z.1)‖ ≤ ρ) ∧
          (T.card : ℝ) ≤ D * (1 + ρ ^ Module.finrank ℚ F * V ^ 2) := by
  classical
  obtain ⟨C, hC, hfinite, g, hgideal, hgcodiff, hg, hgfinite⟩ :=
    ArithmeticGramPacking.trace_coordinates_and_finite_annihilator
      F ζ12 hζ12 S e he χ hχ htrace k hk
  obtain ⟨n, hn, col, hcol⟩ := ArithmeticGramPacking.codifferent_finite_colors F
  have hcolor : ∀ ν μ, col (g ν) = col (g μ) →
      ∃ m : sIntegerRing F S, g ν - g μ = (m : F) := by
    intro ν μ h
    obtain ⟨m, hm⟩ := hcol (g ν) (g μ) (hgcodiff ν) (hgcodiff μ) h
    refine ⟨⟨(m : F), ?_⟩, hm⟩
    exact ((S : Set (HeightOneSpectrum (𝓞 F))).integer F).algebraMap_mem m
  obtain ⟨c, hc, hsep⟩ :=
    ArithmeticGramPacking.same_color_alias_power_separation
      F S e k C hC hfinite g hg hgfinite col hcolor
  have hd : 0 < Module.finrank ℝ (PoissonArch.Space F) := by
    rw [NumberField.mixedEmbedding.euclidean.finrank]
    exact Module.finrank_pos
  obtain ⟨K, hK, hpack⟩ :=
    ArithmeticGramPacking.colored_euclidean_power_packing
      (PoissonArch.Space F) hd c hc
  refine ⟨K * (n : ℝ), mul_nonneg hK (Nat.cast_nonneg n), ?_⟩
  intro V ρ hV hρ p P hP r hr
  dsimp only
  let b : ↥P → PoissonArch.Space F := fun β =>
    normalizedFrequency F S r (ProbeSeparation.value F p β.val)
  intro α
  obtain ⟨T, hT⟩ := dual_alias_family_finite F S k b α ρ
  refine ⟨T, hT, ?_⟩
  let x : ↥P × PoissonArch.dualLattice (PoissonS.ballArchLattice F S k) →
      PoissonArch.Space F := fun z => b z.1 + (z.2 : PoissonArch.Space F)
  have hball : ∀ z ∈ T, ‖x z - b α‖ ≤ ρ := by
    intro z hz
    have hh := (hT z).mp hz
    have heq : x z - b α = (z.2 : PoissonArch.Space F) - (b α - b z.1) := by
      dsimp [x]
      abel
    rwa [heq]
  have hs : ∀ z ∈ T, ∀ w ∈ T, z ≠ w →
      col (g z.2) = col (g w.2) →
      c ≤ ‖x z - x w‖ ^ Module.finrank ℝ (PoissonArch.Space F) * V ^ 2 := by
    intro z hz w hw hne hsame
    rw [NumberField.mixedEmbedding.euclidean.finrank]
    apply hsep V hV p P hP r hr z.1.val w.1.val z.2 w.2
      z.1.property w.1.property ?_ hsame
    intro heq
    apply hne
    have hfst : z.1.val = w.1.val := (Prod.mk.inj heq).1
    have hsnd : z.2 = w.2 := (Prod.mk.inj heq).2
    exact Prod.ext (Subtype.ext hfst) hsnd
  have hW : 0 < V ^ 2 := by nlinarith
  have hb := hpack n x (fun z => col (g z.2)) T (b α) ρ (V ^ 2)
    hρ hW hball hs
  simpa only [NumberField.mixedEmbedding.euclidean.finrank] using hb

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.SmoothThetaAndGramKernels
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

noncomputable section

def initialTheta (F : Type*) [Field F] [NumberField F]
    (v : Ideal (𝓞 F) → ℂ) (X : ℝ) : ℂ :=
  ∑ I ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2 : ℝ) * X)).filter (fun I => I ≠ ⊥),
    (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I : ℝ) / X) : ℂ) * v I

theorem initialTheta_summand_eq_zero_of_not_mem
    (F : Type*) [Field F] [NumberField F] (v : Ideal (𝓞 F) → ℂ)
    {X : ℝ} (hX : 0 < X) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (hout : I ∉ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2 : ℝ) * X)).filter
      (fun J => J ≠ ⊥)) :
    (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I : ℝ) / X) : ℂ) * v I = 0 := by
  have hnorm : (5 / 2 : ℝ) * X < (Ideal.absNorm I : ℝ) := by
    have : ¬ (Ideal.absNorm I : ℝ) ≤ (5 / 2 : ℝ) * X := by
      intro h
      exact hout (Finset.mem_filter.mpr ⟨DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mpr h, hI⟩)
    exact lt_of_not_ge this
  have hw : DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I : ℝ) / X) = 0 :=
    DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_eq_zero_of_ge
      ((le_div_iff₀ hX).mpr hnorm.le)
  simp [hw]

theorem initialTheta_eq_finsum (F : Type*) [Field F] [NumberField F]
    (v : Ideal (𝓞 F) → ℂ) {X : ℝ} (hX : 0 < X) :
    initialTheta F v X = ∑ᶠ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I.val : ℝ) / X) : ℂ) * v I.val := by
  let s := (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2 : ℝ) * X)).subtype (fun I => I ≠ ⊥)
  rw [finsum_eq_finsetSum_of_support_subset (s := s)]
  · exact (Finset.sum_subtype_eq_sum_filter
      (fun I => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I : ℝ) / X) : ℂ) * v I)).symm
  · intro I hI
    by_contra hout
    apply hI
    apply initialTheta_summand_eq_zero_of_not_mem F v hX I.val I.property
    intro hin
    apply hout
    simpa [s] using (Finset.mem_filter.mp hin).1

def initialGram (F : Type) [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (X : ℝ) (b1 b2 : Ideal (𝓞 F)) : ℂ :=
  initialTheta F (fun I => (Q.χ b1) I * (starRingEnd ℂ) ((Q.χ b2) I)) X

end

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.PrimitiveThetaSquareRootBound
section








namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical ContDiff

noncomputable section

private lemma finsum_subtype_ne_bot {F : Type} [Field F] [NumberField F]
    (g : Ideal (𝓞 F) → ℂ) :
    (∑ᶠ I : {I : Ideal (𝓞 F) // I ≠ ⊥}, g I.val)
      = ∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else g I := by
  rw [finsum_subtype_eq_finsum_cond (f := g) (p := fun I : Ideal (𝓞 F) => I ≠ ⊥)]
  apply finsum_congr
  intro I
  rw [finsum_eq_if]
  by_cases hI : I = ⊥ <;> simp [hI]

theorem initial_primitive_sqrt_bound (F : Type) [Field F] [NumberField F]
    (hTC : NumberField.IsTotallyComplex F)
     :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : Ideal (𝓞 F), f ≠ ⊥ →
      ∀ η : DedekindZetaZeroFree.RayClassCharacter F f,
        η.IsPrimitive → ¬ η.IsPrincipal →
        ∀ X : ℝ, 0 < X →
          ‖initialTheta F (fun I => η I) X‖ ≤ A * Real.sqrt (Ideal.absNorm f : ℝ) := by
  classical
  obtain ⟨B, hB0, hB⟩ := initial_annular_transform_mass F hTC
  refine ⟨B, hB0, ?_⟩
  intro f hf η hprim hnonprincipal X hX
  have hq : 0 < (Ideal.absNorm f : ℝ) := by
    have hne : Ideal.absNorm f ≠ 0 := by
      simpa [Ideal.absNorm_eq_zero_iff] using hf
    exact_mod_cast Nat.pos_of_ne_zero hne
  set h : ℝ → ℂ := fun x => (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight x : ℂ) with hh
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [hh]
    exact Complex.ofRealCLM.contDiff.comp DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_contDiff
  have hh_cs : HasCompactSupport h := by
    rw [hh]
    exact DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_hasCompactSupport.comp_left
      (g := fun x : ℝ => (x : ℂ)) (by simp)
  obtain ⟨W, hW, hPoisson⟩ :=
    DedekindZetaZeroFree.LargeSieve.nonprincipalPoisson F hTC f hf η hprim hnonprincipal
  obtain ⟨hSnorm, hSsum, hEq⟩ := hPoisson h hh_cd hh_cs X hX
  have hLHS : (∑ᶠ I : Ideal (𝓞 F), DedekindZetaZeroFree.LargeSieve.idealMellinWeight η.toFun h X I)
      = initialTheta F (fun I => η I) X := by
    rw [initialTheta_eq_finsum F (fun I => η I) hX]
    rw [finsum_subtype_ne_bot (g := fun I : Ideal (𝓞 F) =>
      (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight (Ideal.absNorm I / X) : ℂ) * η I)]
    apply finsum_congr
    intro I
    by_cases hI : I = ⊥
    · simp [DedekindZetaZeroFree.LargeSieve.idealMellinWeight, hI]
    · simp only [hI, ↓reduceIte, DedekindZetaZeroFree.LargeSieve.idealMellinWeight, if_false, hh]
      ring
  have harg : ∀ I : Ideal (𝓞 F),
      X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm f : ℝ)
        = (Ideal.absNorm I : ℝ) / ((Ideal.absNorm f : ℝ) / X) := by
    intro I
    field_simp
  have hv : ∀ I : Ideal (𝓞 F), ‖(starRingEnd ℂ) (η I)‖ ≤ 1 := by
    intro I
    rw [starRingEnd_apply, norm_star]
    exact DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one η I
  have hdual_bound :
      (∑' I : Ideal (𝓞 F), ‖if I = ⊥ then 0
        else (starRingEnd ℂ) (η I) *
          DedekindZetaZeroFree.LargeSieve.fieldTransform ((|NumberField.discr F| : ℤ) : ℝ)
            (NumberField.InfinitePlace.nrComplexPlaces F) h
            (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm f : ℝ))‖)
        ≤ B * ((Ideal.absNorm f : ℝ) / X) := by
    have hkey := hB ((Ideal.absNorm f : ℝ) / X) (div_pos hq hX)
      (fun I : Ideal (𝓞 F) => (starRingEnd ℂ) (η I)) hv
    refine (le_of_eq ?_).trans hkey.2.2
    apply tsum_congr
    intro I
    by_cases hI : I = ⊥
    · simp [hI]
    · simp only [hI, ↓reduceIte]
      rw [harg I]
  have hTsum_bound :
      ‖∑' I : Ideal (𝓞 F), (if I = ⊥ then 0
        else (starRingEnd ℂ) (η I) *
          DedekindZetaZeroFree.LargeSieve.fieldTransform ((|NumberField.discr F| : ℤ) : ℝ)
            (NumberField.InfinitePlace.nrComplexPlaces F) h
            (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm f : ℝ)))‖
        ≤ B * ((Ideal.absNorm f : ℝ) / X) :=
    (norm_tsum_le_tsum_norm hSnorm).trans hdual_bound
  have hcoef : ‖W * (X : ℂ) / (Real.sqrt (Ideal.absNorm f : ℝ) : ℂ)‖
      = X / Real.sqrt (Ideal.absNorm f : ℝ) := by
    rw [norm_div, norm_mul, hW, one_mul]
    simp [RCLike.norm_ofReal, abs_of_nonneg hX.le, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖initialTheta F (fun I => η I) X‖
      = ‖(W * (X : ℂ) / (Real.sqrt (Ideal.absNorm f : ℝ) : ℂ)) *
          ∑' I : Ideal (𝓞 F), (if I = ⊥ then 0
            else (starRingEnd ℂ) (η I) *
              DedekindZetaZeroFree.LargeSieve.fieldTransform ((|NumberField.discr F| : ℤ) : ℝ)
                (NumberField.InfinitePlace.nrComplexPlaces F) h
                (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm f : ℝ)))‖ := by
        rw [← hLHS, hEq]
    _ = ‖W * (X : ℂ) / (Real.sqrt (Ideal.absNorm f : ℝ) : ℂ)‖ *
          ‖∑' I : Ideal (𝓞 F), (if I = ⊥ then 0
            else (starRingEnd ℂ) (η I) *
              DedekindZetaZeroFree.LargeSieve.fieldTransform ((|NumberField.discr F| : ℤ) : ℝ)
                (NumberField.InfinitePlace.nrComplexPlaces F) h
                (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm f : ℝ)))‖ := norm_mul _ _
    _ = (X / Real.sqrt (Ideal.absNorm f : ℝ)) *
          ‖∑' I : Ideal (𝓞 F), (if I = ⊥ then 0
            else (starRingEnd ℂ) (η I) *
              DedekindZetaZeroFree.LargeSieve.fieldTransform ((|NumberField.discr F| : ℤ) : ℝ)
                (NumberField.InfinitePlace.nrComplexPlaces F) h
                (X * (Ideal.absNorm I : ℝ) / (Ideal.absNorm f : ℝ)))‖ := by rw [hcoef]
    _ ≤ (X / Real.sqrt (Ideal.absNorm f : ℝ)) * (B * ((Ideal.absNorm f : ℝ) / X)) :=
        mul_le_mul_of_nonneg_left hTsum_bound (by positivity)
    _ = B * Real.sqrt (Ideal.absNorm f : ℝ) := by
        have hs : (Real.sqrt (Ideal.absNorm f : ℝ)) ^ 2 = (Ideal.absNorm f : ℝ) :=
          Real.sq_sqrt hq.le
        have hsne : Real.sqrt (Ideal.absNorm f : ℝ) ≠ 0 := by positivity
        field_simp
        nlinarith [hs]

end

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.ThetaDiagonalGramBound
section








namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem initial_theta_diagonal (F : Type) [Field F] [NumberField F] :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ M : ℝ, 1 ≤ M → ∀ v : Ideal (𝓞 F) → ℂ, (∀ I, ‖v I‖ ≤ 1) →
        ‖initialTheta F (fun I => v I * (starRingEnd ℂ) (v I)) M‖ ≤ D * M := by
  obtain ⟨C, hC, hcount⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound F
  refine ⟨(5 / 2) * C, mul_nonneg (by norm_num) (by linarith), ?_⟩
  intro M hM v hv
  have hX : (1 : ℝ) ≤ (5 / 2) * M := by linarith
  have hweight : ∀ t : ℝ, ‖((DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight t : ℂ))‖ ≤ 1 := by
    intro t
    have h : ‖((DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight t : ℂ))‖ = DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight t :=
      RCLike.norm_of_nonneg (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_nonneg t)
    rw [h]
    exact DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_le_one t
  have hterm : ∀ I : Ideal (𝓞 F),
      ‖((DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I : ℝ) / M) : ℂ)) *
        (v I * (starRingEnd ℂ) (v I))‖ ≤ 1 := by
    intro I
    have hv1 : ‖v I * (starRingEnd ℂ) (v I)‖ ≤ 1 := by
      rw [norm_mul, starRingEnd_apply, Complex.star_def, Complex.norm_conj]
      exact mul_le_one₀ (hv I) (norm_nonneg _) (hv I)
    rw [norm_mul]
    exact mul_le_one₀ (hweight _) (norm_nonneg _) hv1
  have h1 : ‖initialTheta F (fun I => v I * (starRingEnd ℂ) (v I)) M‖ ≤
      (((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).filter (fun I => I ≠ ⊥)).card : ℝ) := by
    rw [initialTheta]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ I ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).filter (fun I => I ≠ ⊥),
            ‖((DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I : ℝ) / M) : ℂ)) *
              (v I * (starRingEnd ℂ) (v I))‖
        ≤ ∑ _I ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).filter (fun I => I ≠ ⊥),
            (1 : ℝ) := Finset.sum_le_sum fun I _ => hterm I
      _ = (((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).filter (fun I => I ≠ ⊥)).card : ℝ) := by
          simp
  have h2 : (((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).filter (fun I => I ≠ ⊥)).card : ℝ) ≤
      (5 / 2) * C * M := by
    have hcast : (((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).filter
          (fun I => I ≠ ⊥)).card : ℝ) ≤
        ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc (((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).filter (fun I => I ≠ ⊥)).card : ℝ)
        ≤ ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).card : ℝ) := hcast
      _ ≤ C * ((5 / 2) * M) := hcount ((5 / 2) * M) hX
      _ = (5 / 2) * C * M := by ring
  linarith

theorem initialGram_diagonal_bound (F : Type) [Field F] [NumberField F] :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c),
        ∀ M : ℝ, 1 ≤ M → ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
          ‖initialGram F Q M b b‖ ≤ D * M := by
  obtain ⟨D, hD, hbound⟩ := initial_theta_diagonal F
  refine ⟨D, hD, ?_⟩
  intro c Q M hM b hb hbc
  exact hbound M hM (fun I => (Q.χ b) I)
    (fun I => DedekindZetaZeroFree.LargeSieve.quadraticFamily_norm_le_one Q hb hbc I)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.PrimitiveSmoothIdealSums
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem initial_primitive_smooth_sum
    (F : Type) [Field F] [NumberField F]
    (hTC : NumberField.IsTotallyComplex F)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ f : Ideal (𝓞 F), f ≠ ⊥ →
      ∀ η : DedekindZetaZeroFree.RayClassCharacter F f,
        η.IsPrimitive → ¬η.IsPrincipal →
        ∀ X : ℝ, 0 < X →
          ‖initialTheta F η X‖ ≤ A * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  obtain ⟨A, hA, hb⟩ := initial_primitive_sqrt_bound F hTC
  refine ⟨A, hA, fun f hf η hprim hnp X hX => ?_⟩
  have h := hb f hf η hprim hnp X hX
  have hN : (1 : ℝ) ≤ (Ideal.absNorm f : ℝ) := by
    have h0 : Ideal.absNorm f ≠ 0 := fun hz => hf (Ideal.absNorm_eq_zero_iff.mp hz)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  calc ‖initialTheta F η X‖
      ≤ A * Real.sqrt (Ideal.absNorm f : ℝ) := h
    _ ≤ A * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.ImprimitiveSmoothIdealSums
section









namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

noncomputable section

 def thetaWeight (F : Type*) [Field F] [NumberField F] (X : ℝ)
    (I : Ideal (𝓞 F)) : ℂ :=
  (DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight ((Ideal.absNorm I : ℝ) / X) : ℂ)

private lemma thetaWeight_eq_zero_of_gt {F : Type*} [Field F] [NumberField F]
    {X : ℝ} (hX : 0 < X) {I : Ideal (𝓞 F)}
    (hI : 5 / 2 * X < (Ideal.absNorm I : ℝ)) : thetaWeight F X I = 0 := by
  unfold thetaWeight
  rw [DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_eq_zero_of_ge (by rw [le_div_iff₀ hX]; linarith)]
  simp

private lemma thetaWeight_bot {F : Type*} [Field F] [NumberField F] (X : ℝ) :
    thetaWeight F X (⊥ : Ideal (𝓞 F)) = 0 := by
  unfold thetaWeight
  have hb : (Ideal.absNorm (⊥ : Ideal (𝓞 F)) : ℝ) = 0 := by
    simp [Ideal.absNorm_eq_zero_iff]
  rw [hb, zero_div, DedekindZetaZeroFree.LargeSieve.Vendor.annularWeight_eq_zero_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
  simp

private lemma support_theta_subset {F : Type*} [Field F] [NumberField F]
    (v : Ideal (𝓞 F) → ℂ) {X : ℝ} (hX : 0 < X) :
    Function.support (fun I : Ideal (𝓞 F) =>
        if I = ⊥ then 0 else thetaWeight F X I * v I) ⊆
      (↑(DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (5 / 2 * X)) : Set (Ideal (𝓞 F))) := by
  intro I hI
  rw [Finset.mem_coe, DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals]
  by_contra hcon
  push Not at hcon
  have hz : thetaWeight F X I = 0 := thetaWeight_eq_zero_of_gt hX hcon
  simp only [Function.mem_support, ne_eq] at hI
  exact hI (by by_cases h : I = ⊥ <;> simp [h, hz])

private lemma initialTheta_eq_finsum_all {F : Type*} [Field F] [NumberField F]
    (v : Ideal (𝓞 F) → ℂ) {X : ℝ} (hX : 0 < X) :
    initialTheta F v X =
      ∑ᶠ I : Ideal (𝓞 F), if I = ⊥ then 0 else thetaWeight F X I * v I := by
  rw [finsum_eq_finsetSum_of_support_subset _ (support_theta_subset v hX)]
  have : (∑ I ∈ DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (5 / 2 * X),
        (if I = ⊥ then 0 else thetaWeight F X I * v I)) =
      ∑ I ∈ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (5 / 2 * X)).filter (fun I => I ≠ ⊥),
        thetaWeight F X I * v I := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : I = ⊥ <;> simp [h]
  rw [this]
  rfl

private lemma thetaWeight_mul {F : Type*} [Field F] [NumberField F]
    (X : ℝ) (d J : Ideal (𝓞 F)) :
    thetaWeight F X (d * J) = thetaWeight F (X / (Ideal.absNorm d : ℝ)) J := by
  unfold thetaWeight
  rw [Ideal.absNorm.map_mul]
  push_cast
  congr 1
  rw [div_div_eq_mul_div]
  ring_nf

private lemma multiples_eq_scaled {F : Type*} [Field F] [NumberField F]
    (v : Ideal (𝓞 F) → ℂ) (hv : ∀ I J : Ideal (𝓞 F), v (I * J) = v I * v J)
    {X : ℝ} (hX : 0 < X) (d : Ideal (𝓞 F)) (hd : d ≠ ⊥) :
    (∑ᶠ I : Ideal (𝓞 F), if I ≠ ⊥ ∧ d ∣ I then thetaWeight F X I * v I else 0) =
      v d * (∑ᶠ J : Ideal (𝓞 F), if J = ⊥ then 0 else
        thetaWeight F (X / (Ideal.absNorm d : ℝ)) J * v J) := by
  have hmem : ∀ I : Ideal (𝓞 F),
      (I ∈ Set.range (fun J : Ideal (𝓞 F) => d * J)) ↔ d ∣ I := by
    intro I
    rw [Set.mem_range]
    exact ⟨fun ⟨J, hJ⟩ => ⟨J, hJ.symm⟩, fun ⟨J, hJ⟩ => ⟨J, hJ.symm⟩⟩
  have hcongr : (∑ᶠ I : Ideal (𝓞 F),
        if I ≠ ⊥ ∧ d ∣ I then thetaWeight F X I * v I else 0) =
      ∑ᶠ I ∈ Set.range (fun J : Ideal (𝓞 F) => d * J), thetaWeight F X I * v I := by
    rw [finsum_mem_def]
    refine finsum_congr fun I => ?_
    rw [Set.indicator_apply, hmem I]
    by_cases hI : I = ⊥
    · subst hI
      rw [thetaWeight_bot]
      simp
    · by_cases h : d ∣ I <;> simp [hI, h]
  rw [hcongr, finsum_mem_range (f := fun I => thetaWeight F X I * v I)
    (g := fun J : Ideal (𝓞 F) => d * J) (fun a b hab => mul_left_cancel₀ hd hab)]
  have hstep : (∑ᶠ J : Ideal (𝓞 F), thetaWeight F X (d * J) * v (d * J)) =
      ∑ᶠ J : Ideal (𝓞 F), v d * (if J = ⊥ then 0 else
        thetaWeight F (X / (Ideal.absNorm d : ℝ)) J * v J) := by
    refine finsum_congr fun J => ?_
    rw [thetaWeight_mul, hv]
    by_cases hJ : J = ⊥
    · subst hJ
      rw [thetaWeight_bot]
      simp
    · simp only [hJ, if_false]
      ring
  rw [hstep, mul_finsum]

private lemma one_le_absNorm_of_mem_idealDivisors {F : Type*} [Field F] [NumberField F]
    {m d : Ideal (𝓞 F)} (hd : d ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m) :
    (1 : ℝ) ≤ (Ideal.absNorm d : ℝ) := by
  have hne := DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors hd
  have h0 : Ideal.absNorm d ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0

private lemma moebius_norm_le_one {F : Type*} [Field F] [NumberField F]
    (d : Ideal (𝓞 F)) : ‖(UniqueFactorizationMonoid.moebius d : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree d
  · rw [h.moebius_eq]
    push_cast
    simp
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
    simp

theorem initial_imprimitive_smooth_sum
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ m : Ideal (𝓞 F), m ≠ ⊥ →
        ∀ η : DedekindZetaZeroFree.RayClassCharacter F m, ¬ η.IsPrincipal →
          ∀ X : ℝ, 0 < X →
            ‖initialTheta F η X‖ ≤ A * (Ideal.absNorm m : ℝ) ^ (1 / 2 + δ) := by
  obtain ⟨A0, hA0, hprim⟩ :=
    initial_primitive_smooth_sum F hF (δ / 2) (by linarith)
  obtain ⟨C, hC1, hdiv⟩ := DedekindZetaZeroFree.LargeSieve.ideal_divisor_count_le_rpow F (δ / 2) (by linarith)
  refine ⟨A0 * C, mul_nonneg hA0 (le_trans zero_le_one hC1), ?_⟩
  intro m hm η hnp X hX
  obtain ⟨f, hf, hfm, η0, hprim0, hind, hiff⟩ :=
    DedekindZetaZeroFree.LargeSieve.initial_ray_primitive_descent F m hm η
  have hnp0 : ¬ η0.IsPrincipal := fun h => hnp (hiff.mpr h)

  have hid : initialTheta F η X =
      ∑ d ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
        (η0 d * initialTheta F η0 (X / (Ideal.absNorm d : ℝ))) := by
    rw [initialTheta_eq_finsum_all (fun I => η I) hX]
    have hcongr : (∑ᶠ I : Ideal (𝓞 F),
          if I = ⊥ then 0 else thetaWeight F X I * η I) =
        ∑ᶠ I : Ideal (𝓞 F),
          if I ≠ ⊥ ∧ I ⊔ m = ⊤ then thetaWeight F X I * η0 I else 0 := by
      refine finsum_congr fun I => ?_
      by_cases hI : I = ⊥
      · simp [hI]
      · rw [hind I]
        by_cases hc : I ⊔ m = ⊤ <;> simp [hI, hc]
    rw [hcongr, DedekindZetaZeroFree.LargeSieve.PoissonCoprimeExact.coprimeFinsum_eq_moebiusMultiples
      (fun I => thetaWeight F X I * η0 I)
      ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (5 / 2 * X)).finite_toSet.subset
        (support_theta_subset (fun I => η0 I) hX)) m hm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : 0 < (Ideal.absNorm d : ℝ) := by
      have h1 := one_le_absNorm_of_mem_idealDivisors hd
      linarith
    rw [multiples_eq_scaled (fun I => η0 I) (fun I J => η0.map_mul' I J) hX d
      (DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors hd),
      ← initialTheta_eq_finsum_all (fun I => η0 I) (div_pos hX hdpos)]

  have hbound : ∀ d ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m,
      ‖(UniqueFactorizationMonoid.moebius d : ℂ) *
        (η0 d * initialTheta F η0 (X / (Ideal.absNorm d : ℝ)))‖ ≤
      A0 * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ / 2) := by
    intro d hd
    have hdpos : 0 < (Ideal.absNorm d : ℝ) := by
      have h1 := one_le_absNorm_of_mem_idealDivisors hd
      linarith
    have hXd : 0 < X / (Ideal.absNorm d : ℝ) := div_pos hX hdpos
    have hth := hprim f hf η0 hprim0 hnp0 (X / (Ideal.absNorm d : ℝ)) hXd
    rw [norm_mul, norm_mul]
    calc ‖(UniqueFactorizationMonoid.moebius d : ℂ)‖ *
            (‖η0 d‖ * ‖initialTheta F η0 (X / (Ideal.absNorm d : ℝ))‖)
        ≤ 1 * (1 * (A0 * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ / 2))) := by
          refine mul_le_mul (moebius_norm_le_one d)
            (mul_le_mul (DedekindZetaZeroFree.LargeSieve.RayOperations.norm_le_one η0 d) hth (norm_nonneg _) zero_le_one)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = A0 * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ / 2) := by ring
  have hNfm : (Ideal.absNorm f : ℝ) ≤ (Ideal.absNorm m : ℝ) := by
    have hm0 : Ideal.absNorm m ≠ 0 := fun h => hm (Ideal.absNorm_eq_zero_iff.mp h)
    have hdvd : Ideal.absNorm f ∣ Ideal.absNorm m :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hfm)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  have hm1 : (1 : ℝ) ≤ (Ideal.absNorm m : ℝ) := by
    have hm0 : Ideal.absNorm m ≠ 0 := fun h => hm (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  have hm0' : (0 : ℝ) < (Ideal.absNorm m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  calc ‖initialTheta F η X‖
      = ‖∑ d ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m, (UniqueFactorizationMonoid.moebius d : ℂ) *
          (η0 d * initialTheta F η0 (X / (Ideal.absNorm d : ℝ)))‖ := by rw [hid]
    _ ≤ ∑ d ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m,
          ‖(UniqueFactorizationMonoid.moebius d : ℂ) *
            (η0 d * initialTheta F η0 (X / (Ideal.absNorm d : ℝ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors m,
          A0 * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ / 2) :=
        Finset.sum_le_sum hbound
    _ = (DedekindZetaZeroFree.LargeSieve.idealDivisorCount m : ℝ) *
          (A0 * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ / 2)) := by
        rw [Finset.sum_const, DedekindZetaZeroFree.LargeSieve.idealDivisorCount, nsmul_eq_mul]
    _ ≤ (C * (Ideal.absNorm m : ℝ) ^ (δ / 2)) *
          (A0 * (Ideal.absNorm f : ℝ) ^ ((1 : ℝ) / 2 + δ / 2)) := by
        refine mul_le_mul_of_nonneg_right (hdiv m) ?_
        exact mul_nonneg hA0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (C * (Ideal.absNorm m : ℝ) ^ (δ / 2)) *
          (A0 * (Ideal.absNorm m : ℝ) ^ ((1 : ℝ) / 2 + δ / 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA0)
          (mul_nonneg (le_trans zero_le_one hC1) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hNfm (by linarith)
    _ = A0 * C * (Ideal.absNorm m : ℝ) ^ (1 / 2 + δ) := by
        have h1 : (Ideal.absNorm m : ℝ) ^ (δ / 2) *
              (Ideal.absNorm m : ℝ) ^ (1 / 2 + δ / 2) =
            (Ideal.absNorm m : ℝ) ^ (1 / 2 + δ) := by
          rw [← Real.rpow_add hm0']
          rw [show δ / 2 + (1 / 2 + δ / 2) = 1 / 2 + δ by ring]
        calc C * (Ideal.absNorm m : ℝ) ^ (δ / 2) *
              (A0 * (Ideal.absNorm m : ℝ) ^ (1 / 2 + δ / 2))
            = A0 * C * ((Ideal.absNorm m : ℝ) ^ (δ / 2) *
                (Ideal.absNorm m : ℝ) ^ (1 / 2 + δ / 2)) := by ring
          _ = A0 * C * (Ideal.absNorm m : ℝ) ^ (1 / 2 + δ) := by rw [h1]

end

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.MainTermBoundaryIdentity
section






section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.BoundaryDyadicRows
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
private lemma sc_top (c : Ideal (𝓞 F)) : sc c ⊤ = 1 := by
  have hf : UniqueFactorizationMonoid.normalizedFactors (⊤ : Ideal (𝓞 F)) = 0 := by
    simpa only [Ideal.one_eq_top] using (UniqueFactorizationMonoid.normalizedFactors_one (α := Ideal (𝓞 F)))
  simp [sc, primeToSquarefreeKernel, Sieve.squarefreeKernel, hf]
private lemma unit_eq (c m : Ideal (𝓞 F)) (K : ℝ) (hK : 1 ≤ K) :
    ReflectedSigma4.unitRows c m K = {⊤} := by
  ext a
  simp only [ReflectedSigma4.unitRows, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst a
    refine ⟨rfl, ?_, by simp, ?_⟩
    · simpa only [← Ideal.one_eq_top] using (squarefree_one : Squarefree (1 : Ideal (𝓞 F)))
    · simpa only [sc_top] using hK
private lemma clipped_succ (m : Ideal (𝓞 F)) (K : ℝ) (i : ℕ) :
    Sieve.clippedDyadicBlock F m K (i+1) = sigma4DyadicRows F m K ((2:ℝ)^i) := by
  ext a
  simp only [Sieve.clippedDyadicBlock, Sieve.idealDyadicBlock, sigma4DyadicRows,
    Finset.mem_inter, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1, ((Sieve.mem_idealAdmissibleFinset F m K a).mp h.2).2.2⟩
  · rintro ⟨ha, hnorm⟩
    obtain ⟨hsf, hcop, _, _⟩ := (Sieve.mem_paperShell F m _ a).mp ha
    exact ⟨ha, (Sieve.mem_idealAdmissibleFinset F m K a).mpr ⟨hsf,hcop,hnorm⟩⟩
private lemma clipped_zero (m : Ideal (𝓞 F)) (K : ℝ) (hK : 1 ≤ K) :
    Sieve.clippedDyadicBlock F m K 0 = {⊤} := by
  ext a
  simp only [Sieve.clippedDyadicBlock, Sieve.idealDyadicBlock, Finset.mem_inter,
    Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst a
    refine ⟨rfl, (Sieve.mem_idealAdmissibleFinset F m K ⊤).mpr ⟨?_, by simp, ?_⟩⟩
    · simpa only [← Ideal.one_eq_top] using (squarefree_one : Squarefree (1 : Ideal (𝓞 F)))
    · simpa using hK
set_option backward.isDefEq.respectTransparency false in
private lemma row_partition (c m : Ideal (𝓞 F)) (K : ℝ) (hK : 1 ≤ K)
    (f : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ ReflectedSigma4.unitRows c m K, f a) +
      (∑ B ∈ (Finset.range (Vendor.dyadicLength K)).image (fun i => (2:ℝ)^i),
        ∑ a ∈ sigma4DyadicRows F m K B, f a) =
      ∑ a ∈ Sieve.idealAdmissibleFinset F m K, f a := by
  rw [Finset.sum_image]
  · have hsum := (Finset.sum_biUnion
      (Sieve.pairwiseDisjoint_clippedDyadicBlock F m K hK) (f := f)).symm
    rw [Sieve.biUnion_clippedDyadicBlock F m K hK, Finset.sum_range_succ'] at hsum
    simpa only [clipped_succ, clipped_zero m K hK, unit_eq c m K hK, add_comm] using hsum
  · intro i hi j hj heq
    exact pow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) heq

lemma original_partition (C : Context Q) (hK : 1 ≤ C.K) (f : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ C.originalRows 1 true, f a) +
      (∑ B ∈ dyadicScales C, ∑ a ∈ C.originalRows B, f a) =
        ∑ a ∈ Sieve.idealAdmissibleFinset F (c*C.d) C.K, f a := by
  exact row_partition c (c*C.d) C.K hK f

lemma core_partition (C : Context Q) (hK : 1 ≤ C.K) (f : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ C.reflectedCoreRows 1 true, f a) +
      (∑ B ∈ dyadicScales C, ∑ a ∈ C.reflectedCoreRows B, f a) =
        ∑ a ∈ Sieve.idealAdmissibleFinset F c C.K, f a := by
  exact row_partition c c C.K hK f
private lemma sup_top_of_rel {x y : Ideal (𝓞 F)} (h : IsRelPrime x y) : x ⊔ y = ⊤ :=
  Ideal.isUnit_iff.mp (h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
private lemma rel_of_sup {x y : Ideal (𝓞 F)} (h : x ⊔ y = ⊤) : IsRelPrime x y := by
  intro z hz hz'
  apply Ideal.isUnit_iff.mpr
  apply top_unique
  rw [← h]
  exact sup_le (Ideal.dvd_iff_le.mp hz) (Ideal.dvd_iff_le.mp hz')
private lemma supported_core_rel (hc : c ≠ ⊥) {t r : Ideal (𝓞 F)}
    (ht : t ∈ squarefreeBadPool c) (hr : Squarefree r ∧ r ⊔ c = ⊤) :
    IsRelPrime t r := by
  obtain ⟨ht0, hts, htq⟩ := (mem_squarefreeBadPool hc).mp ht
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ht0).mpr
  intro p hpt hpr hp
  exact hp.not_isUnit ((rel_of_sup hr.2) hpr (htq p hp hpt))
private lemma core_row_spec (C : Context Q) (hK : 1 ≤ C.K) (B : ℝ) (unit : Bool)
    {r : Ideal (𝓞 F)} (hr : r ∈ C.reflectedCoreRows B unit) :
    Squarefree r ∧ r ⊔ c = ⊤ := by
  cases unit with
  | false => exact ((Sieve.mem_paperShell F c B r).mp (Finset.mem_filter.mp hr).1).1
      |> fun hsf => ⟨hsf, ((Sieve.mem_paperShell F c B r).mp (Finset.mem_filter.mp hr).1).2.1⟩
  | true =>
    change r ∈ ReflectedSigma4.unitRows c c C.K at hr
    rw [unit_eq c c C.K hK, Finset.mem_singleton] at hr
    subst r
    exact ⟨by simpa only [← Ideal.one_eq_top] using (squarefree_one : Squarefree (1 : Ideal (𝓞 F))), by simp⟩
private lemma indices_eq (C : Context Q) (hK : 1 ≤ C.K) (B : ℝ) (unit : Bool) :
    C.reflectedRowIndices B unit = squarefreeBadPool c ×ˢ C.reflectedCoreRows B unit := by
  apply Finset.filter_eq_self.mpr
  intro tr htr
  obtain ⟨ht,hr⟩ := Finset.mem_product.mp htr
  have hc : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
  have hrel := supported_core_rel hc ht (core_row_spec C hK B unit hr)
  have hs := (mem_squarefreeBadPool hc).mp ht
  exact ⟨sup_top_of_rel hrel, squarefree_mul_iff.mpr ⟨hrel, hs.2.1,
    (core_row_spec C hK B unit hr).1⟩, mul_ne_zero hs.1 (core_row_spec C hK B unit hr).1.ne_zero⟩
set_option backward.isDefEq.respectTransparency false in

lemma reflected_block_sum (C : Context Q) (hK : 1 ≤ C.K) (B : ℝ) (unit : Bool)
    (f : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ C.reflectedRows B unit, f a) =
      ∑ t ∈ squarefreeBadPool c, ∑ r ∈ C.reflectedCoreRows B unit, f (t*r) := by
  unfold Context.reflectedRows
  rw [indices_eq C hK B unit, Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro tr htr zs hzs heq
    obtain ⟨ht,hr⟩ := Finset.mem_product.mp htr
    obtain ⟨hz,hs⟩ := Finset.mem_product.mp hzs
    have hc : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
    have ht' := (mem_squarefreeBadPool hc).mp ht
    have hz' := (mem_squarefreeBadPool hc).mp hz
    have hr' := core_row_spec C hK B unit hr
    have hs' := core_row_spec C hK B unit hs
    have hne : tr.1 * tr.2 ≠ ⊥ := mul_ne_zero ht'.1 hr'.1.ne_zero
    have hu := bad_good_unique hc hne ht'.1 hr'.1.ne_zero rfl hr'.2 ht'.2.2
    have hv := bad_good_unique hc hne hz'.1 hs'.1.ne_zero heq hs'.2 hz'.2.2
    exact Prod.ext (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm)

lemma reflected_partition (C : Context Q) (hK : 1 ≤ C.K) (f : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ C.reflectedRows 1 true, f a) +
      (∑ B ∈ dyadicScales C, ∑ a ∈ C.reflectedRows B, f a) =
        ∑ t ∈ squarefreeBadPool c, ∑ r ∈ Sieve.idealAdmissibleFinset F c C.K, f (t*r) := by
  simp_rw [reflected_block_sum C hK]
  rw [Finset.sum_comm (s := dyadicScales C) (t := squarefreeBadPool c)]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t ht => core_partition C hK (fun r => f (t*r)))
end DedekindZetaZeroFree.LargeSieve.Bilinear.BoundaryDyadicRows

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators NNReal Function
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def character (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) : Ideal (𝓞 F) →* ℂ where
  toFun := C.primitive p hp
  map_one' := by simpa only [Ideal.one_eq_top] using (C.primitive p hp).map_top'
  map_mul' := (C.primitive p hp).map_mul'

def pairBlock (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) (B : ℝ) (unit : Bool := false) : ℂ :=
  (∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
    ∑ a ∈ C.reflectedRows B unit,
      C.primitive p hp a * C.kappa *
        (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
        (sigma4Rho (p.1 * p.2) : ℂ)) -
  (∑ a ∈ C.originalRows B unit,
    C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) * C.mass *
      (sigma4Rho ((c * C.d) * (p.1 * p.2)) : ℂ))

def pairScalar (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) : ℂ :=
  pairBlock C p hp 1 true + ∑ B ∈ dyadicScales C, pairBlock C p hp B

private theorem sqrt_prefactor (M e j a : ℝ)
    (hM : 0 < M) (he : 0 < e) (hj : 0 < j) (ha : 0 < a) :
    M / (e * Real.sqrt j) * Real.sqrt ((e*j/M)/a) =
      Real.sqrt M / Real.sqrt e / Real.sqrt a := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul he.le]
  have hsM := Real.sq_sqrt hM.le
  have hse := Real.sq_sqrt he.le
  have hsj := Real.sq_sqrt hj.le
  have hMa := Real.sqrt_pos.mpr hM
  have hea := Real.sqrt_pos.mpr he
  have hja := Real.sqrt_pos.mpr hj
  have haa := Real.sqrt_pos.mpr ha
  field_simp
  nlinarith

private theorem norm_pos {a : Ideal (𝓞 F)} (ha : a ≠ ⊥) : 0 < norm a := by
  unfold ExplicitTerms.norm
  exact_mod_cast Nat.pos_of_ne_zero (fun h => ha (Ideal.absNorm_eq_zero_iff.mp h))

private theorem prefactor_main (C : Context Q) (hM : 1 ≤ C.M)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (e a : Ideal (𝓞 F)) (he : e ≠ ⊥) (ha : a ≠ ⊥) :
    C.prefactor e p hp *
      (C.primitive p hp a * C.kappa *
        (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
        (sigma4Rho (p.1 * p.2) : ℂ)) =
    C.kappa * (Real.sqrt C.M : ℂ) * C.mass * (sigma4Rho (p.1 * p.2) : ℂ) *
      ((UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e /
        (Real.sqrt (norm e) : ℂ)) *
      (C.primitive p hp a / (Real.sqrt (norm a) : ℂ)) := by
  have huv0 := mul_ne_zero hp.hu0 hp.hv0
  have hs := sqrt_prefactor C.M (norm e) (norm (p.1 * p.2)) (norm a)
    (by linarith) (norm_pos he) (norm_pos huv0) (norm_pos ha)
  have hs' : (C.M : ℂ) / ((norm e : ℂ) * (Real.sqrt (norm (p.1 * p.2)) : ℂ)) *
      (Real.sqrt (C.dualScale e p / norm a) : ℂ) =
      (Real.sqrt C.M : ℂ) / (Real.sqrt (norm e) : ℂ) / (Real.sqrt (norm a) : ℂ) := by
    exact_mod_cast hs
  unfold Context.prefactor
  calc
    _ = ((UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e) *
      (C.primitive p hp a * C.kappa * C.mass * (sigma4Rho (p.1 * p.2) : ℂ)) *
      ((C.M : ℂ) / ((norm e : ℂ) * (Real.sqrt (norm (p.1 * p.2)) : ℂ)) *
        (Real.sqrt (C.dualScale e p / norm a) : ℂ)) := by ring
    _ = _ := by rw [hs']; ring

private theorem pairScalar_partition (C : Context Q) (hK : 1 ≤ C.K)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    pairScalar C p hp =
    (∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ t ∈ squarefreeBadPool c, ∑ r ∈ Sieve.idealAdmissibleFinset F c C.K,
        C.primitive p hp (t*r) * C.kappa *
          (Real.sqrt (C.dualScale e p / norm (t*r)) : ℂ) * C.mass *
          (sigma4Rho (p.1 * p.2) : ℂ)) -
    (∑ a ∈ (Sieve.idealAdmissibleFinset F (c * C.d) C.K),
      C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) * C.mass *
        (sigma4Rho ((c * C.d) * (p.1 * p.2)) : ℂ)) := by
  unfold pairScalar pairBlock
  rw [Finset.sum_sub_distrib]
  have hswap := Finset.sum_comm (s := dyadicScales C) (t := C.mobiusDivisors)
    (f := fun B e => C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B,
        C.primitive p hp a * C.kappa *
          (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
          (sigma4Rho (p.1 * p.2) : ℂ))
  rw [hswap]
  rw [show ∀ A B D E : ℂ, (A-B)+(D-E) = (A+D)-(B+E) by intros; ring]
  rw [← Finset.sum_add_distrib]
  have hleft : ∀ e, C.prefactor e p hp *
      (∑ a ∈ C.reflectedRows 1 true,
        C.primitive p hp a * C.kappa *
          (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
          (sigma4Rho (p.1 * p.2) : ℂ)) +
      (∑ B ∈ dyadicScales C, C.prefactor e p hp *
        ∑ a ∈ C.reflectedRows B,
          C.primitive p hp a * C.kappa *
            (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
            (sigma4Rho (p.1 * p.2) : ℂ)) =
      C.prefactor e p hp *
      (∑ t ∈ squarefreeBadPool c, ∑ r ∈ Sieve.idealAdmissibleFinset F c C.K,
        C.primitive p hp (t*r) * C.kappa *
          (Real.sqrt (C.dualScale e p / norm (t*r)) : ℂ) * C.mass *
          (sigma4Rho (p.1 * p.2) : ℂ)) := by
    intro e
    rw [← Finset.mul_sum, ← mul_add, BoundaryDyadicRows.reflected_partition C hK]
  simp_rw [hleft]
  rw [BoundaryDyadicRows.original_partition C hK]

private theorem pairScalar_normalized (C : Context Q) (hM : 1 ≤ C.M) (hK : 1 ≤ C.K)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    pairScalar C p hp = C.kappa * (Real.sqrt C.M : ℂ) * C.mass *
      ((sigma4Rho (p.1 * p.2) : ℂ) *
        (∑ e ∈ C.mobiusDivisors,
          (UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e /
            (Real.sqrt (norm e) : ℂ)) *
        (∑ t ∈ squarefreeBadPool c, ∑ r ∈ Sieve.idealAdmissibleFinset F c C.K,
          C.primitive p hp (t*r) / (Real.sqrt (norm (t*r)) : ℂ)) -
      (sigma4Rho ((c*C.d)*(p.1*p.2)) : ℂ) *
        (∑ a ∈ (Sieve.idealAdmissibleFinset F (c * C.d) C.K), C.primitive p hp a / (Real.sqrt (norm a) : ℂ))) := by
  rw [pairScalar_partition C hK p hp]
  have hmain : ∀ e ∈ C.mobiusDivisors, ∀ t ∈ squarefreeBadPool c,
      ∀ r ∈ Sieve.idealAdmissibleFinset F c C.K,
      C.prefactor e p hp *
      (C.primitive p hp (t*r) * C.kappa *
        (Real.sqrt (C.dualScale e p / norm (t*r)) : ℂ) * C.mass *
        (sigma4Rho (p.1 * p.2) : ℂ)) =
      C.kappa * (Real.sqrt C.M : ℂ) * C.mass * (sigma4Rho (p.1 * p.2) : ℂ) *
        ((UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e /
          (Real.sqrt (norm e) : ℂ)) *
        (C.primitive p hp (t*r) / (Real.sqrt (norm (t*r)) : ℂ)) := by
    intro e he t ht r hr
    have hc0 : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
    exact prefactor_main C hM p hp e (t*r) (ne_bot_of_mem_idealDivisors he)
      (mul_ne_zero ((mem_squarefreeBadPool hc0).mp ht).1
        ((Sieve.mem_idealAdmissibleFinset F c C.K r).mp hr).1.ne_zero)
  have horig : ∀ a ∈ (Sieve.idealAdmissibleFinset F (c * C.d) C.K),
      C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) * C.mass *
        (sigma4Rho ((c * C.d) * (p.1 * p.2)) : ℂ) =
      C.kappa * (Real.sqrt C.M : ℂ) * C.mass *
        (sigma4Rho ((c * C.d) * (p.1 * p.2)) : ℂ) *
        (C.primitive p hp a / (Real.sqrt (norm a) : ℂ)) := by
    intro a ha
    rw [Real.sqrt_div (by linarith : 0 ≤ C.M), Complex.ofReal_div]
    ring
  have href : (∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ t ∈ squarefreeBadPool c, ∑ r ∈ Sieve.idealAdmissibleFinset F c C.K,
        C.primitive p hp (t*r) * C.kappa *
          (Real.sqrt (C.dualScale e p / norm (t*r)) : ℂ) * C.mass *
          (sigma4Rho (p.1 * p.2) : ℂ)) =
      C.kappa * (Real.sqrt C.M : ℂ) * C.mass * (sigma4Rho (p.1 * p.2) : ℂ) *
        (∑ e ∈ C.mobiusDivisors,
          (UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e /
            (Real.sqrt (norm e) : ℂ)) *
        (∑ t ∈ squarefreeBadPool c, ∑ r ∈ Sieve.idealAdmissibleFinset F c C.K,
          C.primitive p hp (t*r) / (Real.sqrt (norm (t*r)) : ℂ)) := by
    rw [Finset.mul_sum (s := C.mobiusDivisors), Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl
      (fun t ht => Finset.sum_congr rfl (fun r hr => hmain e he t ht r hr)))
  rw [href, Finset.sum_congr rfl horig]
  rw [← Finset.mul_sum]
  ring

private theorem supported_normalized_factor (C : Context Q)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    (∑ t ∈ squarefreeBadPool c, ∑ r ∈ Sieve.idealAdmissibleFinset F c C.K,
      C.primitive p hp (t*r) / (Real.sqrt (norm (t*r)) : ℂ)) =
    (∑ t ∈ squarefreeBadPool c,
      C.primitive p hp t / (Real.sqrt (norm t) : ℂ)) *
    (∑ r ∈ Sieve.idealAdmissibleFinset F c C.K,
      C.primitive p hp r / (Real.sqrt (norm r) : ℂ)) := by
  have hn : ∀ a : Ideal (𝓞 F), ((Sieve.MainBoundary.idealSize F) a : ℝ) = norm a := by
    intro a
    simp [Sieve.MainBoundary.idealSize, ExplicitTerms.norm]
  have hmul : ∀ a b : Ideal (𝓞 F),
      C.primitive p hp (a*b) / (Real.sqrt (norm (a*b)) : ℂ) =
      (C.primitive p hp a / (Real.sqrt (norm a) : ℂ)) *
      (C.primitive p hp b / (Real.sqrt (norm b) : ℂ)) := by
    intro a b
    have h := Vendor.CutoffDifference.SplitData.normalizedValue_mul
      (Sieve.MainBoundary.idealSize F) (character C p hp) a b
    change (character C p hp) (a*b) / (Real.sqrt (norm (a*b)) : ℂ) =
      ((character C p hp) a / (Real.sqrt (norm a) : ℂ)) *
      ((character C p hp) b / (Real.sqrt (norm b) : ℂ))
    simpa only [Vendor.CutoffDifference.SplitData.normalizedValue, hn] using h
  simp_rw [hmul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun t ht => (Finset.mul_sum _ _ _).symm)

private theorem idealRadical_eq_ufmRadical (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) :
    Ideal.radical q = UniqueFactorizationMonoid.radical q := by
  have hset : ({J : Ideal (𝓞 F) | q ≤ J ∧ J.IsPrime} : Set (Ideal (𝓞 F))) =
      ↑(UniqueFactorizationMonoid.primeFactors q) := by
    ext J
    rw [Set.mem_setOf_eq, Finset.mem_coe, UniqueFactorizationMonoid.primeFactors,
      Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hq]
    tauto
  have hsInf : sInf (↑(UniqueFactorizationMonoid.primeFactors q) : Set (Ideal (𝓞 F))) =
      ⨅ p ∈ UniqueFactorizationMonoid.primeFactors q, p := by
    refine le_antisymm ?_ ?_
    · exact le_iInf fun p => le_iInf fun hp => sInf_le (Finset.mem_coe.mpr hp)
    · exact le_sInf fun J hJ => iInf_le_of_le J (iInf_le _ (Finset.mem_coe.mp hJ))
  have hpair : ((UniqueFactorizationMonoid.primeFactors q : Finset (Ideal (𝓞 F))) :
      Set (Ideal (𝓞 F))).Pairwise (IsCoprime on id) := by
    intro p hp r hr hpr
    show IsCoprime p r
    rw [Finset.mem_coe, UniqueFactorizationMonoid.primeFactors, Multiset.mem_toFinset] at hp hr
    obtain ⟨hpp, hpq⟩ := (Ideal.mem_normalizedFactors_iff hq).mp hp
    obtain ⟨hrp, hrq⟩ := (Ideal.mem_normalizedFactors_iff hq).mp hr
    have hpbot : p ≠ ⊥ := fun h => hq (le_bot_iff.mp (h ▸ hpq))
    have hrbot : r ≠ ⊥ := fun h => hq (le_bot_iff.mp (h ▸ hrq))
    haveI := Ideal.IsPrime.isMaximal hpp hpbot
    haveI := Ideal.IsPrime.isMaximal hrp hrbot
    exact Ideal.isCoprime_of_isMaximal hpr
  rw [Ideal.radical_eq_sInf, hset, hsInf, UniqueFactorizationMonoid.radical,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := UniqueFactorizationMonoid.primeFactors q) (J := id) hpair]
  rfl

private theorem primeFactors_ufmRadical (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) :
    UniqueFactorizationMonoid.primeFactors (UniqueFactorizationMonoid.radical q) =
      UniqueFactorizationMonoid.primeFactors q := by
  have hR0 : UniqueFactorizationMonoid.radical q ≠ ⊥ :=
    UniqueFactorizationMonoid.radical_ne_zero
  have hEq : Ideal.radical q = UniqueFactorizationMonoid.radical q :=
    idealRadical_eq_ufmRadical q hq
  ext J
  rw [UniqueFactorizationMonoid.primeFactors, Multiset.mem_toFinset,
    Ideal.mem_normalizedFactors_iff hR0, UniqueFactorizationMonoid.primeFactors,
    Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hq]
  constructor
  · rintro ⟨hp, hle⟩
    exact ⟨hp, (hEq ▸ Ideal.le_radical).trans hle⟩
  · rintro ⟨hp, hle⟩
    exact ⟨hp, hEq ▸ (Ideal.IsPrime.radical_le_iff hp).mpr hle⟩

private theorem pool_eq_divisors (c : Ideal (𝓞 F)) (hc0 : c ≠ ⊥) :
    squarefreeBadPool c = idealDivisors c.radical := by
  rw [idealRadical_eq_ufmRadical c hc0]
  have hr0 : UniqueFactorizationMonoid.radical c ≠ ⊥ :=
    UniqueFactorizationMonoid.radical_ne_zero
  have hsf := UniqueFactorizationMonoid.squarefree_radical (a := c)
  have hd := Vendor.CutoffDifference.squarefree_divisor_dictionary
    (UniqueFactorizationMonoid.radical c) hr0 hsf
  have hdiv : idealDivisors (UniqueFactorizationMonoid.radical c) =
      Vendor.CutoffDifference.divisors (UniqueFactorizationMonoid.radical c) := by
    ext e
    rw [mem_idealDivisors hr0]
    exact (hd.2.2.2.2.2 e).symm
  rw [hdiv]
  change squarefreeBadPool c = Vendor.CutoffDifference.SplitData.divisors
    (UniqueFactorizationMonoid.radical c)
  rw [hd.2.2.1, UniqueFactorizationMonoid.factors_eq_normalizedFactors]
  change squarefreeBadPool c =
    (UniqueFactorizationMonoid.primeFactors (UniqueFactorizationMonoid.radical c)).powerset.image
      (fun S => ∏ p ∈ S, p)
  rw [primeFactors_ufmRadical c hc0]
  rfl

theorem pair_scalar_uncollected (C : Context Q) (hM : 1 ≤ C.M) (hK : 1 ≤ C.K)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    pairScalar C p hp = C.kappa * (Real.sqrt C.M : ℂ) * C.mass *
      ((sigma4Rho (p.1 * p.2) : ℂ) *
        (∑ e ∈ idealDivisors (c * C.d).radical,
          (UniqueFactorizationMonoid.moebius e : ℂ) * (character C p hp) e /
            (Real.sqrt (norm e) : ℂ)) *
        (∑ t ∈ idealDivisors c.radical,
          (character C p hp) t / (Real.sqrt (norm t) : ℂ)) *
        (∑ a ∈ Sieve.idealAdmissibleFinset F c C.K,
          (character C p hp) a / (Real.sqrt (norm a) : ℂ)) -
       (sigma4Rho ((c * C.d) * (p.1 * p.2)) : ℂ) *
        (∑ a ∈ Sieve.idealAdmissibleFinset F (c * C.d) C.K,
          (character C p hp) a / (Real.sqrt (norm a) : ℂ))) := by
  rw [pairScalar_normalized C hM hK p hp, supported_normalized_factor C p hp]
  have hc0 : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
  rw [pool_eq_divisors c hc0]
  simp only [Context.mobiusDivisors, character, MonoidHom.coe_mk, OneHom.coe_mk]
  ring
end DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators NNReal Function

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

namespace MainBoundary

def character (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) : Ideal (𝓞 F) →* ℂ where
  toFun := C.primitive p hp
  map_one' := by simpa only [Ideal.one_eq_top] using (C.primitive p hp).map_top'
  map_mul' := (C.primitive p hp).map_mul'

def base (C : Context Q) : Finset (Ideal (𝓞 F)) :=
  Sieve.idealAdmissibleFinset F (c * C.d) C.K

def beta (C : Context Q) (b : Ideal (𝓞 F)) : ℤ :=
  Vendor.CutoffDifference.boundaryCoefficient (Sieve.MainBoundary.idealSize F)
    C.K (base C) C.d b

def boundary (C : Context Q) : Finset (Ideal (𝓞 F)) :=
  Vendor.CutoffDifference.boundaryElements (base C) C.d

def pairBlock (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) (B : ℝ) (unit : Bool := false) : ℂ :=
  (∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
    ∑ a ∈ C.reflectedRows B unit,
      C.primitive p hp a * C.kappa *
        (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
        (sigma4Rho (p.1 * p.2) : ℂ)) -
  (∑ a ∈ C.originalRows B unit,
    C.primitive p hp a * C.kappa * (Real.sqrt (C.M / norm a) : ℂ) * C.mass *
      (sigma4Rho ((c * C.d) * (p.1 * p.2)) : ℂ))

def pairScalar (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (hp : C.ValidPair p) : ℂ :=
  pairBlock C p hp 1 true + ∑ B ∈ dyadicScales C, pairBlock C p hp B

def mainDifference (C : Context Q) : ℂ :=
  (T C 1 true - Tprime C 1 true) +
    ∑ B ∈ dyadicScales C, (T C B - Tprime C B)

private theorem isRelPrime_of_sup_eq_top' {x y : Ideal (𝓞 F)} (h : x ⊔ y = ⊤) :
    IsRelPrime x y := by
  intro z hzx hzy
  rw [Ideal.isUnit_iff]
  exact le_antisymm le_top
    (h ▸ sup_le (Ideal.dvd_iff_le.mp hzx) (Ideal.dvd_iff_le.mp hzy))

private theorem one_lt_idealSize_prime (p : Ideal (𝓞 F)) (hp : Prime p) :
    1 < ((Sieve.MainBoundary.idealSize F) p : ℝ) := by
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm p ≠ 1 :=
    fun h => hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  have h2 : 1 < Ideal.absNorm p := by omega
  have h2' : (1 : ℝ) < (Ideal.absNorm p : ℝ) := by exact_mod_cast h2
  simpa [Sieve.MainBoundary.idealSize] using h2'

private theorem base_squarefree_isRelPrime (C : Context Q) :
    ∀ h ∈ base C, Squarefree h ∧ IsRelPrime h C.d := by
  intro h hh
  have hh' := (Sieve.mem_idealAdmissibleFinset F (c * C.d) C.K h).mp hh
  refine ⟨hh'.1, ?_⟩
  intro z hzh hzd
  have hzcd : z ∣ c * C.d := dvd_mul_of_dvd_right hzd c
  have hz : z ∣ h ⊔ (c * C.d) := by
    rw [← Ideal.gcd_eq_sup]; exact dvd_gcd hzh hzcd
  rw [hh'.2.1] at hz
  exact Ideal.isUnit_iff.mpr (le_antisymm le_top (Ideal.dvd_iff_le.mp hz))

private theorem sup_c_eq_top_of_beta_ne_zero (C : Context Q)
    (b : Ideal (𝓞 F)) (hb : beta C b ≠ 0) : b ⊔ c = ⊤ := by
  have hex : ∃ h ∈ base C, ∃ d ∈ Vendor.CutoffDifference.divisors C.d,
      ∃ e ∈ Vendor.CutoffDifference.divisors C.d, h * d * e = b := by
    by_contra hnone
    apply hb
    unfold beta Vendor.CutoffDifference.boundaryCoefficient
    apply Finset.sum_eq_zero
    intro h hh
    apply Finset.sum_eq_zero
    intro d hd
    apply Finset.sum_eq_zero
    intro e he
    exact if_neg (fun heq => hnone ⟨h, hh, d, hd, e, he, heq⟩)
  obtain ⟨h, hh, d, hd, e, he, rfl⟩ := hex
  have hhd : h ⊔ (c * C.d) = ⊤ :=
    (Sieve.mem_idealAdmissibleFinset F (c * C.d) C.K h).mp hh |>.2.1
  have hdvd : ∀ x ∈ Vendor.CutoffDifference.divisors C.d, x ∣ C.d := by
    intro x hx
    exact ((Vendor.CutoffDifference.squarefree_divisor_dictionary C.d C.hd0 C.hd).2.2.2.2.2 x).mp hx
  have hrel_h : IsRelPrime h c :=
    (IsRelPrime.of_dvd_right (isRelPrime_of_sup_eq_top' hhd) (dvd_mul_right c C.d))
  have hrel_d : IsRelPrime d c :=
    IsRelPrime.of_dvd_left (isRelPrime_of_sup_eq_top' C.hdc) (hdvd d hd)
  have hrel_e : IsRelPrime e c :=
    IsRelPrime.of_dvd_left (isRelPrime_of_sup_eq_top' C.hdc) (hdvd e he)
  have hrel : IsRelPrime (h * d * e) c :=
    (hrel_h.mul_left hrel_d).mul_left hrel_e
  exact Ideal.isUnit_iff.mp (hrel (Ideal.dvd_iff_le.mpr le_sup_left)
    (Ideal.dvd_iff_le.mpr le_sup_right))

open UniqueFactorizationMonoid

private lemma ideal_radical_eq (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) :
    q.radical = UniqueFactorizationMonoid.radical q := by
  let r := UniqueFactorizationMonoid.radical q
  have hr : r ≠ ⊥ := radical_ne_zero
  have hsf : Squarefree r := squarefree_radical
  obtain ⟨hp, hprod, _, _, _, _⟩ := Vendor.CutoffDifference.squarefree_divisor_dictionary r hr hsf
  let P := (factors r).toFinset
  have heq : P.inf (fun p => p) = r := by
    have h := IsDedekindDomain.inf_pow_eq_prod_of_prime P (fun p => p) (fun _ => 1)
      hp (by intro i hi j hj hij; exact hij)
    calc
      P.inf (fun p => p) = ∏ p ∈ P, p := by simpa only [pow_one] using h
      _ = r := hprod
  have hgen : ∀ S : Finset (Ideal (𝓞 F)), (∀ p ∈ S, Prime p) →
      (S.inf (fun p => p)).IsRadical := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Ideal.IsRadical]
    | insert p S hnot ih =>
      intro hpr
      rw [Finset.inf_insert]
      apply Ideal.IsRadical.inf
      · exact (Ideal.isPrime_of_prime (hpr p (by simp))).isRadical
      · exact ih (by intro t ht; exact hpr t (by simp [ht]))
  have hR : r.IsRadical := heq ▸ hgen P hp
  apply le_antisymm
  · exact (hR.radical_le_iff).mpr (Ideal.dvd_iff_le.mp radical_dvd_self)
  · obtain ⟨n, hn⟩ := exists_dvd_radical_self_pow hq
    have hle : r ^ n ≤ q := Ideal.dvd_iff_le.mp hn
    have : r ≤ (r ^ n).radical := by
      intro x hx
      exact ⟨n, Ideal.pow_mem_pow hx n⟩
    exact this.trans (Ideal.radical_mono hle)
private lemma nv_prod (n : Ideal (𝓞 F) →* ℝ≥0) (χ : Ideal (𝓞 F) →* ℂ)
    (S : Finset (Ideal (𝓞 F))) :
    Vendor.CutoffDifference.SplitData.normalizedValue n χ (∏ p ∈ S, p) =
      ∏ p ∈ S, Vendor.CutoffDifference.SplitData.normalizedValue n χ p := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Vendor.CutoffDifference.SplitData.normalizedValue,
      map_one, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, div_one]
  | insert a S ha ih =>
      rw [Finset.prod_insert ha, Vendor.CutoffDifference.SplitData.normalizedValue_mul,
        ih, Finset.prod_insert ha]

set_option backward.isDefEq.respectTransparency false in

theorem double_divisor_local_product (q : Ideal (𝓞 F)) (hq : q ≠ ⊥)
    (χ : Ideal (𝓞 F) →* ℂ) :
    (∑ r ∈ idealDivisors q.radical,
      χ r / (Real.sqrt (norm r) : ℂ)) *
    (∑ e ∈ idealDivisors q.radical,
      (UniqueFactorizationMonoid.moebius e : ℂ) * χ e /
        (Real.sqrt (norm e) : ℂ)) =
    ∏ l ∈ (UniqueFactorizationMonoid.normalizedFactors q).toFinset,
      (1 - χ l ^ 2 / (norm l : ℂ)) := by
  classical
  rw [ideal_radical_eq q hq]
  let r := UniqueFactorizationMonoid.radical q
  have hr : r ≠ ⊥ := radical_ne_zero
  obtain ⟨hp, hprod, hd, hi, hmu, hmem⟩ :=
    Vendor.CutoffDifference.squarefree_divisor_dictionary r hr squarefree_radical
  let P := (factors r).toFinset
  let n := Sieve.MainBoundary.idealSize F
  let v := Vendor.CutoffDifference.SplitData.normalizedValue n χ
  have hdiv : idealDivisors r = Vendor.CutoffDifference.SplitData.divisors r := by
    ext d
    rw [mem_idealDivisors hr, hmem]
  have hsum1 : (∑ d ∈ idealDivisors r, v d) = ∏ p ∈ P, (1 + v p) := by
    rw [hdiv, hd, Finset.sum_image hi, Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S hS
    exact nv_prod n χ S
  have hsum2 : (∑ d ∈ idealDivisors r, (moebius d : ℂ) * v d) =
      ∏ p ∈ P, (1 - v p) := by
    rw [hdiv, hd, Finset.sum_image hi]
    rw [show (∏ p ∈ P, (1 - v p)) = ∏ p ∈ P, (1 + (-v p)) by
      apply Finset.prod_congr rfl; intro p hp; ring]
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S hS
    rw [hmu S hS, show v (∏ p ∈ S, p) = ∏ p ∈ S, v p from nv_prod n χ S,
      Finset.prod_neg]
    push_cast
    rfl
  change (∑ d ∈ idealDivisors r, v d) *
    (∑ d ∈ idealDivisors r, (moebius d : ℂ) * χ d / (Real.sqrt (norm d) : ℂ)) = _
  simp_rw [mul_div_assoc]
  change (∑ d ∈ idealDivisors r, v d) *
    (∑ d ∈ idealDivisors r, (moebius d : ℂ) * v d) = _
  rw [hsum1, hsum2, ← Finset.prod_mul_distrib]
  have hP : P = (normalizedFactors q).toFinset := by
    change (factors (UniqueFactorizationMonoid.radical q)).toFinset = _
    rw [factors_eq_normalizedFactors]
    exact primeFactors_radical
  rw [hP]
  apply Finset.prod_congr rfl
  intro l hl
  have hs : (Real.sqrt (norm l) : ℂ) ^ 2 = (norm l : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt]
    unfold norm
    positivity
  change (1 + χ l / (Real.sqrt (norm l) : ℂ)) *
    (1 - χ l / (Real.sqrt (norm l) : ℂ)) = _
  rw [show (1 + χ l / (Real.sqrt (norm l) : ℂ)) *
      (1 - χ l / (Real.sqrt (norm l) : ℂ)) =
      1 - (χ l / (Real.sqrt (norm l) : ℂ)) ^ 2 by ring, div_pow, hs]

theorem fixed_prime_product (C : Context Q)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    (∑ r ∈ idealDivisors c.radical,
      C.primitive p hp r / (Real.sqrt (norm r) : ℂ)) *
    (∑ e ∈ idealDivisors c.radical,
      (UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e /
        (Real.sqrt (norm e) : ℂ)) = (sigma4Rho c : ℂ) := by
  have hc0 : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
  have hprod := double_divisor_local_product c hc0 (character C p hp)
  change (∑ r ∈ idealDivisors c.radical,
      (character C p hp) r / (Real.sqrt (norm r) : ℂ)) *
    (∑ e ∈ idealDivisors c.radical,
      (moebius e : ℂ) * (character C p hp) e / (Real.sqrt (norm e) : ℂ)) = _
  rw [hprod]
  unfold sigma4Rho badPrimes
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro l hl
  have hlp : Prime l := prime_of_normalized_factor l (Multiset.mem_toFinset.mp hl)
  have hlc : l ∣ c := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hl)
  have hrel : IsRelPrime l (p.1 * p.2) :=
    ((isRelPrime_of_sup_eq_top' hp.huc).symm.of_dvd_left hlc).mul_right
      ((isRelPrime_of_sup_eq_top' hp.hvc).symm.of_dvd_left hlc)
  have hsup : l ⊔ (p.1 * p.2) = ⊤ := Ideal.isUnit_iff.mp
    (hrel (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
  have hchi : (character C p hp) l ^ 2 = 1 :=
    (primitiveProductQuadratic Q hp.hu0 hp.hv0 hp.hu hp.hv hp.huc hp.hvc hp.huv
      hp.hquotientClass (C.primitive p hp) (C.primitive_spec p hp).2.1).2 l hlp.ne_zero hsup
  rw [hchi]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, norm]

theorem pair_scalar_boundary (C : Context Q)
    (hM : 1 ≤ C.M) (hK : 1 ≤ C.K)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    pairScalar C p hp =
      C.kappa * (Real.sqrt C.M : ℂ) * (sigma4Rho (c * p.1 * p.2) : ℂ) * C.mass *
        ∑ b ∈ boundary C,
          (beta C b : ℂ) * C.primitive p hp b / (Real.sqrt (norm b) : ℂ) := by
  have hχ : ∀ l : Ideal (𝓞 F), Prime l → l ∣ C.d →
      (character C p hp) l ^ 2 = 1 := by
    intro l hl hld
    have hsup : l ⊔ (p.1 * p.2) = ⊤ := Ideal.isUnit_iff.mp
      (((isRelPrime_of_sup_eq_top' hp.hduv).of_dvd_left hld)
        (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
    exact (primitiveProductQuadratic Q hp.hu0 hp.hv0 hp.hu hp.hv hp.huc hp.hvc hp.huv
      hp.hquotientClass (C.primitive p hp) (C.primitive_spec p hp).2.1).2 l hl.ne_zero hsup
  have hc0 : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
  have hjcd : (p.1 * p.2) ⊔ (c * C.d) = ⊤ := by
    have hrelc := (isRelPrime_of_sup_eq_top' hp.huc).mul_left (isRelPrime_of_sup_eq_top' hp.hvc)
    have hreld := (isRelPrime_of_sup_eq_top' hp.hduv).symm
    have hrel := hrelc.mul_right hreld
    exact Ideal.isUnit_iff.mp (hrel (Ideal.dvd_iff_le.mpr le_sup_left)
      (Ideal.dvd_iff_le.mpr le_sup_right))
  have hfinite := DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary.uncollected_boundary
    c C.d (p.1 * p.2) hc0 C.hd0 (mul_ne_zero hp.hu0 hp.hv0) C.hd C.hdc hjcd
    (character C p hp) hχ (fixed_prime_product C p hp) C.K (by linarith)
  change DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary.pairScalar C p hp = _
  rw [DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary.pair_scalar_uncollected C hM hK p hp]
  change C.kappa * (Real.sqrt C.M : ℂ) * C.mass * _ = _
  change _ = (sigma4Rho (c * (p.1 * p.2)) : ℂ) *
    ∑ b ∈ boundary C, (beta C b : ℂ) * C.primitive p hp b /
      (Real.sqrt (norm b) : ℂ) at hfinite
  simp only [DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary.character, character] at hfinite ⊢
  rw [hfinite]
  simp only [← mul_assoc]
  ring

private theorem sup_mul_eq_top {a u v : Ideal (𝓞 F)}
    (hu : a ⊔ u = ⊤) (hv : a ⊔ v = ⊤) : a ⊔ (u * v) = ⊤ := by
  rw [Ideal.sup_mul_eq_of_coprime_left hu, hv]

private theorem primitive_eq_pair_on_core (C : Context Q)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p)
    (a : Ideal (𝓞 F)) (hac : a ⊔ c = ⊤) :
    character C p hp a = Sieve.MainBoundary.pairCharacter Q p.1 p.2 a := by
  change C.primitive p hp a = (Q.χ p.1) a * star ((Q.χ p.2) a)
  by_cases ha0 : a = ⊥
  · subst a
    simp [RayOperations.map_bot]
  have hupper : ∀ u, Squarefree u → u ⊔ c = ⊤ →
      a ⊔ u = ⊤ → a ⊔ Q.cond u = ⊤ := by
    intro u hu huc hau
    have h : Q.cond u ∣ u * c := by
      simpa only [C.core] using C.D.all_conductor_dvd u hu huc
    exact top_unique ((sup_mul_eq_top hau hac).symm.trans_le
      (sup_le_sup_left (Ideal.dvd_iff_le.mp h) a))
  have hlower : ∀ u, Squarefree u → u ⊔ c = ⊤ →
      a ⊔ u ≠ ⊤ → a ⊔ Q.cond u ≠ ⊤ := by
    intro u hu huc hau hcond
    have h : u ∣ Q.cond u := C.D.index_dvd_conductor u hu (by simpa [C.core] using huc)
    exact hau (top_unique (hcond.symm.trans_le
      (sup_le_sup_left (Ideal.dvd_iff_le.mp h) a)))
  by_cases hauv : a ⊔ (p.1 * p.2) = ⊤
  · have hau : a ⊔ p.1 = ⊤ := top_unique (hauv.symm.trans_le
        (sup_le_sup_left Ideal.mul_le_left a))
    have hav : a ⊔ p.2 = ⊤ := top_unique (hauv.symm.trans_le
        (sup_le_sup_left Ideal.mul_le_right a))
    exact (C.primitive_spec p hp).2.1 a
      (sup_mul_eq_top (hupper _ hp.hu hp.huc hau) (hupper _ hp.hv hp.hvc hav))
  · have hzero : C.primitive p hp a = 0 :=
      ((C.primitive p hp).eq_zero_iff' a).mpr (Or.inr hauv)
    have hor : a ⊔ p.1 ≠ ⊤ ∨ a ⊔ p.2 ≠ ⊤ := by
      by_contra h
      push Not at h
      exact hauv (sup_mul_eq_top h.1 h.2)
    rcases hor with hu | hv
    · have hz := ((Q.χ p.1).eq_zero_iff' a).mpr
        (Or.inr (hlower _ hp.hu hp.huc hu))
      simp [hzero, hz]
    · have hz := ((Q.χ p.2).eq_zero_iff' a).mpr
        (Or.inr (hlower _ hp.hv hp.hvc hv))
      simp [hzero, hz]

set_option maxHeartbeats 800000 in
private theorem cutoff_pair_boundary (C : Context Q) (hK : 1 ≤ C.K)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    Sieve.MainBoundary.cutoffDifference c C.d C.K
      (Sieve.MainBoundary.pairCharacter Q p.1 p.2) =
      ∑ b ∈ boundary C,
        (beta C b : ℂ) * C.primitive p hp b / (Real.sqrt (norm b) : ℂ) := by
  let χ := Sieve.MainBoundary.pairCharacter Q p.1 p.2
  have hχ : ∀ l : Ideal (𝓞 F), Prime l → l ∣ C.d → χ l ^ 2 = 1 := by
    intro l hl hld
    have hcop : l ⊔ c = ⊤ := Ideal.isUnit_iff.mp
      (((isRelPrime_of_sup_eq_top' C.hdc).of_dvd_left hld)
        (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
    have hcopuv : l ⊔ (p.1 * p.2) = ⊤ := Ideal.isUnit_iff.mp
      ((isRelPrime_of_sup_eq_top' hp.hduv).of_dvd_left hld
        (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
    rw [← primitive_eq_pair_on_core C p hp l hcop]
    exact (primitiveProductQuadratic Q hp.hu0 hp.hv0 hp.hu hp.hv hp.huc hp.hvc hp.huv
      hp.hquotientClass (C.primitive p hp) (C.primitive_spec p hp).2.1).2
        l hl.ne_zero hcopuv
  have hcol := Vendor.CutoffDifference.main_terms_difference_collected
    (Sieve.MainBoundary.idealSize F) χ one_lt_idealSize_prime C.d
      C.hd0 C.hd hχ C.K (by linarith) (base C) (base_squarefree_isRelPrime C)
  change Sieve.MainBoundary.cutoffDifference c C.d C.K χ = _
  unfold Sieve.MainBoundary.cutoffDifference
  change Vendor.CutoffDifference.divisorCutoffSum (Sieve.MainBoundary.idealSize F) χ
      C.K (base C) C.d *
    Vendor.CutoffDifference.moebiusDivisorSum (Sieve.MainBoundary.idealSize F) χ C.d -
    Vendor.CutoffDifference.baseCutoffSum (Sieve.MainBoundary.idealSize F) χ
      C.K (base C) *
      (Vendor.CutoffDifference.density (Sieve.MainBoundary.idealSize F) C.d : ℂ) = _
  rw [hcol]
  apply Finset.sum_congr rfl
  intro b hb
  change (beta C b : ℂ) *
    Vendor.CutoffDifference.normalizedValue (Sieve.MainBoundary.idealSize F) χ b = _
  by_cases hβ : beta C b = 0
  · simp [hβ]
  have hbc := sup_c_eq_top_of_beta_ne_zero C b hβ
  have heq := primitive_eq_pair_on_core C p hp b hbc
  change C.primitive p hp b = χ b at heq
  have hn : ((Sieve.MainBoundary.idealSize F) b : ℝ) = norm b := by
    simp [Sieve.MainBoundary.idealSize, norm]
  unfold Vendor.CutoffDifference.normalizedValue
  rw [← heq, hn]
  ring

private theorem columns_eq (C : Context Q) :
    C.columns = Sieve.MainBoundary.quotientColumns Q c C.d C.N C.g := by
  ext u
  simp only [Context.columns, Sieve.MainBoundary.quotientColumns, norm, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hs, hg⟩
    have hsdu := ((Sieve.mem_paperShell F c C.N _).mp hs).1
    have hrel := (IsRelPrime.of_squarefree_mul hsdu).symm
    exact ⟨hu, Ideal.isUnit_iff.mp (hrel (Ideal.dvd_iff_le.mpr le_sup_left)
      (Ideal.dvd_iff_le.mpr le_sup_right)), hs, hg⟩
  · rintro ⟨hu, _, hs, hg⟩
    exact ⟨hu, hs, hg⟩

private theorem validPair_iff (C : Context Q) (u v : Ideal (𝓞 F))
    (hu : u ∈ C.columns) (hv : v ∈ C.columns) :
    C.ValidPair (u, v) ↔ u ⊔ v = ⊤ ∧ u * v ≠ ⊤ := by
  constructor
  · intro hp
    exact ⟨hp.huv, hp.offDiagonal⟩
  · rintro ⟨huv, hne⟩
    obtain ⟨hu', hsu, hgu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv', hsv, hgv⟩ := Finset.mem_filter.mp hv
    obtain ⟨husf, huc, _⟩ := (Sieve.mem_idealAdmissibleFinset F c _ u).mp hu'
    obtain ⟨hvsf, hvc, _⟩ := (Sieve.mem_idealAdmissibleFinset F c _ v).mp hv'
    obtain ⟨hdusf, hduc, _⟩ := (Sieve.mem_paperShell F c C.N _).mp hsu
    obtain ⟨hdvsf, hdvc, _⟩ := (Sieve.mem_paperShell F c C.N _).mp hsv
    have hrel := (IsRelPrime.of_squarefree_mul hdusf).mul_right
      (IsRelPrime.of_squarefree_mul hdvsf)
    have hclass := hgu.trans hgv.symm
    exact ⟨husf.ne_zero, hvsf.ne_zero, husf, hvsf, huc, hvc, hdusf, hdvsf,
      hduc, hdvc, huv, Ideal.isUnit_iff.mp (hrel (Ideal.dvd_iff_le.mpr le_sup_left)
        (Ideal.dvd_iff_le.mpr le_sup_right)), hclass,
      (ClassTwists.cls_mul_eq_iff Q C.d u v C.hdc huc hvc hduc hdvc).mp hclass, hne⟩

private theorem mainDifference_pairSum (C : Context Q) :
    mainDifference C = C.pairSum (fun p hp => C.coefficient p * pairScalar C p hp) := by
  unfold mainDifference T Tprime Context.pairSum pairScalar
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    mul_add, mul_sub]
  rw [Finset.sum_comm (s := dyadicScales C), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hv : C.ValidPair p
  · simp only [dif_pos hv, pairBlock, mul_sub, Finset.mul_sum]
  · simp [hv]

end MainBoundary

theorem bilinear_main_boundary_identity (C : Context Q)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hK : 1 ≤ C.K) :
    MainBoundary.mainDifference C =
      Sieve.MainBoundary.cancelledMainTerms Q c C.W C.kappa
        C.M C.N C.K C.d C.g C.lam := by
  rw [MainBoundary.mainDifference_pairSum]
  unfold Context.pairSum Context.pairs
  rw [Finset.sum_filter]
  rw [Finset.sum_product]
  unfold Sieve.MainBoundary.cancelledMainTerms
  rw [← MainBoundary.columns_eq C]
  have hmass : C.mass = ((∫ t in Set.Ioi (0 : ℝ), C.W (t ^ 2)) : ℂ) := by
    rfl
  rw [← hmass]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hp : C.ValidPair (u,v)
  · have hcond := (MainBoundary.validPair_iff C u v hu hv).mp hp
    simp only [dif_pos hp, if_pos hp, if_pos hcond]
    rw [MainBoundary.pair_scalar_boundary C hM hK _ hp,
      ← MainBoundary.cutoff_pair_boundary C hK _ hp]
    have hdensity : Vendor.CutoffDifference.density
        (Sieve.MainBoundary.idealSize F) (c * u * v) = sigma4Rho (c * u * v) := by
      simp [Vendor.CutoffDifference.density, Sieve.MainBoundary.idealSize,
        sigma4Rho, badPrimes, UniqueFactorizationMonoid.factors_eq_normalizedFactors]
    rw [hdensity]
    unfold Context.coefficient
    ring
  · have hcond : ¬ (u ⊔ v = ⊤ ∧ u * v ≠ ⊤) :=
      fun h => hp ((MainBoundary.validPair_iff C u v hu hv).mpr h)
    simp [hp, hcond]

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.OperatorBounds.NormalizedCubicKernelsAndLargeCutoffEnergy
section








section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve.NormalizedKernelProfiles

def normalizedKernelRows (F : Type) [Field F] [NumberField F]
    (c bad : Ideal (𝓞 F)) (M K : ℝ) : Finset (Ideal (𝓞 F)) :=
  (kernelRows F c M K).filter (fun a => a ⊔ bad = ⊤)

def T3normalizedMasked (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (bad : Ideal (𝓞 F)) (W : ℝ → ℝ) (M N K : ℝ)
    (d : Ideal (𝓞 F)) (g : Q.G)
    (U : Finset (Ideal (𝓞 F))) (τ lam : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ u ∈ paperShell F c N, ∑ v ∈ paperShell F c N,
    if u ⊔ v = d ∧ Q.cls u = g ∧ Q.cls v = g then
      (if u ∈ U then τ u * lam u else 0) *
        (starRingEnd ℂ) (if v ∈ U then τ v * lam v else 0) *
        (∑ a ∈ normalizedKernelRows F c bad M K,
          (W ((Ideal.absNorm a : ℝ) / M) : ℂ) *
            (Q.χ u) a * (starRingEnd ℂ) ((Q.χ v) a))
    else 0

def B3normalizedMasked (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (bad : Ideal (𝓞 F)) (W : ℝ → ℝ) (M N K : ℝ)
    (d : Ideal (𝓞 F)) (U : Finset (Ideal (𝓞 F)))
    (τ : Ideal (𝓞 F) → ℂ) : ℝ :=
  sSup ({0} ∪ {x : ℝ | ∃ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
    energy F c N lam ≤ 1 ∧
      x = ‖T3normalizedMasked F c Q bad W M N K d g U τ lam‖})

end DedekindZetaZeroFree.LargeSieve.Sieve.NormalizedKernelProfiles

end

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

theorem canonical_operator_of_large_cutoff_energy
    {F : Type} [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    (α ε A : ℝ) (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (hε : 0 < ε) (hA : 0 ≤ A)
    (hlarge : ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K →
      N ^ 2 / M * Real.rpow (M * N) ε ≤ K →
      K ≤ M * Real.rpow (M * N) (-ε) →
      ∀ d : Ideal (𝓞 F), d ≠ ⊥ → Squarefree d → d ⊔ c = ⊤ →
        (Ideal.absNorm d : ℝ) ≤ 2 * N →
        ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
          ‖T3 F c Q W M N K d g lam‖ ≤
            A * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) * energy F c N lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 0 < K →
        N ^ 2 / M * Real.rpow (M * N) ε ≤ K →
        K ≤ M * Real.rpow (M * N) (-ε) →
        ∀ d : Ideal (𝓞 F),
          B3 F c Q W M N K d ≤
            C * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) := by
  have hnonneg (B M N K : ℝ) (hB : 0 ≤ B) (hM : 1 ≤ M)
      (hN : 1 ≤ N) (hK : 0 < K) (d : Ideal (𝓞 F)) :
      0 ≤ B * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
        smallCutoffEnvelope α M N K := by
    unfold smallCutoffEnvelope
    have hM0 : 0 ≤ M := le_trans zero_le_one hM
    have hN0 : 0 ≤ N := le_trans zero_le_one hN
    have hp : 0 ≤ Real.rpow (M * N) ε := Real.rpow_nonneg (mul_nonneg hM0 hN0) _
    have hpK : 0 ≤ Real.rpow K (α - 1 / 2) := Real.rpow_nonneg hK.le _
    positivity
  have hbig : ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K →
      N ^ 2 / M * Real.rpow (M * N) ε ≤ K →
      K ≤ M * Real.rpow (M * N) (-ε) →
      ∀ d : Ideal (𝓞 F), B3 F c Q W M N K d ≤
        A * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
          smallCutoffEnvelope α M N K := by
    intro M N K hM hN hK hl hupp d
    have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hnn := hnonneg A M N K hA hM hN hK0 d
    unfold B3
    apply csSup_le
    · exact ⟨0, Or.inl rfl⟩
    · intro x hx
      rcases hx with hx | ⟨g, lam, hlam, rfl⟩
      · simpa only [Set.mem_singleton_iff.mp hx] using hnn
      · by_cases hr : ∃ u ∈ paperShell F c N, ∃ v ∈ paperShell F c N,
            u ⊔ v = d
        · obtain ⟨u, hu', v, hv', huv⟩ := hr
          have hu := (mem_paperShell F c N u).mp hu'
          have hd0 : d ≠ ⊥ := by
            intro hd
            have : u = ⊥ := bot_unique (le_sup_left.trans (le_of_eq (huv.trans hd)))
            exact hu.1.ne_zero this
          have hdsf : Squarefree d := huv ▸
            hu.1.squarefree_of_dvd (Ideal.dvd_iff_le.mpr le_sup_left)
          have hdc : d ⊔ c = ⊤ := by
            rw [← huv]
            exact top_unique (hu.2.1 ▸ sup_le_sup_right le_sup_left c)
          have hnorm : Ideal.absNorm d ≤ Ideal.absNorm u :=
            Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
              hu.1.ne_zero)) (Ideal.absNorm_dvd_absNorm_of_le (huv ▸ le_sup_left))
          have hdN : (Ideal.absNorm d : ℝ) ≤ 2 * N := by
            have hnormR : (Ideal.absNorm d : ℝ) ≤ (Ideal.absNorm u : ℝ) := by
              exact_mod_cast hnorm
            exact hnormR.trans hu.2.2.2
          have ht := hlarge M N K hM hN hK hl hupp d hd0 hdsf hdc hdN g lam
          change ‖T3 F c Q W M N K d g lam‖ ≤
            A * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              smallCutoffEnvelope α M N K * energy F c N lam at ht
          exact ht.trans ((mul_le_mul_of_nonneg_left hlam hnn).trans_eq (mul_one _))
        · have ht : T3 F c Q W M N K d g lam = 0 := by
            unfold T3
            apply Finset.sum_eq_zero
            intro u hu
            apply Finset.sum_eq_zero
            intro v hv
            have hneq : u ⊔ v ≠ d := fun heq => hr ⟨u, hu, v, hv, heq⟩
            simp only [hneq, false_and, ↓reduceIte]
          simpa [ht] using hnn
  obtain ⟨C, hC, hsmall⟩ := smallCutoff_extend_bound F c Q W hW α ε A
    hα₁ hα₂ hε hA (fun M N hM hN hl hu d _ =>
      hbig M N 1 hM hN le_rfl hl hu d)
  refine ⟨max A C, le_trans hA (le_max_left _ _), ?_⟩
  intro M N K hM hN hK hl hu d
  change B3 F c Q W M N K d ≤
    max A C * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
      smallCutoffEnvelope α M N K
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hN0 : 0 ≤ N := le_trans zero_le_one hN
  have hp : 0 ≤ Real.rpow (M * N) ε := Real.rpow_nonneg (mul_nonneg hM0 hN0) _
  have hpK : 0 ≤ Real.rpow K (α - 1 / 2) := Real.rpow_nonneg hK.le _
  have henv : 0 ≤ smallCutoffEnvelope α M N K := by
    unfold smallCutoffEnvelope
    positivity
  by_cases hd : d = ⊥
  · subst d
    rw [smallCutoff_B3_bottom]
    exact hnonneg (max A C) M N K (le_trans hA (le_max_left _ _)) hM hN hK ⊥
  · by_cases hK1 : 1 ≤ K
    · exact (hbig M N K hM hN hK1 hl hu d).trans (by
        gcongr
        exact le_max_left A C)
    · exact (hsmall M N K hM hN hK (lt_of_not_ge hK1) hl hu d hd).trans (by
        gcongr
        exact le_max_right A C)

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

open DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

theorem assembly_tail_uniform_small_delta
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (D : AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε / 100) :
    ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D → C.W = W → C.δ = δ →
        1 ≤ C.M → 1 ≤ C.N →
        max 1 (C.N ^ 2 / C.M * Real.rpow (C.M * C.N) ε) ≤ C.K →
        C.K ≤ C.M * Real.rpow (C.M * C.N) (-ε) →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ‖totalRemainder C‖ ≤ A * energy F c C.N C.lam := by
  exact DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitAssembly.uniform_remainder_small_delta
    D W ε hε δ hδ hδε

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical
open DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

 def errComb {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c} (C : Context Q) : ℂ :=
  (E1 C 1 true + E2 C 1 true - E3 C 1 true - E4 C 1 true + E5 C 1 true) +
    ∑ B ∈ dyadicScales C,
      (E1 C B + E2 C B - E3 C B - E4 C B + E5 C B)

private theorem norm_five_le (a b c d e : ℂ) :
    ‖a + b - c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have hA := norm_add_le (a + b - c - d) e
  have hB := norm_sub_le (a + b - c) d
  have hC := norm_sub_le (a + b) c
  have hD := norm_add_le a b
  linarith

private theorem sevenTermSum_eq_mainDifference_sub_errComb
    {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c} (C : Context Q) :
    sevenTermSum C = MainBoundary.mainDifference C - errComb C := by
  have hblock : ∀ (B : ℝ) (unit : Bool), sevenTermBlock C B unit =
      (T C B unit - Tprime C B unit) -
        (E1 C B unit + E2 C B unit - E3 C B unit - E4 C B unit + E5 C B unit) := by
    intro B unit; unfold sevenTermBlock; ring
  have hsum : (∑ B ∈ dyadicScales C, sevenTermBlock C B) =
      (∑ B ∈ dyadicScales C, (T C B - Tprime C B)) -
        (∑ B ∈ dyadicScales C,
          (E1 C B + E2 C B - E3 C B - E4 C B + E5 C B)) := by
    simp only [hblock]
    rw [Finset.sum_sub_distrib]
  simp only [sevenTermSum, unitBlock, MainBoundary.mainDifference, errComb]
  rw [hblock 1 true, hsum]
  ring

private theorem norm_errComb_le {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c} (C : Context Q) :
    ‖errComb C‖ ≤
      (‖E1 C 1 true‖ + ‖E2 C 1 true‖ + ‖E3 C 1 true‖ + ‖E4 C 1 true‖ +
        ‖E5 C 1 true‖) +
      ∑ B ∈ dyadicScales C,
        (‖E1 C B‖ + ‖E2 C B‖ + ‖E3 C B‖ + ‖E4 C B‖ + ‖E5 C B‖) := by
  simp only [errComb]
  refine le_trans (norm_add_le _ _) (add_le_add (norm_five_le _ _ _ _ _) ?_)
  calc ‖∑ B ∈ dyadicScales C, (E1 C B + E2 C B - E3 C B - E4 C B + E5 C B)‖
      ≤ ∑ B ∈ dyadicScales C,
          ‖E1 C B + E2 C B - E3 C B - E4 C B + E5 C B‖ := norm_sum_le _ _
    _ ≤ ∑ B ∈ dyadicScales C,
          (‖E1 C B‖ + ‖E2 C B‖ + ‖E3 C B‖ + ‖E4 C B‖ + ‖E5 C B‖) :=
        Finset.sum_le_sum (fun B _ => norm_five_le _ _ _ _ _)

private theorem norm_sevenTermSum_le {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
    (C : Context Q) :
    ‖sevenTermSum C‖ ≤
      ‖MainBoundary.mainDifference C‖ +
      ((‖E1 C 1 true‖ + ‖E2 C 1 true‖ + ‖E3 C 1 true‖ + ‖E4 C 1 true‖ +
          ‖E5 C 1 true‖) +
        ∑ B ∈ dyadicScales C,
          (‖E1 C B‖ + ‖E2 C B‖ + ‖E3 C B‖ + ‖E4 C B‖ + ‖E5 C B‖)) := by
  rw [sevenTermSum_eq_mainDifference_sub_errComb C]
  exact le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_errComb_le C))

theorem large_cutoff_energy_bound
    {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) {c : Ideal (𝓞 F)}
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : AllIndexNormalizedFamilyData Q) (hcore : D.bad = c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (hE : HasSieveExponent F c Q α) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K →
        N ^ 2 / M * Real.rpow (M * N) ε ≤ K →
        K ≤ M * Real.rpow (M * N) (-ε) →
        ∀ d : Ideal (𝓞 F), d ≠ ⊥ → Squarefree d → d ⊔ c = ⊤ →
          (Ideal.absNorm d : ℝ) ≤ 2 * N →
          ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
            ‖T3 F c Q W M N K d g lam‖ ≤
              A * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
                (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                  Real.sqrt (M / K) * N) * energy F c N lam := by

  set ε' : ℝ := ε / 100 with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, A₁, hδpos, hδlt, hA₁, herr⟩ :=
    bilinear_error_optimization hF Q D hcore W hW hα₁ hα₂ hE ε' hε'
  have hδle : δ ≤ ε / 100 := by
    have hden : (1 : ℝ) ≤ 8 * (α + 1) := by nlinarith [hα₁]
    have h1 : ε' / (8 * (α + 1)) ≤ ε' := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hε'.le]
    have h2 : δ ≤ ε' := le_trans hδlt.le h1
    simpa only [hε'def] using h2
  obtain ⟨A₂, hA₂, hassem⟩ :=
    assembly_tail_uniform_small_delta D W ε hε δ hδpos hδle
  obtain ⟨A₃, hA₃, hdiag⟩ := bilinear_explicit_assembly_diagonal (F := F) (c := c) (Q := Q) W hW
  let κ : ℂ := DedekindZetaZeroFree.LargeSieve.SquareSecondPass.kappa (DedekindZetaZeroFree.LargeSieve.principalHeckeData F hF)
  obtain ⟨A₄, hA₄, hmain⟩ :=
    Sieve.MainBoundary.cancelledMainTerms_le_of_exponent Q D.toNormalizedFamilyData W hW κ
      α hα₁ hα₂ hE ε' hε'
  refine ⟨A₃ + (A₄ + A₁) + A₂, ?_, ?_⟩
  · linarith [hA₃, hA₄.le, hA₁, hA₂.le]
  · intro M N K hM hN hK hlower hupper d hd0 hd hdc hdn g lam
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
    have hMNpos : 0 < M * N := mul_pos hM0 hN0
    have hMN1 : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
    have he'le : ε' ≤ ε := by rw [hε'def]; linarith
    have hrpow_le : Real.rpow (M * N) ε' ≤ Real.rpow (M * N) ε :=
      Real.rpow_le_rpow_of_exponent_le hMN1 he'le
    have hrpow_neg_le : Real.rpow (M * N) (-ε) ≤ Real.rpow (M * N) (-ε') :=
      Real.rpow_le_rpow_of_exponent_le hMN1 (by linarith)
    have hneg1 : Real.rpow (M * N) (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hMN1 (by linarith)
    have hKM : K ≤ M := by
      calc K ≤ M * Real.rpow (M * N) (-ε) := hupper
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hneg1 (by linarith)
        _ = M := mul_one M
    have hnd1 : (1 : ℝ) ≤ (Ideal.absNorm d : ℝ) := by
      have h : Ideal.absNorm d ≠ 0 := fun h0 => hd0 (Ideal.absNorm_eq_zero_iff.mp h0)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

    let C : Context Q :=
      { D := D, core := hcore, hF := hF,
        M := M, N := N, K := K, δ := δ, W := W, hW := hW, d := d, hd0 := hd0,
        hd := hd, hdc := hdc, g := g, lam := lam }

    have hdiagC : ‖T3 F c Q W M N K d g lam -
        offDiagonalT3 Q W M N K d g lam‖ ≤ A₃ * M * energy F c N lam := by
      have h := hdiag C rfl hM hN hKpos
      simpa only [C] using h

    have hassemC : ‖totalRemainder C‖ ≤ A₂ * energy F c N lam := by
      have hmax : max 1 (C.N ^ 2 / C.M * Real.rpow (C.M * C.N) ε) ≤ C.K := by
        have h : max 1 (N ^ 2 / M * Real.rpow (M * N) ε) ≤ K := max_le hK hlower
        simpa only [C] using h
      have hupperC : C.K ≤ C.M * Real.rpow (C.M * C.N) (-ε) := by
        simpa only [C] using hupper
      have hnd1C : 1 ≤ DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.norm C.d := by
        simpa only [C, DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.norm] using hnd1
      have hnd2C : DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.norm C.d ≤ 2 * C.N := by
        simpa only [C, DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.norm] using hdn
      have h := hassem C rfl rfl rfl hM hN hmax hupperC hnd1C hnd2C
      simpa only [C] using h

    have herrC :
        (‖E1 C 1 true‖ + ‖E2 C 1 true‖ + ‖E3 C 1 true‖ + ‖E4 C 1 true‖ +
            ‖E5 C 1 true‖) +
          ∑ B ∈ dyadicScales C,
            (‖E1 C B‖ + ‖E2 C B‖ + ‖E3 C B‖ + ‖E4 C B‖ + ‖E5 C B‖) ≤
        A₁ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N) * energy F c N lam := by
      have hmaxE : max 1 (N ^ 2 / M * Real.rpow (M * N) ε') ≤ K := by
        refine max_le hK ?_
        exact le_trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hlower
      have hupE : K ≤ M * Real.rpow (M * N) (-ε') :=
        le_trans hupper (mul_le_mul_of_nonneg_left hrpow_neg_le (by linarith))
      have h := herr M N K hM hN hmaxE hupE d hd0 hd hdc hdn g lam
      simpa only [C] using h

    have hdc' : d ⊔ D.bad = ⊤ := by rw [hcore]; exact hdc
    have hmainC : ‖Sieve.MainBoundary.cancelledMainTerms Q D.bad W κ M N K d g lam‖ ≤
        A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
          (Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) *
          energy F c N lam :=
      hmain M N K hM hN hK hKM d hd hdc' hdn g lam
    have hmain' : ‖MainBoundary.mainDifference C‖ ≤
        A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
          (Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) *
          energy F c N lam := by
      rw [bilinear_main_boundary_identity C hM hN hK]
      have h := hmainC
      rw [hcore] at h
      exact h

    have hnd4nn : 0 ≤ (Ideal.absNorm d : ℝ) ^ 4 := by positivity
    have hrpowεnn : 0 ≤ Real.rpow (M * N) ε := Real.rpow_nonneg hMNpos.le ε
    have henn : 0 ≤ energy F c N lam := by
      unfold energy
      exact Finset.sum_nonneg (fun b _ => by positivity)
    have henvnn : 0 ≤ M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
        Real.sqrt (M / K) * N := by
      have h1 : 0 ≤ Real.sqrt M * Real.rpow K (α - 1 / 2) :=
        mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg hKpos.le _)
      have h2 : 0 ≤ Real.sqrt (M / K) * N := mul_nonneg (Real.sqrt_nonneg _) hN0.le
      linarith [hM, hN, h1, h2]
    have hsqrt_le : Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N ≤
        M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N := by
      nlinarith [hM, hN]

    have hseven : ‖sevenTermSum C‖ ≤
        (A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N) * energy F c N lam := by
      have hmain'' : ‖MainBoundary.mainDifference C‖ ≤
          A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
              Real.sqrt (M / K) * N) * energy F c N lam := by
        refine le_trans hmain' ?_
        have ha : 0 ≤ A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' :=
          mul_nonneg (mul_nonneg hA₄.le hnd4nn) (Real.rpow_nonneg hMNpos.le ε')
        calc A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
                (Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) *
                energy F c N lam
            = (A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε') *
                (Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) *
                energy F c N lam := by ring
          _ ≤ (A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε') *
                (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                  Real.sqrt (M / K) * N) * energy F c N lam :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le ha) henn
          _ = A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
                (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                  Real.sqrt (M / K) * N) * energy F c N lam := by ring
      calc ‖sevenTermSum C‖ ≤ ‖MainBoundary.mainDifference C‖ +
            ((‖E1 C 1 true‖ + ‖E2 C 1 true‖ + ‖E3 C 1 true‖ + ‖E4 C 1 true‖ +
                ‖E5 C 1 true‖) +
              ∑ B ∈ dyadicScales C,
                (‖E1 C B‖ + ‖E2 C B‖ + ‖E3 C B‖ + ‖E4 C B‖ + ‖E5 C B‖)) :=
            norm_sevenTermSum_le C
        _ ≤ (A₄ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) * energy F c N lam) +
            (A₁ * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) * energy F c N lam) :=
            add_le_add hmain'' herrC
        _ = (A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) * energy F c N lam := by ring

    have hKM' : C.K ≤ C.M := by simpa only [C] using hKM
    have hδ' : 0 < C.δ := by simpa only [C] using hδpos
    have hoff : ‖offDiagonalT3 Q W M N K d g lam‖ ≤
        (A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N) * energy F c N lam + A₂ * energy F c N lam := by
      rw [bilinear_explicit_assembly_identity C hM hN hK hKM' hδ']
      calc ‖sevenTermSum C + totalRemainder C‖ ≤ ‖sevenTermSum C‖ + ‖totalRemainder C‖ :=
            norm_add_le _ _
        _ ≤ ((A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) * energy F c N lam) +
            A₂ * energy F c N lam := add_le_add hseven hassemC

    have hT3 : ‖T3 F c Q W M N K d g lam‖ ≤
        A₃ * M * energy F c N lam +
          ((A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
              Real.sqrt (M / K) * N) * energy F c N lam + A₂ * energy F c N lam) := by
      have hsplit : T3 F c Q W M N K d g lam =
          (T3 F c Q W M N K d g lam - offDiagonalT3 Q W M N K d g lam) +
            offDiagonalT3 Q W M N K d g lam := by ring
      calc ‖T3 F c Q W M N K d g lam‖
          = ‖(T3 F c Q W M N K d g lam - offDiagonalT3 Q W M N K d g lam) +
              offDiagonalT3 Q W M N K d g lam‖ := by conv_lhs => rw [hsplit]
        _ ≤ ‖T3 F c Q W M N K d g lam - offDiagonalT3 Q W M N K d g lam‖ +
              ‖offDiagonalT3 Q W M N K d g lam‖ := norm_add_le _ _
        _ ≤ A₃ * M * energy F c N lam +
              ((A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
                (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                  Real.sqrt (M / K) * N) * energy F c N lam +
                A₂ * energy F c N lam) := add_le_add hdiagC hoff
    refine le_trans hT3 ?_
    have hnd41 : 1 ≤ (Ideal.absNorm d : ℝ) ^ 4 := one_le_pow₀ hnd1
    have hrpow1 : 1 ≤ Real.rpow (M * N) ε := Real.one_le_rpow hMN1 hε.le
    have henv1 : 1 ≤ M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
        Real.sqrt (M / K) * N := by
      have h1 : 0 ≤ Real.sqrt M * Real.rpow K (α - 1 / 2) :=
        mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg hKpos.le _)
      have h2 : 0 ≤ Real.sqrt (M / K) * N := mul_nonneg (Real.sqrt_nonneg _) hN0.le
      linarith [hM, hN, h1, h2]
    have hM_le : M ≤ (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
        (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) := by
      have henvM : M ≤ M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
          Real.sqrt (M / K) * N := by
        have h1 : 0 ≤ Real.sqrt M * Real.rpow K (α - 1 / 2) :=
          mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg hKpos.le _)
        have h2 : 0 ≤ Real.sqrt (M / K) * N := mul_nonneg (Real.sqrt_nonneg _) hN0.le
        linarith [hM, hN, h1, h2]
      calc M ≤ M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
              Real.sqrt (M / K) * N := henvM
        _ ≤ ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε) *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) :=
            le_mul_of_one_le_left henvnn
              (one_le_mul_of_one_le_of_one_le hnd41 hrpow1)
        _ = (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) := by ring
    have ha : A₃ * M * energy F c N lam ≤
        A₃ * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N)) * energy F c N lam :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hA₃) henn
    have hb : (A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) *
          energy F c N lam ≤
        (A₄ + A₁) * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N)) * energy F c N lam := by
      have hA41 : 0 ≤ A₄ + A₁ := by linarith [hA₄.le, hA₁]
      have hinner : (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) ≤
          (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
              Real.sqrt (M / K) * N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hnd4nn) henvnn
      calc (A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N) * energy F c N lam
          = (A₄ + A₁) * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N)) * energy F c N lam := by ring
        _ ≤ (A₄ + A₁) * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N)) * energy F c N lam :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hA41) henn
    have hc : A₂ * energy F c N lam ≤
        A₂ * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
            Real.sqrt (M / K) * N)) * energy F c N lam := by
      have h1 : 1 ≤ (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
          (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * N) := by
        have := one_le_mul_of_one_le_of_one_le hnd41 hrpow1
        exact one_le_mul_of_one_le_of_one_le this henv1
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA₂.le h1) henn
    calc A₃ * M * energy F c N lam +
          ((A₄ + A₁) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε' *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
              Real.sqrt (M / K) * N) * energy F c N lam + A₂ * energy F c N lam)
        ≤ A₃ * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N)) * energy F c N lam +
          ((A₄ + A₁) * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N)) * energy F c N lam +
            A₂ * ((Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
              (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
                Real.sqrt (M / K) * N)) * energy F c N lam) :=
          add_le_add ha (add_le_add hb hc)
      _ = (A₃ + (A₄ + A₁) + A₂) * (Ideal.absNorm d : ℝ) ^ 4 * Real.rpow (M * N) ε *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
              Real.sqrt (M / K) * N) * energy F c N lam := by ring

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

end

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

theorem masked_le_canonical
    {F : Type} [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (bad : Ideal (𝓞 F)) (hcore : bad = c)
    (W : ℝ → ℝ) (M N K : ℝ) (d : Ideal (𝓞 F))
    (U : Finset (Ideal (𝓞 F))) (τ : Ideal (𝓞 F) → ℂ)
    (hτ : ∀ u, ‖τ u‖ ≤ 1) :
    NormalizedKernelProfiles.B3normalizedMasked F c Q bad W M N K d U τ ≤
      B3 F c Q W M N K d := by

  have hrows : NormalizedKernelProfiles.normalizedKernelRows F c bad M K = kernelRows F c M K := by
    unfold NormalizedKernelProfiles.normalizedKernelRows
    rw [hcore]
    exact Finset.filter_true_of_mem (fun a ha => (Finset.mem_filter.mp ha).2.2.1)

  have hT : ∀ (g : Q.G) (lam : Ideal (𝓞 F) → ℂ),
      NormalizedKernelProfiles.T3normalizedMasked F c Q bad W M N K d g U τ lam =
        T3 F c Q W M N K d g (fun u => if u ∈ U then τ u * lam u else 0) := by
    intro g lam
    unfold NormalizedKernelProfiles.T3normalizedMasked T3
    rw [hrows]
  unfold NormalizedKernelProfiles.B3normalizedMasked B3
  refine csSup_le ?_ ?_
  · exact ⟨0, Or.inl rfl⟩
  · rintro x (hx | ⟨g, lam, hlam, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact B3_nonneg Q W M N K d
    · rw [hT g lam]

      have henergy :
          energy F c N (fun u => if u ∈ U then τ u * lam u else 0) ≤ energy F c N lam := by
        unfold energy
        apply Finset.sum_le_sum
        intro b _
        change ‖(if b ∈ U then τ b * lam b else 0)‖ ^ 2 ≤ ‖lam b‖ ^ 2
        by_cases hb : b ∈ U
        · rw [if_pos hb, norm_mul, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (hτ b))
        · rw [if_neg hb]
          simp
      have h3 : energy F c N (fun u => if u ∈ U then τ u * lam u else 0) ≤ 1 :=
        henergy.trans hlam
      calc ‖T3 F c Q W M N K d g (fun u => if u ∈ U then τ u * lam u else 0)‖
          ≤ B3 F c Q W M N K d *
              energy F c N (fun u => if u ∈ U then τ u * lam u else 0) :=
            norm_T3_le_B3_mul_energy Q W M N K d g _
        _ ≤ B3 F c Q W M N K d * 1 :=
            mul_le_mul_of_nonneg_left h3 (B3_nonneg Q W M N K d)
        _ = B3 F c Q W M N K d := mul_one _

end DedekindZetaZeroFree.LargeSieve.Sieve.CoreNormalizedEstimate

end

end

section

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

open NormalizedKernelProfiles

theorem bilinear_prop51_core_normalized_masked
    {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) {c : Ideal (𝓞 F)}
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (D : AllIndexNormalizedFamilyData Q) (hcore : D.bad = c)
    (W : ℝ → ℝ) (hW : SieveWeight W)
    {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (hE : HasSieveExponent F c Q α) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 0 < K →
      N ^ 2 / M * Real.rpow (M * N) ε ≤ K →
      K ≤ M * Real.rpow (M * N) (-ε) →
      ∀ (d : Ideal (𝓞 F)) (U : Finset (Ideal (𝓞 F)))
        (τ : Ideal (𝓞 F) → ℂ),
        U ⊆ paperShell F c N → (∀ u, ‖τ u‖ ≤ 1) →
        B3normalizedMasked F c Q D.bad W M N K d U τ ≤
          C * ((Ideal.absNorm d : ℝ) ^ 4) * Real.rpow (M * N) ε *
            (M + N + Real.sqrt M * Real.rpow K (α - 1 / 2) +
              Real.sqrt (M / K) * N) := by
  intro ε hε
  obtain ⟨A, hA, hlarge⟩ :=
    CoreNormalizedEstimate.large_cutoff_energy_bound
       hF Q D hcore W hW hα₁ hα₂ hE ε hε
  obtain ⟨C, hC, hcanonical⟩ :=
    CoreNormalizedEstimate.canonical_operator_of_large_cutoff_energy
      c Q W hW α ε A hα₁ hα₂ hε hA hlarge
  refine ⟨C, hC, ?_⟩
  intro M N K hM hN hK hlower hupper d U τ hU hτ
  exact (CoreNormalizedEstimate.masked_le_canonical
    c Q D.bad hcore W M N K d U τ hτ).trans
      (hcanonical M N K hM hN hK hlower hupper d)

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

end
