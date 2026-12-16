module

public import BitGenusCMDetection

@[expose] public section

/-! Hermitian similitudes, their adjoints, and a rescaled product of
theta functions with the Gaussian weight of a principal section. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {p k n : ℕ} {O : ValuationSubring ℂ}

def divV (k : ℕ) (z : V) := (k:ℂ)⁻¹ • z

theorem divV_mul [NeZero k] (z : V) : divV k (k • z) = z := by
  rw [divV,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (by exact_mod_cast NeZero.ne k : (k:ℂ) ≠ 0)]

theorem mul_divV [NeZero k] (z : V) : k • divV k z = z := by
  rw [divV,← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀ (by exact_mod_cast NeZero.ne k : (k:ℂ) ≠ 0)]

theorem divV_add (z v : V) : divV k (z+v) = divV k z + divV k v := smul_add _ _ _

theorem divV_rat [NeZero k] {z : V} (hz : z ∈ L.rational) : divV k z ∈ L.rational := by
  obtain ⟨i,hi,e⟩ := (L.rational_iff _).mp hz
  exact (L.rational_iff _).mpr ⟨i*k,Nat.mul_pos hi (NeZero.pos _),by
    rw [mul_smul,← map_nsmul,mul_divV,e]⟩

structure Similitude (L : Periods M) (p : ℕ) where
  A : Module.End ℂ V
  B : Module.End ℂ V
  period : ∀ m, ∃ b, A (L.ι m) = L.ι b
  adjoint_period : ∀ m, ∃ b, B (L.ι m) = L.ι b
  adjoint : ∀ x y, inner ℂ (A x) y = inner ℂ x (B y)
  scale : ∀ x y, inner ℂ (A x) (A y) = p * inner ℂ x y

theorem linear_rat (A : Module.End ℂ V) (h : ∀ m, ∃ b, A (L.ι m) = L.ι b)
    {x : V} (hx : x ∈ L.rational) : A x ∈ L.rational := by
  obtain ⟨i,hi,e⟩ := (L.rational_iff _).mp hx
  rw [← map_nsmul,L.proj_zero] at e
  obtain ⟨m,hm⟩ := e
  obtain ⟨b,hb⟩ := h m
  exact (L.rational_iff _).mpr ⟨i,hi,by rw [← map_nsmul,← map_nsmul,← hm,hb,proj_period]⟩

theorem section_Hol (f : L.Section ε) : Hol f.unitary := by
  have e (z) : weight z * f.unitary z = f.val z := (mul_comm _ _).trans (f.unweight z)
  unfold Hol
  simp_rw [e]
  exact ⟨f.continuous,f.lines⟩

namespace Similitude
variable (S : L.Similitude p)
theorem phase_scale (u v : V) : phase (S.A u) (S.A v) = phase u v ^ p := by
  rw [phase_formula,phase_formula,S.scale,S.scale,← Complex.exp_nat_mul]
  congr 1
  ring

theorem phase_adj (u v : V) : phase (S.A u) v = phase u (S.B v) := by
  simp only [phase,E,S.adjoint]

def combine (k n : ℕ) (F G : V → ℂ) (z : V) :=
  F (S.A (divV k z)) ^ 2 * G (divV k z) ^ n

variable [NeZero k]
theorem weight_split (e : 2*p+n = k^2) (z : V) :
    weight z = weight (S.A (divV k z)) ^ 2 * weight (divV k z) ^ n := by
  have hs : inner ℂ z z = (k:ℂ)^2 * inner ℂ (divV k z) (divV k z) := by
    conv_lhs => rw [← mul_divV (k := k) z]
    rw [← Nat.cast_smul_eq_nsmul ℂ,inner_smul_left,inner_smul_right,map_natCast,sq,mul_assoc]
  have he : 2*(p:ℂ)+n = (k:ℂ)^2 := by exact_mod_cast e
  rw [weight,weight,weight,S.scale,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add,hs,← he]
  congr 1
  push_cast
  ring

theorem hol_combine (e : 2*p+n = k^2) {F G : V → ℂ} (hf : Hol F) (hg : Hol G) :
    Hol (S.combine k n F G) := by
  let d := divV k
  have hd : Differentiable ℂ d := (differentiable_id (𝕜 := ℂ) (E := V)).const_smul ((k:ℂ)⁻¹)
  have ha : Differentiable ℂ S.A := (LinearMap.toContinuousLinearMap S.A).differentiable
  have eq (z : V) : weight z * S.combine k n F G z =
      (weight (S.A (d z)) * F (S.A (d z)))^2 * (weight (d z) * G (d z))^n := by
    rw [combine,S.weight_split e]
    unfold d
    ring
  unfold Hol
  simp_rw [eq]
  refine ⟨((hf.1.comp (ha.comp hd).continuous).pow 2).mul ((hg.1.comp hd.continuous).pow n),?_⟩
  exact fun g dg => ((hf.2 _ (ha.comp (hd.comp dg))).pow 2).mul ((hg.2 _ (hd.comp dg)).pow n)

end Similitude
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.hol_combine
