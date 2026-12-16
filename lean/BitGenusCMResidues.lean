module

public import BitGenusCMKummer

@[expose] public section

/-! Finite Fourier analysis on the period lattice modulo k. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)

open Riemann

abbrev Digits (k : ℕ) := Fin 4 → ZMod k

def digit (k : ℕ) : M →+ Digits k where
  toFun x i := L.basis.coord i x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

variable {k : ℕ} [NeZero k]
omit [NeZero k] in
@[simp] theorem nth_zero : L.nth k 0 = 0 := by simp [nth]

@[simp] theorem digit_nth (t : Digits k) : L.digit k (L.nth k t) = t := by
  funext i
  change (L.basis.coord i (L.nth k t) : ZMod k) = _
  simp [nth,map_sum,Basis.coord_apply,Finsupp.single_apply]

theorem digit_eq {x y : M} (h : L.digit k x = L.digit k y) :
    ∃ b : M, x = y + k • b := by
  obtain ⟨t,b,e⟩ := L.mod_n (n := k) (x-y)
  have z : L.digit k (x-y) = 0 := by rw [map_sub,h,sub_self]
  have a : k • L.digit k b = 0 := by
    funext i
    simp [Pi.smul_apply,nsmul_eq_mul]
  rw [e,map_add,map_nsmul,digit_nth,a,add_zero] at z
  rw [z,nth_zero,zero_add] at e
  exact ⟨b,sub_eq_iff_eq_add'.mp e⟩

theorem shift_n {G : Type} [AddCommMonoid G] (F : M → G)
    (h : ∀ m b, F (m+k • b) = F m) (x : M) :
    ∑ t, F (L.nth k t+x) = ∑ t, F (L.nth k t) := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (L.digit k x)) (fun t => F (L.nth k t)))
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨b,hb⟩ := L.digit_eq (show L.digit k (L.nth k t+x) =
      L.digit k (L.nth k (t+L.digit k x)) by simp)
  exact (congrArg F hb).trans (h _ _)

omit [NeZero k] in
theorem divide_sum (a b : M) :
    L.divide k (a+b) = L.divide k a + L.divide k b := by simp [divide,smul_add]

theorem divide_period (a : M) : L.divide k (k • a) = L.ι a := by
  rw [divide,map_nsmul,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀
    (by exact_mod_cast NeZero.ne k : (k:ℂ) ≠ 0)]

theorem rational_divide (a : M) : L.divide k a ∈ L.rational := by
  exact (L.rational_iff _).mpr ⟨k,NeZero.pos k,by rw [← map_nsmul,L.divide_mul (NeZero.ne k),proj_period]⟩

theorem phase_nsmul' (x y : V) (n : ℕ) : phase x (n • y) = phase x y ^ n := by
  rw [phase_swap,phase_nsmul,← inv_pow,← phase_swap]

theorem phase_divide (x y : M) :
    phase (L.divide k x) (L.ι y) = phase (L.ι x) (L.divide k y) := by
  have e := phase_nsmul (L.divide k x) (L.divide k y) k
  rw [L.divide_mul (NeZero.ne k),← phase_nsmul',L.divide_mul (NeZero.ne k)] at e
  exact e.symm

theorem phase_full (v : V) (x : M) :
    phase (L.ι x) v ^ 2 = 1 ↔ ∃ n : ℤ, E (L.ι x) v = n := by
  rw [phase,sq,← Complex.exp_add,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    apply mul_right_cancel₀ (show (2:ℂ) * Real.pi * Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
    linear_combination h
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [h,Complex.ofReal_intCast]
    ring

theorem orthogonality (t : Digits k) :
    ∑ u, phase (L.divide k (L.nth k u)) (L.ι (L.nth k t)) ^ 2 =
      if t = 0 then (k:ℂ)^4 else 0 := by
  split
  · next e => subst t; simp [ZMod.card]
  next nt =>
    let m := L.nth k t
    obtain ⟨x,hx⟩ : ∃ x, phase (L.divide k x) (L.ι m) ^ 2 ≠ 1 := by
      by_contra! h
      have e := (L.self_dual (L.divide k m)).mpr fun x =>
        (L.phase_full _ _).mp (by rw [← L.phase_divide]; exact h x)
      obtain ⟨b,hb⟩ := e
      have u : L.nth k t = k • b := L.injective (by rw [map_nsmul,hb,L.divide_mul (NeZero.ne k)])
      apply nt
      rw [← L.digit_nth t,u,map_nsmul]
      funext i
      simp [Pi.smul_apply,nsmul_eq_mul]
    let f (x : M) := phase (L.divide k x) (L.ι m) ^ 2
    have e := L.shift_n (k := k) f (by
      intro a b
      rw [show f (a+k • b) = f a * phase (L.ι b) (L.ι m) ^ 2 by
        unfold f; rw [L.divide_sum,L.divide_period,phase_add,mul_pow],
        sq (phase (L.ι b) (L.ι m)),← phase_add',phase_even,mul_one]) x
    have step (a) : f (a+x) = f a * f x := by simp only [f,divide_sum,phase_add,mul_pow]
    simp only [step,← Finset.sum_mul] at e
    exact (mul_eq_zero.mp (show (∑ u, f (L.nth k u)) * (f x-1) = 0 by
      rw [mul_sub,mul_one,e,sub_self])).resolve_right (sub_ne_zero.mpr hx)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.orthogonality
