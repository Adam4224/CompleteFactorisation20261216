module

public import BitGenusCMHeisenberg
public import BitGenusCMGaussSum

@[expose] public section

/-! Character projection and inversion for sections on a multiple of
the period lattice. Inversion is an identity before any reduction. -/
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

variable {k : ℕ} [NeZero k]

def project (k : ℕ) [NeZero k] (ε : Characteristic) (F : V → ℂ) (z : V) :=
  ∑ t, L.χ ε (L.nth k t) * τ (L.ι (L.nth k t)) F z

theorem project_Hol (ε : Characteristic) {F : V → ℂ} (h : Hol F) :
    Hol (L.project k ε F) := Hol.sum (fun t => L.χ ε (L.nth k t)) (fun t => h.translate (L.ι (L.nth k t)))

def Fixed (k : ℕ) (F : V → ℂ) : Prop := ∀ b : M, τ (k • L.ι b) F = F

omit [NeZero k] in
theorem even_period (hk : Even k) (a b : M) :
    phase (L.ι a) (k • L.ι b) = 1 := by
  obtain ⟨d,hd⟩ := hk
  rw [hd,add_smul,← map_nsmul,phase_even]

omit [NeZero k] in
theorem χ_even (hk : Even k) (ε : Characteristic) (a b : M) :
    L.χ ε (a + k • b) = L.χ ε a := by
  obtain ⟨d,hd⟩ := hk
  rw [hd,add_smul,χ_period]

omit [NeZero k] in
theorem fixed_shift (hk : Even k) {F : V → ℂ} (h : L.Fixed k F) (a b : M) (z : V) :
    τ (L.ι (a+k • b)) F z = τ (L.ι a) F z := by
  have e := τ_mul (L.ι a) (k • L.ι b) F z
  rw [h b,L.even_period hk,one_mul] at e
  rw [map_add,map_nsmul,e]

theorem project_transform (hk : Even k) (ε : Characteristic) {F : V → ℂ}
    (h : L.Fixed k F) (a : M) (z : V) :
    τ (L.ι a) (L.project k ε F) z = L.χ ε a * L.project k ε F z := by
  have inv (m b) : L.χ ε (m+k • b) * τ (L.ι (m+k • b)) F z =
      L.χ ε m * τ (L.ι m) F z := by rw [L.χ_even hk,L.fixed_shift hk h]
  unfold project
  rw [τ]
  rw [Finset.mul_sum,← L.shift_n (k := k) (fun m => L.χ ε m * τ (L.ι m) F z) inv a,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let m := L.nth k t
  change phase (L.ι a) (-z) * (L.χ ε m * τ (L.ι m) F (z+L.ι a)) = _
  rw [mul_left_comm]
  change L.χ ε m * τ (L.ι a) (τ (L.ι m) F) z = _
  rw [τ_mul,add_comm m a,L.χ_add,map_add,← phase_period]
  linear_combination -L.χ ε m * phase (L.ι a) (L.ι m) * τ (L.ι a + L.ι m) F z * L.χ_sq ε a

theorem fixed_translate {F : V → ℂ} (h : L.Fixed k F) (n : M) :
    L.Fixed k (τ (-L.divide k n) F) := by
  intro b
  funext z
  rw [τ_comm,phase_nsmul,← phase_nsmul',smul_neg,L.divide_mul (NeZero.ne k),
    phase_neg',inv_pow,sq,← phase_add',phase_even,inv_one,one_mul,h b]

theorem inversion (ε : Characteristic) (F : V → ℂ) (z : V) :
    ∑ u, τ (L.divide k (L.nth k u))
      (L.project k ε (τ (-L.divide k (L.nth k u)) F)) z = (k:ℂ)^4 * F z := by
  have step (a : V) : τ a (L.project k ε (τ (-a) F)) z =
      ∑ t : Digits k, phase a (L.ι (L.nth k t))^2 * (L.χ ε (L.nth k t) * τ (L.ι (L.nth k t)) F z) := by
    rw [τ,project,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    let m := L.nth k t
    rw [mul_left_comm]
    change L.χ ε m * τ a (τ (L.ι m) (τ (-a) F)) z = _
    have e : τ a (τ (-a) F) = F := funext (τ_cancel a F)
    rw [τ_comm,e,mul_left_comm]
  simp_rw [step]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,orthogonality,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,nth_zero,χ_zero,map_zero,τ_zero,one_mul]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.inversion
