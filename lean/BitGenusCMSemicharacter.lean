module

public import BitGenusCMLocalTests

@[expose] public section

/-! Self-duality represents every sign character by the pairing with a period. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


theorem sign_dual (L : Periods M) (c : M → ℂ) (add : ∀ x y, c (x+y) = c x * c y)
    (unit : ∀ x, c x * c x = 1) :
    ∃ b : M, ∀ m, c m = phase (L.ι m) (L.ι b) := by
  have z : c 0 = 1 := by simpa using (add 0 0).trans (unit 0)
  have neg (x) : c (-x) = (c x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← add,neg_add_cancel,z]
  have ex (i : Fin 4) : ∃ n : ℤ, c (L.basis i) = (-1:ℂ)^n := by
    rcases sq_eq_one_iff.mp (show c (L.basis i)^2 = 1 by rw [sq,unit]) with h|h
    · exact ⟨0,by rw [h,zpow_zero]⟩
    · exact ⟨1,by rw [h,zpow_one]⟩
  choose r hr using ex
  let b := L.dual.symm (L.basis.constr ℤ r)
  let H : AddSubgroup M := {
    carrier := {m | c m = phase (L.ι b) (L.ι m)}
    zero_mem' := by simp [z]
    add_mem' := by
      intro x y hx hy
      change c _ = _
      rw [add,map_add,phase_add',show c x = _ from hx,show c y = _ from hy]
    neg_mem' := by
      intro x hx
      change c _ = _
      rw [neg,map_neg,phase_neg',show c x = _ from hx] }
  have all (m : M) : c m = phase (L.ι b) (L.ι m) := by
    change m ∈ H
    rw [← L.basis.sum_repr m]
    apply H.sum_mem
    intro i _
    apply H.zsmul_mem
    change c (L.basis i) = phase _ _
    rw [phase_period,hr]
    simp [b]
  refine ⟨b,fun m => ?_⟩
  rw [phase_swap,← all]
  exact eq_inv_of_mul_eq_one_left (unit m)

namespace Similitude
variable {p : ℕ} (S : L.Similitude p)

def onPeriod (m : M) := (S.period m).choose

theorem onPeriod_eq (m : M) : S.A (L.ι m) = L.ι (S.onPeriod m) := (S.period m).choose_spec

theorem onPeriod_add (x y : M) : S.onPeriod (x+y) = S.onPeriod x + S.onPeriod y := by
  apply L.injective
  rw [map_add,← onPeriod_eq,← onPeriod_eq,← onPeriod_eq,map_add,map_add]

theorem sign_ratio (ε : Characteristic) :
    ∃ b, ∀ m, L.χ ε (S.onPeriod m) = L.χ ε m ^ p * phase (L.ι m) (L.ι b) := by
  let c (m : M) := L.χ ε (S.onPeriod m) * L.χ ε m ^ p
  have unit (x) : L.χ ε x ^ p * L.χ ε x ^ p = 1 := by rw [← mul_pow,L.χ_sq,one_pow]
  have sqc (x) : c x * c x = 1 := by
    unfold c
    rw [mul_mul_mul_comm,L.χ_sq,unit,one_mul]
  have add (x y) : c (x+y) = c x * c y := by
    unfold c
    rw [onPeriod_add,χ_add,χ_add,← phase_period,← phase_period,← S.onPeriod_eq,← S.onPeriod_eq,
      S.phase_scale,mul_pow,mul_pow]
    have e : phase (L.ι x) (L.ι y)^p * phase (L.ι x) (L.ι y)^p = 1 := by
      rw [← mul_pow,← phase_add',phase_even,one_pow]
    linear_combination L.χ ε (S.onPeriod x) * L.χ ε (S.onPeriod y) *
      L.χ ε x ^ p * L.χ ε y ^ p * e
  obtain ⟨b,hb⟩ := sign_dual L c add sqc
  refine ⟨b,fun m => ?_⟩
  rw [← hb]
  unfold c
  rw [mul_left_comm,unit,mul_one]
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.sign_ratio
