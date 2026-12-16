module

public import BitGenusCMPeriods

@[expose] public section

/-! Quadratic refinements of the period pairing. Summing the sixteen
semicharacters projects onto the doubled lattice. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)

theorem dual_skew (x y : M) : L.dual x y = -L.dual y x := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_neg,← L.integral,← L.integral,skew]

theorem alternating (x : M) : L.dual x x = 0 := by
  have := L.dual_skew x x
  omega

def upper : M →ₗ[ℤ] M →ₗ[ℤ] ℤ :=
  L.basis.constr ℤ (fun i => L.basis.constr ℤ
    (fun j => if i < j then L.dual (L.basis i) (L.basis j) else 0))

theorem upper_sub : L.upper - L.upper.flip = L.dual.toLinearMap := by
  apply L.basis.ext
  intro i
  apply L.basis.ext
  intro j
  change L.upper (L.basis i) (L.basis j) - L.upper (L.basis j) (L.basis i) = _
  simp only [upper,Basis.constr_basis,LinearEquiv.coe_coe]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,not_lt_of_ge h.le]
  · simp [L.alternating]
  · simp [h,not_lt_of_ge h.le,L.dual_skew (L.basis j) (L.basis i)]

theorem triangular (x y : M) : L.upper x y - L.upper y x = L.dual x y :=
  DFunLike.congr_fun (DFunLike.congr_fun L.upper_sub x) y

abbrev Characteristic := Fin 4 → ZMod 2

def sign (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

theorem sign_add (x y : ZMod 2) : sign (x+y) = sign x * sign y := by
  have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases₂ x with rfl|rfl <;> rcases cases₂ y with rfl|rfl <;>
    simp [sign,show (1:ZMod 2)+1=0 by decide]

theorem sign_int (z : ℤ) : sign z = (-1 : ℂ)^z := by
  rcases Int.even_or_odd z with h|h
  · obtain ⟨k,hk⟩ := h
    rw [Even.neg_one_zpow (show Even z from ⟨k,hk⟩)]
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr (by norm_num; omega)
    simp [sign,e]
  · rw [h.neg_one_zpow]
    have e : (z : ZMod 2) ≠ 0 := fun a => by
      have q := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp a
      obtain ⟨k,hk⟩ := h
      norm_num at q
      omega
    simp [sign,e]

def linearPart (ε : Characteristic) (x : M) : ZMod 2 :=
  ∑ i, ε i * (L.basis.coord i x : ZMod 2)

def χ (ε : Characteristic) (x : M) : ℂ := sign ((L.upper x x : ZMod 2) + L.linearPart ε x)

theorem χ_add (ε : Characteristic) (x y : M) :
    L.χ ε (x+y) = L.χ ε x * L.χ ε y * (-1:ℂ)^(L.dual x y) := by
  have lin : L.linearPart ε (x+y) = L.linearPart ε x + L.linearPart ε y := by
    simp [linearPart,map_add,mul_add,Finset.sum_add_distrib]
  have h : (L.upper (x+y) (x+y) : ZMod 2) =
      L.upper x x + L.upper y y + L.dual x y := by
    rw [← L.triangular]
    simp only [map_add,LinearMap.add_apply,Int.cast_add,Int.cast_sub]
    have two : (2 : ZMod 2) = 0 := by decide
    linear_combination (L.upper y x : ZMod 2)*two
  rw [χ,χ,χ,← sign_int,← sign_add,← sign_add,h,lin]
  congr 1
  ring

theorem χ_zero (ε : Characteristic) : L.χ ε 0 = 1 := by simp [χ,linearPart,sign]
theorem χ_sq (ε : Characteristic) (x : M) : L.χ ε x * L.χ ε x = 1 := by
  unfold χ sign
  split <;> norm_num

theorem χ_norm (ε : Characteristic) (x : M) : ‖L.χ ε x‖ = 1 := by
  unfold χ sign
  split <;> simp

theorem χ_neg (ε : Characteristic) (x : M) : L.χ ε (-x) = L.χ ε x := by
  have e := L.χ_add ε x (-x)
  rw [add_neg_cancel,L.χ_zero,map_neg,L.alternating,neg_zero,zpow_zero,mul_one] at e
  apply mul_left_cancel₀ (show L.χ ε x ≠ 0 from norm_ne_zero_iff.mp (by rw [χ_norm]; norm_num))
  exact e.symm.trans (L.χ_sq ε x).symm

theorem χ_twice (ε : Characteristic) (x : M) : L.χ ε (x+x) = 1 := by
  rw [L.χ_add,L.χ_sq,L.alternating,zpow_zero,one_mul]

theorem χ_sum (x : M) :
    ∑ ε : Characteristic, L.χ ε x = if ∃ y, x = y+y then (16:ℂ) else 0 := by
  split
  · next h =>
      obtain ⟨y,rfl⟩ := h
      simp [L.χ_twice,Characteristic,ZMod.card]
  · next h =>
      have nz : ∃ i, (L.basis.coord i x : ZMod 2) ≠ 0 := by
        by_contra! no
        have d (i) : (2 : ℤ) ∣ L.basis.coord i x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (no i)
        choose k hk using d
        apply h
        refine ⟨∑ i, k i • L.basis i,?_⟩
        conv_lhs => rw [← L.basis.sum_repr x]
        simp_rw [← Basis.coord_apply,hk,two_mul,add_smul,Finset.sum_add_distrib]
      obtain ⟨j,hj⟩ := nz
      let δ : Characteristic := Pi.single j 1
      have flip (ε : Characteristic) : L.χ (δ+ε) x = -L.χ ε x := by
        have e : L.linearPart (δ+ε) x = (L.basis.coord j x : ZMod 2) + L.linearPart ε x := by
          simp [linearPart,δ,Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul]
        rw [χ,χ,e,add_left_comm,sign_add,show sign (L.basis.coord j x) = -1 from by unfold sign; split <;> first | contradiction | rfl,
          neg_one_mul]
      have s := Equiv.sum_comp (Equiv.addLeft δ) (fun ε => L.χ ε x)
      simp only [Equiv.coe_addLeft,flip,Finset.sum_neg_distrib] at s
      exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp s.symm))).resolve_left
        (by norm_num : (2:ℂ) ≠ 0)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.χ_sum
