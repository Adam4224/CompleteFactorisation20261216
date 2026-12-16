module

public import BitGenusCMPhase

@[expose] public section

/-! Representatives and character orthogonality for the period lattice modulo two. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)


def code : M →+ Characteristic where
  toFun x i := L.basis.coord i x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def rep (t : Characteristic) := ∑ i, ((t i).val:ℤ) • L.basis i

@[simp] theorem rep_zero : L.rep 0 = 0 := by simp [rep]

@[simp] theorem code_rep (t : Characteristic) : L.code (L.rep t) = t := by
  funext i
  change (L.basis.coord i (L.rep t) : ZMod 2) = _
  simp [rep,map_sum,Basis.coord_apply,Finsupp.single_apply]

theorem code_zero (x : M) : L.code x = 0 ↔ ∃ b, x = b+b := by
  constructor
  · intro h
    have d (i) : (2 : ℤ) ∣ L.basis.coord i x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun h i)
    choose k hk using d
    refine ⟨∑ i, k i • L.basis i,?_⟩
    conv_lhs => rw [← L.basis.sum_repr x]
    simp_rw [← Basis.coord_apply,hk,two_mul,add_smul,Finset.sum_add_distrib]
  · rintro ⟨b,rfl⟩
    rw [map_add]
    funext i
    simp only [Pi.add_apply,Pi.zero_apply,← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

theorem code_eq {x y : M} : L.code x = L.code y ↔ ∃ b, x = y+(b+b) := by
  rw [← sub_eq_zero,← map_sub,L.code_zero]
  simp only [sub_eq_iff_eq_add',add_comm y]

theorem sum_shift (F : M → ℂ) (h : ∀ m b, F (m+(b+b)) = F m) (x : M) :
    ∑ t, F (L.rep t+x) = ∑ t, F (L.rep t) := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (L.code x)) (fun t => F (L.rep t)))
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨b,hb⟩ := L.code_eq.mp (show L.code (L.rep t+x) =
      L.code (L.rep (t+L.code x)) by simp)
  exact (congrArg F hb).trans (h _ _)

theorem sum_phase (t : Characteristic) :
    ∑ u, phase (L.ι (L.rep t)) (L.ι (L.rep u)) = if t = 0 then 16 else 0 := by
  split
  · next h => subst t; simp [Characteristic,ZMod.card]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := Function.ne_iff.mp h
    have e : phase (L.ι (L.rep t)) (L.ι (L.test i)) = -1 := by
      rw [phase_swap,phase_period,test,LinearEquiv.apply_symm_apply,← sign_int]
      change (sign (L.code (L.rep t) i))⁻¹ = _
      simp [L.code_rep,sign,hi]
    have s := L.sum_shift (fun x => phase (L.ι (L.rep t)) (L.ι x))
      (by intro m b; rw [map_add,map_add,phase_add',phase_even,mul_one]) (L.test i)
    simp only [map_add,phase_add',e,mul_neg_one,Finset.sum_neg_distrib] at s
    exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp s.symm))).resolve_left
      (by norm_num : (2:ℂ) ≠ 0)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.sum_phase
