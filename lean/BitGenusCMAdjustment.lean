module

public import BitGenusCMFrobenius

@[expose] public section

/-! The sign correction is trivial on fixed vectors modulo two. Extending the resulting linear form gives a symmetric translate. -/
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


namespace Similitude
variable {p : ℕ} (S : L.Similitude p)

def diff : M →+ Characteristic where
  toFun b := L.code (b-S.onPeriod b)
  map_zero' := by
    have e : S.onPeriod 0 = 0 := by apply L.injective; rw [← S.onPeriod_eq,map_zero,map_zero]
    rw [e,sub_self,map_zero]
  map_add' a b := by rw [S.onPeriod_add,add_sub_add_comm,map_add]

theorem solve_signs {m : M} (odd : Odd p)
    (ratio : ∀ b, S.signs ε b = L.χ ε b ^ p * phase (L.ι b) (L.ι m)) :
    ∃ w, ∀ b, phase (L.ι b) (L.ι m) = phase (L.ι (b - S.onPeriod b)) (L.ι w) := by
  let f : M →+ ZMod 2 := {
    toFun := fun b => (L.dual b m : ZMod 2)
    map_zero' := by simp
    map_add' := by intros; simp }
  have ker (b) (hb : S.diff b = 0) : f b = 0 := by
    obtain ⟨a,e⟩ := (L.code_zero _).mp hb
    have u : b = S.onPeriod b + (a+a) := sub_eq_iff_eq_add'.mp e
    have c : S.signs ε b = L.χ ε b := (L.χ_period ε (S.onPeriod b) a).symm.trans (congrArg _ u.symm)
    have a₁ : L.χ ε b ^ p = L.χ ε b := by
      obtain ⟨k,hk⟩ := odd
      rw [hk,pow_succ,pow_mul,sq,L.χ_sq,one_pow,one_mul]
    have nz := left_ne_zero_of_mul_eq_one (L.χ_sq ε b)
    have e₁ := ratio b
    rw [c,a₁,phase_period,← sign_int] at e₁
    have r : sign (f b) = 1 := mul_left_cancel₀ nz (e₁.symm.trans (mul_one _).symm)
    by_contra ne
    norm_num [sign,ne] at r
  let R (a : Characteristic) (b : ZMod 2) := ∃ x, S.diff x = a ∧ f x = b
  have z : R 0 0 := ⟨0,map_zero _,map_zero _⟩
  have sub : ∀ {a b c d}, R a b → R c d → R (a-c) (b-d) := by
    rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨x-y,map_sub _ _ _,map_sub _ _ _⟩
  have sm : ∀ (s : ZMod 2) {a b}, R a b → R (s • a) (s • b) := by
    intro s a b h
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) s with rfl|rfl
    · simpa using z
    · simpa using h
  have ze : ∀ {b}, R 0 b → b = 0 := by rintro _ ⟨x,h,rfl⟩; exact ker x h
  obtain ⟨D,hd⟩ := extend_graph R z sub sm ze
  obtain ⟨w,hw⟩ := sign_dual L (fun x => sign (D (L.code x)))
    (fun x y => by rw [map_add,map_add,sign_add])
    (fun x => by rw [← sign_add,← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]; rfl)
  refine ⟨w,fun b => ?_⟩
  rw [← hw,phase_period,← sign_int]
  exact congrArg sign (hd (show R (S.diff b) (f b) from ⟨b,rfl,rfl⟩)).symm
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.solve_signs
