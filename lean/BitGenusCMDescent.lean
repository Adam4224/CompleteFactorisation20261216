module

public import BitGenusCMGraded

@[expose] public section

/-! A linear graph on a subspace extends to a linear map of the ambient space. -/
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


theorem extend_graph {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (R : X → Y → Prop) (z : R 0 0)
    (sub : ∀ {a b c d}, R a b → R c d → R (a-c) (b-d))
    (scale : ∀ (s : K) {a b}, R a b → R (s • a) (s • b))
    (zero : ∀ {b}, R 0 b → b = 0) :
    ∃ D : X →ₗ[K] Y, ∀ {a b}, R a b → D a = b := by
  have add {a b c d} (h : R a b) (g : R c d) : R (a+c) (b+d) := by
    simpa using sub h (sub z g)
  have uniq {a b c} (h : R a b) (g : R a c) : b = c :=
    sub_eq_zero.mp (zero (by simpa only [sub_self] using sub h g))
  let P : Submodule K X := {
    carrier := {a | ∃ b, R a b}
    zero_mem' := ⟨0,z⟩
    add_mem' := by rintro a c ⟨b,h⟩ ⟨d,g⟩; exact ⟨_,add h g⟩
    smul_mem' := by rintro s a ⟨b,h⟩; exact ⟨_,scale s h⟩ }
  have ex (x : P) : ∃ b, R x.val b := x.property
  choose f hf using ex
  let A : P →ₗ[K] Y := {
    toFun := f
    map_add' := fun x y => uniq (hf _) (add (hf x) (hf y))
    map_smul' := fun s x => uniq (hf _) (scale s (hf x)) }
  obtain ⟨D,e⟩ := A.exists_extend
  refine ⟨D,?_⟩
  intro x y h
  let t : P := ⟨x,y,h⟩
  exact (DFunLike.congr_fun e t).trans (uniq (hf t) h)

theorem degree_zero (n : ℕ) : Degree n (fun _ => 0) := by
  rw [Degree,show weighted n (fun _ => 0) = fun _ => 0 by funext x; rw [weighted,mul_zero]]
  exact ⟨continuous_const,fun _ _ => differentiable_const _⟩

theorem level_zero (L : Periods M) (O : ValuationSubring ℂ) (n : ℕ) :
    L.Level O n (fun _ => 0) :=
  ⟨degree_zero n,fun _ _ => (mul_zero _).symm,fun _ _ => by rw [map_zero]; exact zero_le⟩

theorem D_zero (v x : V) (n : ℕ) : D n (fun _ => 0) v x = 0 := by
  simp [D,dir,weighted,shift]

theorem D_minus (h : Degree n F) (g : Degree n G) (v x : V) :
    D n (fun z => F z - G z) v x = D n F v x - D n G v x := by
  have e (z) : weighted n (shift n x (fun z => F z - G z)) z =
    weighted n (shift n x F) z - weighted n (shift n x G) z := by simp [weighted,shift,mul_sub]
  rw [D,funext e]
  exact (((Entire.has (h.shifted x) v 0).sub (Entire.has (g.shifted x) v 0)).deriv)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.extend_graph
