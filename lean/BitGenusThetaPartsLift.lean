module

public import BitGenusThetaPoleZeros

@[expose] public section

/-! Prescribing the coefficients at orders 2, 4 and 5. The obstruction
records the two gaps at 1 and 3. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark Polynomial Module
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
variable {U K : Type} [Field K]
namespace Quintic

def obstruction (K : Type) [Field K] : (Fin 5 → K) →ₗ[K] (Fin 2 → K) where
  toFun v := ![v 0,v 2]
  map_add' a b := by funext i;fin_cases i <;> rfl
  map_smul' c a := by funext i;fin_cases i <;> rfl

def principal (K : Type) [Field K] : ((Fin 3 → K) × K) →ₗ[K] (Fin 5 → K) where
  toFun w := ![0,w.1 1,0,w.1 2,w.2]
  map_add' a b := by funext i;fin_cases i <;> simp
  map_smul' c a := by funext i;fin_cases i <;> simp

theorem lift_parts {V : Submodule K (U → K)}
    (f : ((Fin 3 → K) × K) →ₗ[K] V) (inj : Function.Injective f) :
    Nonempty (PrincipalParts V) := by
  obtain ⟨g,h⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have inv (x) : g (f x) = x := LinearMap.congr_fun h x
  refine ⟨(principal K).comp g,obstruction K,?_,?_⟩
  · intro v hv
    have h0 : v 0 = 0 := congrFun (LinearMap.mem_ker.mp hv) 0
    have h2 : v 2 = 0 := congrFun (LinearMap.mem_ker.mp hv) 1
    refine ⟨f (![0,v 1,v 3],v 4),?_⟩
    rw [LinearMap.comp_apply,inv]
    funext i
    fin_cases i <;> simp [principal,h0,h2]
  let z : (Fin 3 → K) × K := (![1,0,0],0)
  have ne : z ≠ 0 := fun e => one_ne_zero (congrFun (congrArg Prod.fst e) 0)
  intro eq
  have mem : f z ∈ ((principal K).comp g).ker := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,inv]
    funext i
    fin_cases i <;> rfl
  rw [eq,Submodule.mem_bot] at mem
  exact ne (inj (mem.trans (map_zero _).symm))

variable {x y : U → K} {i : U → U} (Q : Quintic x y i)
variable [Infinite K]

include Q in
theorem parts : Nonempty (PrincipalParts (pole x y 5)) := by
  have hy : y ∈ pole x y 5 :=
    ⟨0,1,.inl rfl,.inr (by simp),fun u => by simp⟩
  have inj : Function.Injective (small x y) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,c⟩ e
    obtain ⟨ha,hc⟩ := even_odd Q.cover Q.two (a := a.val) (b := fun _ => c) (fun _ => rfl)
      Q.odd (fun u => congrFun e u)
    refine Prod.ext (Subtype.ext ha) ?_
    obtain ⟨_,u,_,hu⟩ := Q.cover.many.nonempty
    exact (mul_eq_zero.mp (hc u)).resolve_right (Q.nz _ hu)
  let f := (small x y).codRestrict (pole x y 5) (fun a =>
    (pole x y 5).add_mem (Q.filtration.polynomials (by decide) a.1)
      ((pole x y 5).smul_mem a.2 hy))
  let e := (degreeLTEquiv K 3).symm.prodCongr (LinearEquiv.refl K K)
  apply lift_parts (f.comp e.toLinearMap)
  intro a b h
  exact e.injective (inj (congrArg Subtype.val h))

end Quintic
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Quintic.parts
