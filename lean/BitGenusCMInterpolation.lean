module

public import BitGenusCMLeading

@[expose] public section

/-! A finite independent family of functions admits an invertible evaluation matrix. -/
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


theorem interpolation {K X I : Type} [Field K] [Fintype I] {F : I → X → K}
    (li : LinearIndependent K F) :
    ∃ (J : Type) (_ : Fintype J) (x : J → X) (c : J → I → K),
      Fintype.card I = Fintype.card J ∧
      ∀ i j, (∑ k, c i k * F k (x j)) = if i = j then 1 else 0 := by
  let W (x : X) (i : I) := F i x
  obtain ⟨J,x,_,e,h⟩ := exists_linearIndependent' K W
  let := h.finite
  let := Fintype.ofFinite J
  let A : (I → K) →ₗ[K] (J → K) := {
    toFun := fun c j => ∑ i, c i * F i (x j)
    map_add' := by intro a b; ext j; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro s a; ext j; simp [Finset.mul_sum,mul_assoc] }
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro c hc
    have f : ∑ i, c i • F i = 0 := by
      funext y
      have hy : W y ∈ Submodule.span K (Set.range (W ∘ x)) := by
        rw [e]
        exact Submodule.subset_span (Set.mem_range_self _)
      let l : (I → K) →ₗ[K] K := {
        toFun := fun w => ∑ i, c i * w i
        map_add' := by intro a b; simp [mul_add,Finset.sum_add_distrib]
        map_smul' := by intro s a; simp [Finset.mul_sum,mul_left_comm] }
      have ker : Submodule.span K (Set.range (W ∘ x)) ≤ LinearMap.ker l := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact congrFun hc j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      exact LinearMap.mem_ker.mp (ker hy)
    exact funext (Fintype.linearIndependent_iff.mp li c f)
  have card : Fintype.card I = Fintype.card J := by
    apply le_antisymm
    · simpa using LinearMap.finrank_le_finrank_of_injective inj
    · simpa using h.fintype_card_le_finrank
  have sur : Function.Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa using card)).mp inj
  choose c hc using fun i : J => sur (fun j => if i = j then 1 else 0)
  exact ⟨J,inferInstance,x,c,card,fun i j => congrFun (hc i) j⟩

theorem Grade.sub (h : L.Grade O n f) (u : L.Grade O n g) : L.Grade O n (f-g) := by
  obtain ⟨hn,F,h,rfl⟩ := h
  obtain ⟨_,G,u,rfl⟩ := u
  exact ⟨hn,_,h.minus u,image_minus h.bound u.bound⟩

theorem Grade.smul (h : L.Grade O n f) (c : κ O) : L.Grade O n (c • f) := by
  obtain ⟨hn,F,h,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := lift_scalar c
  exact ⟨hn,_,h.scale ha,image_scale h.bound ha⟩

theorem Grade.zero (L : Periods M) (O : ValuationSubring ℂ) (hn : Even n) :
    L.Grade O n 0 := ⟨hn,_,level_zero L O n,funext fun _ => red_zero O⟩

theorem Grade.sum {I : Type} (hn : Even n) (s : Finset I) {H : I → Fn L O}
    (h : ∀ i, L.Grade O n (H i)) : L.Grade O n (∑ i ∈ s, H i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Grade.zero L O hn
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using (h i).sub (ih.smul (-1))

def Normalized.Flat (N : L.Normalized O) (n : ℕ) (f : Fn L O) :=
  L.Grade O n f ∧ ∀ U : Direction N, U.op n f = 0

theorem Normalized.Flat.span {I : Type} [Fintype I] (hn : Even n) {F : I → Fn L O}
    (h : ∀ i, N.Flat n (F i)) (c : I → κ O) : N.Flat n (∑ i, c i • F i) := by
  refine ⟨Grade.sum hn _ (fun i => (h i).1.smul _),fun U => ?_⟩
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,(h i).2 U,smul_zero]

theorem Normalized.Flat.killed (h : N.Flat n f) (e : (n:κ O) = 0) (A : Ladder N) (t : Bool) :
    A.step t n f = 0 := by
  have a : (n:Fn L O) = 0 := funext fun x => by simp [e]
  rw [A.step_eq,h.2,a,mul_zero,zero_mul,zero_mul,zero_mul,sub_zero]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Flat.killed
