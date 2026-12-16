module

public import BitGenusCMCoordinates

@[expose] public section

/-! Expand the Kummer kernel in rows and columns from arbitrary half-period orbits. -/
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

namespace Normalized
variable (N : L.Normalized O)


variable {N}
abbrev Orbit := Characteristic

def row (u : Q L) (i : Orbit) := u-L.hpoint (L.rep i)

theorem expansion_pair (T : N.Frame) (u v : Q L) :
    ∃ c : Orbit → Orbit → κ O, ∀ a b : Q L,
      N.pair a b = ∑ i, ∑ j, c i j * N.pair a (row u i) * N.pair b (row v j) := by
  let A : (Orbit → κ O) →ₗ[κ O] N.space := {
    toFun := fun z => ∑ i, z i • (⟨N.pair (row u i),N.pair_mem _⟩ : N.space)
    map_add' := by intros; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have e (z) (x) : (A z).val x = ∑ i, z i * N.pair x (row u i) := by
    simp only [A,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (z i * ·) (N.pair_comm _ _))
  have sur : A.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨f,hf⟩
    suffices ∃ z, (A z).val = f by
      obtain ⟨z,hz⟩ := this
      exact ⟨z,Subtype.ext hz⟩
    change f ∈ Submodule.span (κ O) (Set.range N.pair) at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨x,rfl⟩ := hf
      obtain ⟨c,hc⟩ := pair_span T u x
      exact ⟨c,by simpa only [A,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
        Submodule.coe_smul_of_tower,row] using hc.symm⟩
    | zero => exact ⟨0,by rw [map_zero]; rfl⟩
    | add x y _ _ h g =>
      obtain ⟨a,rfl⟩ := h
      obtain ⟨b,rfl⟩ := g
      exact ⟨a+b,by rw [map_add]; rfl⟩
    | smul r x _ h =>
      obtain ⟨a,rfl⟩ := h
      exact ⟨r • a,by rw [map_smul]; rfl⟩
  obtain ⟨B,hB⟩ := LinearMap.exists_rightInverse_of_surjective A sur
  let w (x : Q L) : N.space := ⟨N.pair x,N.pair_mem _⟩
  have r (a b) : N.pair a b = ∑ i, B (w b) i * N.pair a (row u i) := by
    rw [← e,show A (B (w b)) = w b from DFunLike.congr_fun hB (w b)]
    exact N.pair_comm _ _

  obtain ⟨D,hD⟩ := B.exists_extend
  let f (t : Orbit) (x : Q L) := B (w x) t
  have r' (b : Q L) : N.pair b = ∑ t, N.pair b (row u t) • f t := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [r b x]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  choose d hd using fun i => pair_span T v (row u i)
  have h (i b) : N.pair b (row u i) = ∑ j, d i j * N.pair b (row v j) := by
    rw [N.pair_comm,hd]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (N.pair_comm _ _)
  refine ⟨fun i j => ∑ t, D (f t) i * d t j,fun a b => ?_⟩
  rw [r a b,show B (w b) = D (N.pair b) from (DFunLike.congr_fun hD (w b)).symm]
  conv_lhs => rw [r',map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  conv_lhs => simp only [show ∀ i, N.pair b (row u i) = _ from fun i => h i b,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring
end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.expansion_pair
