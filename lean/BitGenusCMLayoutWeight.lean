module

public import BitGenusCMLayout

@[expose] public section

/-! Divide by the same weight on both sheets and identify the even
quartics in the rescaled seven-dimensional space. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open BitGenusThetaSections BitGenusCurveDescent

open Polynomial
open scoped Polynomial

namespace Layout
variable {D J ord reg} {P : Chart D J ord reg} {b₀ u v : Closure p} (L : Layout P b₀ u v)

def weightMap : ((thetaSet D J ord reg).S → κ D.place.V) →ₗ[κ D.place.V]
    ((thetaSet D J ord reg).S → κ D.place.V) where
  toFun f z := L.frame.w z ^ 2 * f z
  map_add' _ _ := by funext z;rw [Pi.add_apply,mul_add];rfl
  map_smul' _ _ := by funext z; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def W := (spaceFour D J ord reg).comap L.weightMap

theorem small : Module.Finite (κ D.place.V) L.W ∧ finrank (κ D.place.V) L.W ≤ 7 := by
  let m : L.W →ₗ[κ D.place.V] spaceFour D J ord reg :=
    L.weightMap.restrict (fun _ h => h)
  have inj : Function.Injective m := by
    intro f g e
    apply Subtype.ext
    funext z
    exact mul_left_cancel₀ (pow_ne_zero 2 (L.frame.weight z))
      (congrFun (congrArg Subtype.val e) z)
  obtain ⟨fin,dim⟩ := seven D J ord reg
  exact ⟨Module.Finite.of_injective m inj,(LinearMap.finrank_le_finrank_of_injective inj).trans dim⟩

theorem quad (a b c d : Closure p) :
    (fun z => quadValue (residueEmbedding D) a b (L.q z) *
      quadValue (residueEmbedding D) c d (L.q z)) ∈ L.W := by
  have h := P.data.mul _ (L.frame.quad a b) _ (L.frame.quad c d)
  change _ ∈ P.data.toNet.E at h
  rw [P.same] at h
  apply Submodule.mem_comap.mpr
  convert (show _ ∈ spaceFour D J ord reg from h.1) using 1
  funext z
  simp only [weightMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,q]
  ring

theorem weight_flip (z) : L.frame.w ((thetaSet D J ord reg).flip z) =
    flipScale D J ord reg z * L.frame.w z := by
  let T := thetaSet D J ord reg
  have law (f) (m : f ∈ P.data.V) : f (T.flip z) = flipScale D J ord reg z * f z := by
    change _ ∈ P.data.toNet.V at m
    rw [P.same] at m
    change f ∈ netSpace D J ord reg at m
    unfold netSpace at m
    induction m using Submodule.span_induction with
    | mem f h =>
      obtain ⟨i,rfl⟩ := h
      exact (sec_flip D J ord reg z).choose_spec.2 i
    | zero => exact (mul_zero _).symm
    | add _ _ _ _ a b => rw [Pi.add_apply,a,b,Pi.add_apply,mul_add]
    | smul c _ _ a => rw [Pi.smul_apply,a,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have e : ordinate D J ord reg P.line (T.flip z) = ordinate D J ord reg P.line z :=
    (P.line.fibers z _).mpr (.inr rfl)
  unfold Reframe.w
  rw [e]
  split
  · rw [law _ P.data.den,mul_div_assoc]
  exact law _ L.frame.mem

end Layout
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Layout.weight_flip
