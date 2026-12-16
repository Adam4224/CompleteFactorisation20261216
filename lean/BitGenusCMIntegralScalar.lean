module

public import BitGenusCMCyclicTest
public import BitGenusRosatiBound

@[expose] public section

/-! One scalar, its integral lattice map, and the maps it induces on both quotients. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} {I J L : Pairs p a b} {c d : CM p a b}
open LPPNativeDeligne BitGenusRosati LPPWeilBox

def Sends (I J : Pairs p a b) (c : CM p a b) := ∀ x : I.1.ideal, c*x.val ∈ J.1.ideal

namespace Sends
variable (h : Sends I J c)

def lattice : Hom I J where
  toFun x := ⟨_,h x⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

def quotient : ambient I →ₗ[ℤ] ambient J :=
  (I.1.ideal.restrictScalars ℤ).mapQ _ (LinearMap.mulLeft ℤ c) (fun x m => h ⟨x,m⟩)

theorem value (z : CM p a b) : h.quotient (residue I z) = residue J (c*z) := rfl

theorem commute (n : ℕ) (x : ambient I) :
    h.quotient ((ambientF I ^ n) x) = (ambientF J ^ n) (h.quotient x) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x
  change h.quotient ((ambientF I ^ n) (residue I z)) = (ambientF J ^ n) (h.quotient (residue I z))
  rw [pow_residue,value,value,pow_residue,mul_left_comm]

def induced : A I →+ A J where
  toFun x := ⟨h.quotient x.val,by
    obtain ⟨n,hn,e⟩ := x.property
    exact ⟨n,hn,by rw [← h.commute,e]⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem power (n : ℕ) (x : A I) :
    h.induced ((F I)^[n] x) = (F J)^[n] (h.induced x) := by
  apply Subtype.ext
  rw [iterate_val]
  change h.quotient ((F I)^[n] x).val = _
  rw [iterate_val,h.commute];rfl

theorem intertwines (n : ℕ) : Intertwines h.lattice n := by
  intro x
  apply Subtype.ext
  change c*((integral I ^ n) x).val = ((integral J ^ n) (h.lattice x)).val
  rw [integral,integral,coe_pow,coe_pow,mul_left_comm];rfl

theorem comp (g : Sends J L d) (h : Sends I J c) : Sends I L (d*c) :=
  fun x => by rw [mul_assoc];exact g (h.lattice x)

theorem zsmul (m : ℤ) (h : Sends I J c) : Sends I J (m • c) :=
  fun x => by rw [smul_mul_assoc];exact J.1.ideal.toAddSubgroup.zsmul_mem (h x) _

theorem root (I : Pairs p a b) (k : ℕ) : Sends I I (rationalRoot p a b ^ k) :=
  fun x => by rw [← coe_pow I.1];exact Subtype.property _

theorem natural (m : ℕ) (h : ∀ x : I.1.ideal, m • x.val ∈ J.1.ideal) : Sends I J m :=
  fun x => by rw [← nsmul_eq_mul];exact h x

theorem fraction_val {n : ℕ} (z : I.1.ideal) :
    h.quotient (fraction I n z) = fraction J n (h.lattice z) := by
  change residue J (c*((n:ℚ)⁻¹ • z.val)) = residue J ((n:ℚ)⁻¹ • (c*z.val))
  rw [mul_smul_comm]

theorem dyadic_val (R : Regular p a b) (odd : Odd p) (r : ℕ) (z : I.1.ideal) :
    h.induced (dyadic I R odd r z) = dyadic J R odd r (h.lattice z) :=
  Subtype.ext (h.fraction_val z)

end Sends
end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.Sends.dyadic_val
