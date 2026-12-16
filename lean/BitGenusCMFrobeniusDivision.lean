module

public import BitGenusCMGridScalar

@[expose] public section

/-! After a common Frobenius iterate, a multiple on the periodic quotient
is already divisible as an integral linear map. -/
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
open LPPIntegralFrobenius LPPIntegralTrace LPPPrincipalLattice
variable (R : Regular p a b) {m : ℕ}

theorem lattice_cancel (I : Pairs p a b) (hm : 0 < m) :
    Function.Injective (fun x : I.1.ideal => m • x) := by
  intro x y e
  apply Subtype.ext
  apply smul_right_injective (CM p a b) (show (m:ℚ) ≠ 0 by positivity)
  dsimp only
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  exact congrArg Subtype.val e

theorem divide_hom (hm : 0 < m) (f : Hom I J) (h : ∀ x, ∃ y : J.1.ideal, m • y = f x) :
    ∃ g : Hom I J, ∀ x, m • g x = f x := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_add' := fun x y => lattice_cancel J hm (by
             dsimp only;rw [hg,smul_add,hg,hg,map_add])
           map_smul' := fun c x => lattice_cancel J hm (by
             dsimp only [RingHom.id_apply];rw [hg,smul_comm m,hg,map_smul]) },hg⟩

include R in
theorem common_return (I : Pairs p a b) (hm : 0 < m) :
    ∃ k : ℕ, ∀ x : ambient I, m • x = 0 → (ambientF I ^ k) x ∈ periodic (ambientF I) := by
  let : Finite (Killed (ambient I) m) := (Nat.card_ne_zero.mp
    (by rw [ambient_grid I hm R];positivity)).2
  let : Fintype (Killed (ambient I) m) := Fintype.ofFinite _
  choose k hk using fun x : Killed (ambient I) m => eventual I R hm x.val x.property
  exact ⟨Finset.univ.sup k,fun x hx =>
    later I x (hk ⟨x,hx⟩) (Finset.le_sup (Finset.mem_univ _))⟩

theorem frac_power (I : Pairs p a b) (m k : ℕ) (x : I.1.ideal) :
    fraction I m ((integral I ^ k) x) = (ambientF I ^ k) (fraction I m x) := by
  change residue I ((m:ℚ)⁻¹ • ((integral I ^ k) x).val) =
    (ambientF I ^ k) (residue I ((m:ℚ)⁻¹ • x.val))
  rw [integral,coe_pow,pow_residue,mul_smul_comm]

include R in
theorem Sends.frob_division (h : Sends I J c) (hm : 0 < m)
    (kill : ∀ z, m • z = 0 → h.induced z = 0) :
    ∃ (k : ℕ) (g : Hom I J), ∀ x, m • g x = h.lattice ((integral I ^ k) x) := by
  obtain ⟨k,t⟩ := common_return R I hm
  refine ⟨k,divide_hom hm (h.lattice.comp (integral I ^ k)) ?_⟩
  intro x
  have p : fraction I m ((integral I ^ k) x) ∈ periodic (ambientF I) := by
    rw [frac_power];exact t _ (frac_killed I hm x)
  have e := kill ⟨_,p⟩ (Subtype.ext (frac_killed I hm _))
  apply (frac_zero J hm _).mp
  rw [LinearMap.comp_apply,← h.fraction_val]
  exact congrArg Subtype.val e

end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.Sends.frob_division
