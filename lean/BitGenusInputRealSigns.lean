module

public import BitGenusInputNarrowClasses
public import LPPStarkGeometry
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Sign

@[expose] public section

/-! Astra 6.2. The narrow correction for the actual trace order is
the index of its unit signatures inside the field signatures. -/
noncomputable section
namespace BitGenusInputRealSigns
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPActualIdealClassGroups BitGenusInputNarrowClasses
set_option autoImplicit false
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "K" => TraceOrder a b
local notation "E" => K →ₐ[ℚ] ℂ

def evaluation (e : E) : K →+* ℝ where
  toFun x := (e x).re
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp [Complex.mul_re,LPPStarkGeometry.allReal R e x]

def signature : Kˣ →* (E → SignTypeˣ) where
  toFun u e := Units.map ((signHom : ℝ →*₀ SignType).toMonoidHom.comp (evaluation R e).toMonoidHom) u
  map_one' := by funext e; exact map_one _
  map_mul' u v := by funext e; exact map_mul _ u v

theorem positive_kernel : (signature R).ker = totallyPositive a b := by
  ext u
  constructor
  · intro hu e
    have h := congrArg Units.val (congrFun (show signature R u=1 from hu) e)
    exact ⟨sign_eq_one_iff.mp h,LPPStarkGeometry.allReal R e _⟩
  · intro hu
    change signature R u=1
    funext e
    exact Units.ext (sign_pos (hu e).1)

theorem narrow_via_signatures : Nat.card (NarrowPicard a b) =
    (((fieldUnitsOfOrder a b).range.map (signature R)).relIndex (signature R).range) *
      Nat.card (ordinaryClasses a b) := by
  rw [narrow_class_number,←positive_kernel R,sup_comm,←Subgroup.comap_map_eq,Subgroup.index_comap]

theorem signature_space_card : Nat.card (E → SignTypeˣ) = 4 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,AlgHom.card,finrankTrace]
  exact congrArg (fun n : ℕ => n^2) (by decide : Fintype.card SignTypeˣ = 2)

end BitGenusInputRealSigns
set_option linter.hashCommand false in
#print axioms BitGenusInputRealSigns.narrow_via_signatures
