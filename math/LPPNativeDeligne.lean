module

public import LPPActualPicard
public import LPPPrincipalOrder
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-! Astra 6.2. The exact integral characteristic polynomial on every
actual Picard lattice of LPP II Proposition 8.2. The integer Frobenius
matrix extends to the computed multiplication action on the native
quartic field with no chosen matrix compatibility premise. -/
noncomputable section
namespace LPPNativeDeligne
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPInvertibleLattice LPPDeligneFrobenius LPPIntegralFrobenius
open LPPTraceDualLattice LPPIntegralTrace LPPWeilBox
open Polynomial Module
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000

variable {p : ℕ} {a b : ℤ}

def latticeBasis (R : Regular p a b) (I : Pairs p a b) : Basis (Fin 4) ℤ I.1.ideal := by
  have facts := freeRankFour R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  letI : Module.Free ℤ I.1.ideal := facts.1
  letI : Module.Finite ℤ I.1.ideal := facts.2.1
  let b := Free.chooseBasis ℤ I.1.ideal
  let e : Free.ChooseBasisIndex ℤ I.1.ideal ≃ Fin 4 := Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans facts.2.2)
  exact b.reindex e

def integerMatrix (R : Regular p a b) (I : Pairs p a b) : Matrix (Fin 4) (Fin 4) ℤ :=
  LinearMap.toMatrix (latticeBasis R I) (latticeBasis R I) (frobeniusI p a b I.1.ideal)

def multiplication (p : ℕ) (a b : ℤ) : Module.End ℚ (CM p a b) :=
  Algebra.lmul ℚ (CM p a b) (rationalRoot p a b)

theorem mult_on_lattice (I : Pairs p a b) (x : I.1.ideal) :
    inclusionZ p a b I.1.ideal (frobeniusI p a b I.1.ideal x)=
      multiplication p a b (inclusionZ p a b I.1.ideal x) := by
  change ((unitRoot (p:ℤ) a b • x : I.1.ideal):CM p a b)=
    rationalRoot p a b*(x:CM p a b)
  rw [Submodule.coe_smul_of_tower,Algebra.smul_def]
  rfl

theorem mult_conj (R : Regular p a b) :
    (quarticEquiv R.large R.box R.regular).toLinearEquiv.conj (frobeniusQ p a b)=multiplication p a b := by
  let e := quarticEquiv R.large R.box R.regular
  ext x
  change e ((pi p a b)*(e.symm x))=rationalRoot p a b*x
  rw [map_mul,e.apply_symm_apply]
  exact congrArg (·*x) (quarticEquivRoot R.large R.box R.regular)

theorem integral_charpoly (R : Regular p a b) (I : Pairs p a b) :
    (integerMatrix R I).charpoly=weilPolynomial p a b := by
  let f := inclusionZ p a b I.1.ideal
  letI : IsLocalizedModule ℤ⁰ f := latticeLocalization R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let B := latticeBasis R I
  let Q := B.ofIsLocalizedModule ℚ ℤ⁰ f
  have hmap : (integerMatrix R I).map (Int.castRingHom ℚ)=
      LinearMap.toMatrix Q Q (multiplication p a b) := by
    ext i j
    simp only [integerMatrix,Matrix.map_apply,LinearMap.toMatrix_apply]
    change (Int.castRingHom ℚ) (B.repr (frobeniusI p a b I.1.ideal (B j)) i)=
      Q.repr (multiplication p a b (Q j)) i
    dsimp only [Q]
    rw [Basis.ofIsLocalizedModule_apply,←mult_on_lattice,Basis.ofIsLocalizedModule_repr_apply]
    rfl
  letI : Module.Finite ℚ (CM p a b) := Module.Finite.of_basis Q
  have ch : (multiplication p a b).charpoly=Quartic p a b := by
    rw [←mult_conj R,LinearEquiv.charpoly_conj,frobeniusCharpoly R.large R.box R.regular]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [←Matrix.charpoly_map,hmap,LinearMap.charpoly_toMatrix,ch]

end LPPNativeDeligne

set_option linter.hashCommand false in
#print axioms LPPNativeDeligne.integral_charpoly
