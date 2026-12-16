module

public import EllipticDeligneOrientation
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Astra 6.2. A rational intertwiner that preserves all local integral
lattices in both directions is an actual unimodular integral intertwiner. -/
noncomputable section
namespace EllipticLocalLatticeGlue
open EllipticFrobeniusForms EllipticDeligneObjects EllipticDeligneOrientation
open Matrix
open scoped Matrix
set_option maxHeartbeats 9000000
set_option maxRecDepth 11000

abbrev RMatrix := Matrix (Fin 2) (Fin 2) ℚ

def rational (M : MatrixTwo) : RMatrix := (entries M).map (Int.castRingHom ℚ)

def IntegralAt (ℓ : ℕ) (M : RMatrix) : Prop :=
  ∀ i j, ¬ℓ∣(M i j).den

/-- The rational basis change induced by an isomorphism between two physical
prime-to-p quotients, with all local integrality conditions stated by prime. -/
structure LocalChange (p : ℕ) (A B : MatrixTwo) where
  map : RMatrix
  inverse : RMatrix
  inverse_right : map*inverse=1
  commutes : rational A*map=map*rational B
  away : ∀ ℓ : ℕ,ℓ.Prime → ℓ≠p → IntegralAt ℓ map ∧ IntegralAt ℓ inverse
  atPrime : IntegralAt p map ∧ IntegralAt p inverse

def integer (M : RMatrix) : MatrixTwo :=
  ⟨(M 0 0).num,(M 0 1).num,(M 1 0).num,(M 1 1).num⟩

lemma exact_integer (M : RMatrix) (allLocal : ∀ ℓ : ℕ,ℓ.Prime → IntegralAt ℓ M) :
    rational (integer M)=M := by
  have each (i j : Fin 2) : ((M i j).num:ℚ)=M i j := by
    apply Rat.coe_int_num_of_den_eq_one
    by_contra h
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd h
    exact allLocal r rp i j rd
  ext i j
  fin_cases i <;> fin_cases j
  · exact each 0 0
  · exact each 0 1
  · exact each 1 0
  · exact each 1 1

lemma atAll {p : ℕ} {A B : MatrixTwo} (L : LocalChange p A B)
    (ℓ : ℕ) (hp : ℓ.Prime) : IntegralAt ℓ L.map ∧ IntegralAt ℓ L.inverse := by
  by_cases e : ℓ=p
  · subst ℓ
    exact L.atPrime
  · exact L.away ℓ hp e

lemma rational_mul (A B : MatrixTwo) :
    rational (EllipticFrobeniusForms.mul A B)=rational A*rational B := by
  rw [rational,multiplication,Matrix.map_mul]
  rfl

lemma rational_inj : Function.Injective rational := by
  intro A B e
  apply MatrixTwo.ext
  · exact Int.cast_injective (α:=ℚ) (congrFun (congrFun e 0) 0)
  · exact Int.cast_injective (α:=ℚ) (congrFun (congrFun e 0) 1)
  · exact Int.cast_injective (α:=ℚ) (congrFun (congrFun e 1) 0)
  · exact Int.cast_injective (α:=ℚ) (congrFun (congrFun e 1) 1)

lemma det_rational (A : MatrixTwo) :
    (rational A).det=(EllipticFrobeniusForms.det A:ℚ) := by
  rw [Matrix.det_fin_two]
  change (A.a:ℚ)*(A.d:ℚ)-(A.b:ℚ)*(A.c:ℚ)=_
  unfold EllipticFrobeniusForms.det
  push_cast
  rfl

/-- All the local conditions produce the literal integral conjugating matrix. -/
def integralChange {p : ℕ} {A B : MatrixTwo} (L : LocalChange p A B) : Iso A B := by
  let S:=integer L.map
  let T:=integer L.inverse
  have eS : rational S=L.map := exact_integer _ (fun ℓ hl=>(atAll L ℓ hl).1)
  have eT : rational T=L.inverse := exact_integer _ (fun ℓ hl=>(atAll L ℓ hl).2)
  have one := congrArg Matrix.det L.inverse_right
  change (L.map*L.inverse).det=(1:RMatrix).det at one
  rw [←eS,←eT,Matrix.det_mul,det_rational,det_rational,Matrix.det_one] at one
  have st : EllipticFrobeniusForms.det S*EllipticFrobeniusForms.det T=1 := by exact_mod_cast one
  have su : IsUnit (EllipticFrobeniusForms.det S) := IsUnit.of_mul_eq_one _ st
  have sg := Int.isUnit_iff.mp su
  have e : EllipticFrobeniusForms.mul A S=EllipticFrobeniusForms.mul S B := by
    apply rational_inj
    rw [rational_mul,rational_mul,eS,L.commutes]
  exact ⟨S,sg,e⟩

/-- Gluing preserves the original literal rational matrix. -/
theorem integral_exact {p : ℕ} {A B : MatrixTwo} (L : LocalChange p A B) :
    rational (integralChange L).1=L.map :=
  exact_integer _ (fun ℓ hl=>(atAll L ℓ hl).1)

end EllipticLocalLatticeGlue
set_option linter.hashCommand false in
#print axioms EllipticLocalLatticeGlue.integralChange
