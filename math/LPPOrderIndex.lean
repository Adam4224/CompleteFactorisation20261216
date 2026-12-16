module

public import LPPIntegerLatticeIndex
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

/-! Astra 6.2. Actual integer-ring index and signed-discriminant comparison
for a full-rank embedded order. -/
noncomputable section
namespace LPPOrderIndex
open NumberField
open scoped BigOperators Matrix
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

section Index
variable {A K : Type*} [CommRing A] [Field K] [NumberField K]

def intoIntegers (B : Module.Basis (Fin d) ℤ A) (f : A →+* K) : A →ₐ[ℤ] 𝓞 K := by
  letI := Module.Finite.of_basis B
  exact f.toIntAlgHom.codRestrict (integralClosure ℤ K)
    (fun x => (Algebra.IsIntegral.isIntegral (R:=ℤ) x).map f.toIntAlgHom)

theorem coe_into (B : Module.Basis (Fin d) ℤ A) (f : A →+* K) (x : A) :
    algebraMap (𝓞 K) K (intoIntegers B f x)=f x := rfl

theorem into_injective (B : Module.Basis (Fin d) ℤ A) (f : A →+* K)
    (inj : Function.Injective f) : Function.Injective (intoIntegers B f) := by
  intro x y eq
  exact inj (congrArg (algebraMap (𝓞 K) K) eq)

def lattice (B : Module.Basis (Fin d) ℤ A) (f : A →+* K) : Submodule ℤ (𝓞 K) :=
  LinearMap.range (intoIntegers B f).toLinearMap

def wholeBasis (K : Type*) [Field K] [NumberField K] {d : ℕ}
    (rank : Module.finrank ℚ K=d) : Module.Basis (Fin d) ℤ (𝓞 K) := by
  let B := NumberField.RingOfIntegers.basis K
  let e := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis B).symm.trans ((NumberField.RingOfIntegers.rank K).trans
      (rank.trans (Fintype.card_fin d).symm)))
  exact B.reindex e

def latticeBasis (B : Module.Basis (Fin d) ℤ A) (f : A →+* K) (inj : Function.Injective f) :
    Module.Basis (Fin d) ℤ (lattice B f) :=
  B.map (LinearEquiv.ofInjective (intoIntegers B f).toLinearMap (into_injective B f inj))

def index (B : Module.Basis (Fin d) ℤ A) (f : A →+* K) : ℕ :=
  Nat.card ((𝓞 K) ⧸ (lattice B f))

theorem index_pos (B : Module.Basis (Fin d) ℤ A) (f : A →+* K) (inj : Function.Injective f)
    (rank : Module.finrank ℚ K=d) : 0 < index B f :=
  LPPIntegerLatticeIndex.count_pos (wholeBasis K rank) (latticeBasis B f inj)

theorem trace_integral (x : 𝓞 K) :
    Algebra.trace ℚ K (algebraMap (𝓞 K) K x)=(Algebra.trace ℤ (𝓞 K) x:ℚ) :=
  Algebra.trace_localization ℤ (nonZeroDivisors ℤ) x

/-- Exact discriminant identity for the quotient by the actual embedded
order, including its finite cardinality. The input trace identity is proved
on the concrete quartic and quadratic orders below the caller. -/
theorem index_discr (B : Module.Basis (Fin d) ℤ A) (f : A →+* K) (inj : Function.Injective f)
    (rank : Module.finrank ℚ K=d)
    (trace : ∀ x,Algebra.trace ℚ K (f x)=(Algebra.trace ℤ A x:ℚ)) :
    (index B f)^2*(NumberField.discr K).natAbs=(Algebra.discr ℤ B).natAbs := by
  let C := wholeBasis K rank
  let v (i : Fin d) := intoIntegers B f (B i)
  have ev : (fun i : Fin d=>(latticeBasis B f inj i:𝓞 K))=v := by
    funext i
    change (intoIntegers B f) (B i) = v i
    rfl
  have mat : LinearMap.toMatrix (latticeBasis B f inj) C (lattice B f).subtype=C.toMatrix v := by
    ext i j
    rw [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply]
    exact congrArg (fun x : 𝓞 K=>C.repr x i) (congrFun ev j)
  have iEq : index B f=(C.toMatrix v).det.natAbs := by
    unfold index
    rw [LPPIntegerLatticeIndex.count_of_basis C (latticeBasis B f inj),mat]
  have discEq : Algebra.discr ℤ v=Algebra.discr ℤ B := by
    rw [Algebra.discr_def,Algebra.discr_def]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.traceForm_apply]
    apply (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
    change (Algebra.trace ℤ (𝓞 K) (v i * v j):ℚ)=
      (Algebra.trace ℤ A (B i * B j):ℚ)
    dsimp only [v]
    have mulEq : intoIntegers B f (B i * B j) =
        intoIntegers B f (B i) * intoIntegers B f (B j) := map_mul (intoIntegers B f) _ _
    rw [← trace_integral, ← mulEq, coe_into, trace]
  have disc := Algebra.discr_of_matrix_vecMul (A:=ℤ) (B:=𝓞 K) C (C.toMatrix v)
  rw [C.toMatrix_map_vecMul,discEq,NumberField.discr_eq_discr K C] at disc
  rw [iEq,disc,Int.natAbs_mul,Int.natAbs_pow]

end Index
end LPPOrderIndex

set_option linter.hashCommand false in
#print axioms LPPOrderIndex.index_discr
set_option linter.hashCommand false in
#print axioms LPPOrderIndex.index_pos
