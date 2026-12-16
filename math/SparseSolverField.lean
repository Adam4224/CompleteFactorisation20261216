module

public import SparseFiniteSolver
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Astra 6.2. Solver field arithmetic uses the polynomial quotient
of exact binary degree k. Every k-bit tuple is one field element. -/
noncomputable section
namespace SparseSolverField
open Polynomial SparseFiniteSolver
open Module (Basis)
open scoped Classical Polynomial

def width (m : ℕ) : ℕ := Nat.clog 2 (64*m^2)

theorem width_pos {m : ℕ} (pos : 0<m) : 0<width m := by
  apply Nat.clog_pos (by decide : 1<2)
  have above : 1≤m^2 := Nat.one_le_pow _ _ pos
  omega

theorem width_bound (m : ℕ) : 64*m^2≤2^(width m) :=
  Nat.le_pow_clog (by decide : 1<2) _

structure Seed (k : ℕ) where
  f : (ZMod 2)[X]
  monic : f.Monic
  irred : Irreducible f
  exactDegree : f.natDegree=k

theorem hasSeed {k : ℕ} (pos : 0<k) : Nonempty (Seed k) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 k
  obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) E
  have integral : IsIntegral (ZMod 2) a := Algebra.IsIntegral.isIntegral a
  have deg := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) a).mp ha
  exact ⟨⟨minpoly (ZMod 2) a,minpoly.monic integral,minpoly.irreducible integral,
    deg.trans (GaloisField.finrank 2 pos.ne')⟩⟩

namespace Seed
variable {k : ℕ} (s : Seed k)

abbrev Scalar : Type := AdjoinRoot s.f

instance scalarField : Field s.Scalar := by
  letI : Fact (Irreducible s.f) := ⟨s.irred⟩
  infer_instance

instance scalarAlgebra : Algebra (ZMod 2) s.Scalar := inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot s.f))

def basis : Basis (Fin k) (ZMod 2) s.Scalar :=
  (AdjoinRoot.powerBasis' s.monic).basis.reindex (finCongr ((AdjoinRoot.powerBasis'_dim s.monic).trans s.exactDegree))

abbrev Bits (k : ℕ) := Fin k → ZMod 2

def codec : Bits k ≃ s.Scalar := s.basis.equivFun.symm.toEquiv

instance scalarFinite : Fintype s.Scalar := Fintype.ofEquiv _ s.codec

theorem cardinality : Fintype.card s.Scalar=2^k := by
  rw [←Fintype.card_congr s.codec,Fintype.card_fun,Fintype.card_fin,ZMod.card]

abbrev Tape (k : ℕ) (R C : Type) := ((R→Bits k)×(C→Bits k))×((R→Bits k)×(R→Bits k))

def tapeCodec (R C : Type) : Tape k R C ≃ Seeds R C s.Scalar :=
  (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl R) s.codec) (Equiv.arrowCongr (Equiv.refl C) s.codec)).prodCongr
    ((Equiv.arrowCongr (Equiv.refl R) s.codec).prodCongr (Equiv.arrowCongr (Equiv.refl R) s.codec))

end Seed
end SparseSolverField
#print axioms SparseSolverField.hasSeed
#print axioms SparseSolverField.Seed.cardinality
