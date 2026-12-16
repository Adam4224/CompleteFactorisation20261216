module

public import LPPConductorLocalDegree
public import LPPFrobeniusDeterminant
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! Astra 6.2. The genuine graph vertices and edges in the Frobenius
proof of LPP II 5.6: embeddings of the actual reduced local A, B and C
into the algebraic closure of the residue field. -/
noncomputable section
namespace LPPActualFrobenius
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField
open LPPCMMajorOrder LPPActualConductor LPPConductorLocalDegree LPPReducedIntersection
open LPPFrobeniusGraph Polynomial
open scoped Polynomial
set_option maxHeartbeats 11000000
set_option maxRecDepth 16500
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 250

theorem finiteHom (A F : Type*) [CommRing A] [Finite A] [Field F] : Finite (A→+*F) := by
  classical
  have h (x : A) : ∃ i j : ℕ,x^i=x^j ∧ i≠j :=
    Function.not_injective_iff.mp (not_injective_infinite_finite (fun n : ℕ=>x^n))
  choose i j eq ne using h
  let f (x : A) : F[X] := X^(i x)-X^(j x)
  have f0 (x : A) : f x≠0 := by
    intro e
    have E := congrArg (fun P : F[X]=>P.coeff (i x)) e
    have bad : (1:F)=0 := by
      simp [f,coeff_X_pow,ne x,Ne.symm (ne x)] at E
    exact one_ne_zero bad
  have hf (x : A) (g : A→+*F) : g x ∈ (f x).roots := by
    apply (Polynomial.mem_roots (f0 x)).mpr
    change (f x).eval (g x)=0
    simp only [f,eval_sub,eval_pow,eval_X,sub_eq_zero]
    simpa only [map_pow] using congrArg g (eq x)
  let P (x : A) := ((f x).roots).toFinset
  let enc : (A→+*F) → ∀ x : A, P x :=
    fun g x=>⟨g x,Multiset.mem_toFinset.mpr (hf x g)⟩
  exact Finite.of_injective enc (fun g g' e=>RingHom.ext (fun x=>congrArg Subtype.val (congrFun e x)))

def postPerm {T F : Type*} [CommRing T] [Field F] (E : F≃+*F) : Equiv.Perm (T→+*F) where
  toFun f := E.toRingHom.comp f
  invFun f := E.symm.toRingHom.comp f
  left_inv f := RingHom.ext (fun x=>E.symm_apply_apply (f x))
  right_inv f := RingHom.ext (fun x=>E.apply_symm_apply (f x))

section Physical
variable {p : ℕ} {a b : ℤ} {q : ℕ} [Fact q.Prime]
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

abbrev Closure (q : ℕ) [Fact q.Prime] := AlgebraicClosure (ZMod q)

local instance closureChar : CharP (Closure q) q :=
  charP_of_injective_algebraMap' (ZMod q) (A := Closure q) q

abbrev PrimeReduced (R : Regular p a b) (q : ℕ) := Reduced (Primary R q)

def leftAlgebra (R : Regular p a b) (q : ℕ) : Subring (PrimeReduced R q) :=
  (realIntegers R).map (primaryReduction R q)

def rightAlgebra (R : Regular p a b) (q : ℕ) : Subring (PrimeReduced R q) :=
  (fullResidues R).map (primaryReduction R q)

abbrev Edge (R : Regular p a b) (q : ℕ) [Fact q.Prime] := PrimeReduced R q→+*Closure q

abbrev Left (R : Regular p a b) (q : ℕ) [Fact q.Prime] := leftAlgebra R q→+*Closure q

abbrev Right (R : Regular p a b) (q : ℕ) [Fact q.Prime] := rightAlgebra R q→+*Closure q

def actualGraph (R : Regular p a b) : Incidence (Edge R q) (Left R q) (Right R q) where
  left f := f.comp (leftAlgebra R q).subtype
  right f := f.comp (rightAlgebra R q).subtype

def actualFrobenius (R : Regular p a b) : Automorphism (actualGraph (q:=q) R) where
  edge := postPerm (frobeniusEquiv (Closure q) q)
  left := postPerm (frobeniusEquiv (Closure q) q)
  right := postPerm (frobeniusEquiv (Closure q) q)
  left_eq _ := rfl
  right_eq _ := rfl

instance finiteReduced (R : Regular p a b) : Finite (PrimeReduced R q) := by
  letI := quotientFinite R
  exact Finite.of_surjective (primaryReduction R q)
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)

instance finiteEdge (R : Regular p a b) : Finite (Edge R q) := finiteHom _ _
instance finiteLeft (R : Regular p a b) : Finite (Left R q) := finiteHom _ _
instance finiteRight (R : Regular p a b) : Finite (Right R q) := finiteHom _ _

theorem graphFactor (R : Regular p a b) :
    ∃ w : Multiset ℂ,
      Multiset.card w=Module.finrank ℂ
        ((Edge R q→ℂ) ⧸ LinearMap.range (difference (K:=ℂ) (actualGraph (q:=q) R))) ∧
      (∀ z∈w,‖z‖=1) ∧
      ∀ (t : ℂ) (_ : t≠0),
        LinearMap.det (1-t • action (K:=ℂ) (actualFrobenius (q:=q) R))=
          (w.map fun z=>1-t*z).prod := by
  letI : Fintype (Edge R q) := Fintype.ofFinite _
  exact LPPFrobeniusSpectrum.graphFactor (actualGraph (q:=q) R) (actualFrobenius (q:=q) R)

end Physical
end LPPActualFrobenius

set_option linter.hashCommand false in
#print axioms LPPActualFrobenius.finiteHom
set_option linter.hashCommand false in
#print axioms LPPActualFrobenius.graphFactor
