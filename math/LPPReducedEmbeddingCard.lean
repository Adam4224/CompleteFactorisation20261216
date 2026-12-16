module

public import Mathlib.Algebra.CharP.Basic
public import LPPProductFieldEmbeddings
public import LPPFiniteRingUnits
public import Mathlib.RingTheory.IntegralDomain

@[expose] public section

/-! Astra 6.2. A finite reduced ring annihilated by q has exactly
q^r elements, where r is its actual number of embeddings into the
algebraic closure of the prime field. -/
noncomputable section
namespace LPPReducedEmbeddingCard
open LPPFiniteRingUnits LPPFiniteFieldFrobeniusOrbit LPPActualFrobenius
open scoped BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 13500

variable (A : Type*) [CommRing A] [Finite A] [IsReduced A]

theorem residues_injective : Function.Injective (fieldResidues A) := by
  intro x y e
  apply sub_eq_zero.mp
  apply IsReduced.eq_zero
  apply nilpotent_iff_mem_prime.mpr
  intro J prime
  letI : J.IsPrime := prime
  letI : Finite (A ⧸ J) := Finite.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have max : J.IsMaximal := Ideal.Quotient.maximal_of_isField J (Finite.isField_of_domain _)
  exact Ideal.Quotient.eq.mp (congrFun e ⟨J,max⟩)

def residuesEquiv : A≃+*Product A :=
  RingEquiv.ofBijective (fieldResidues A) ⟨residues_injective A,residues_surject A⟩

def transport {X Y F : Type*} [CommRing X] [CommRing Y] [Field F] (e : X≃+*Y) :
    (X→+*F)≃(Y→+*F) :=
  ⟨fun f=>f.comp e.symm.toRingHom,fun f=>f.comp e.toRingHom,
    fun f=>RingHom.ext (fun x=>congrArg f (e.symm_apply_apply x)),
    fun f=>RingHom.ext (fun x=>congrArg f (e.apply_symm_apply x))⟩

theorem exact_card {q : ℕ} [Fact q.Prime] (q0 : (q:A)=0) :
    Nat.card A=q^Nat.card (A→+*Closure q) := by
  classical
  let F := Closure q
  let E := residuesEquiv A
  haveI (m : LPPFiniteRingUnits.Max A) : CharP (Residue A m) q := by
    have h : (q:Residue A m)=0 := by
      rw [←map_natCast (Ideal.Quotient.mk m.val),q0,map_zero]
    exact (CharP.ringChar_of_prime_eq_zero (Fact.out : q.Prime) h) ▸ inferInstance
  haveI (m : LPPFiniteRingUnits.Max A) : Finite (Residue A m→+*F) := finiteHom _ _
  have pow (m : LPPFiniteRingUnits.Max A) : Nat.card (Residue A m)=q^Nat.card (Residue A m→+*F) := by
    let B := Residue A m
    letI : Fintype B := Fintype.ofFinite B
    letI : Algebra (ZMod q) B := ZMod.algebra B q
    have H := Module.card_eq_pow_finrank (K:=ZMod q) (V:=B)
    change Nat.card B=q^Nat.card (B→+*Closure q)
    rw [cardHom (q:=q) B]
    rw [ZMod.card,←Nat.card_eq_fintype_card] at H
    exact H
  letI (m : LPPFiniteRingUnits.Max A) : Fintype (Residue A m) := Fintype.ofFinite _
  rw [Nat.card_congr E.toEquiv,Nat.card_congr (transport (F:=F) E)]
  change Nat.card (Product A)=q^Nat.card ((∀ m : LPPFiniteRingUnits.Max A,Residue A m)→+*F)
  rw [LPPProductFieldEmbeddings.actualCard,←Finset.prod_pow_eq_pow_sum]
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  exact Finset.prod_congr rfl (fun i _=>(Nat.card_eq_fintype_card.symm.trans (pow i)))


section Actual
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField LPPActualConductor
open LPPConductorLocalDegree

variable {p : ℕ} {a b : ℤ} {q : ℕ} [Fact q.Prime]
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

private theorem reduced_subring {T : Type*} [CommRing T] [IsReduced T] (B : Subring T) :
    IsReduced B := by
  refine ⟨fun x hx=>?_⟩
  exact Subtype.ext (IsReduced.eq_zero _ (hx.map B.subtype))

theorem actualEdge (R : Regular p a b) :
    Nat.card (PrimeReduced R q)=q^Nat.card (Edge R q) :=
  exact_card (PrimeReduced R q) (reducedCharacteristic R q)

theorem actualLeft (R : Regular p a b) :
    Nat.card (leftAlgebra R q)=q^Nat.card (Left R q) := by
  let S := leftAlgebra R q
  letI : IsReduced S := reduced_subring S
  exact exact_card S (Subtype.ext (by exact reducedCharacteristic R q))

theorem actualRight (R : Regular p a b) :
    Nat.card (rightAlgebra R q)=q^Nat.card (Right R q) := by
  let S := rightAlgebra R q
  letI : IsReduced S := reduced_subring S
  exact exact_card S (Subtype.ext (by exact reducedCharacteristic R q))

theorem actualMeet (R : Regular p a b) :
    Nat.card (↥(leftAlgebra R q ⊓ rightAlgebra R q))=
      q^Nat.card ((↥(leftAlgebra R q ⊓ rightAlgebra R q))→+*Closure q) := by
  let S := leftAlgebra R q ⊓ rightAlgebra R q
  letI : IsReduced S := reduced_subring S
  exact exact_card S (Subtype.ext (by exact reducedCharacteristic R q))

end Actual

end LPPReducedEmbeddingCard

set_option linter.hashCommand false in
#print axioms LPPReducedEmbeddingCard.exact_card

set_option linter.hashCommand false in
#print axioms LPPReducedEmbeddingCard.actualMeet
