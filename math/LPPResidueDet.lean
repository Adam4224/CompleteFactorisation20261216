module

public import Mathlib.Algebra.CharP.Basic
public import LPPOrbitProduct
public import LPPReducedEmbeddingCard
public import Mathlib.Data.Complex.BigOperators

@[expose] public section

/-! Astra 6.2. For an actual finite reduced algebra in prime
characteristic, the Frobenius pullback has one cycle for each residue
field. Its determinant at the inverse prime is the unit fraction. -/
noncomputable section
namespace LPPResidueDet
open LPPActualFrobenius LPPFiniteFieldFrobeniusOrbit LPPFiniteRingUnits
open LPPFrobeniusGraph
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 15000

variable {q : ℕ} [Fact q.Prime]
variable (A : Type*) [CommRing A]

local instance : CharP (Closure q) q :=
  charP_of_injective_algebraMap' (ZMod q) (A := Closure q) q

def permutation : Equiv.Perm (A→+*Closure q) :=
  postPerm (frobeniusEquiv (Closure q) q)

def determinant (t : ℂ) : ℂ :=
  LinearMap.det (1-t • pullback (K:=ℂ) (permutation (q:=q) A))

private theorem residue_zero (q0 : (q:A)=0) (m : LPPFiniteRingUnits.Max A) : (q:Residue A m)=0 := by
  rw [←map_natCast (Ideal.Quotient.mk m.val),q0,map_zero]

theorem orbit_product [Finite A] [IsReduced A] (q0 : (q:A)=0) (t : ℂ) :
    determinant (q:=q) A t=∏ m : LPPFiniteRingUnits.Max A,(1-t^Nat.card (Residue A m→+*Closure q)) := by
  classical
  let F := Closure q
  letI : Finite (A→+*F) := finiteHom A F
  letI : Fintype (A→+*F) := Fintype.ofFinite _
  letI (m : LPPFiniteRingUnits.Max A) : Finite (Residue A m→+*F) := finiteHom _ _
  letI (m : LPPFiniteRingUnits.Max A) : Fintype (Residue A m→+*F) := Fintype.ofFinite _
  letI (m : LPPFiniteRingUnits.Max A) : CharP (Residue A m) q :=
    (CharP.ringChar_of_prime_eq_zero (Fact.out : q.Prime) (residue_zero A q0 m)) ▸ inferInstance
  let E : (Σ m : LPPFiniteRingUnits.Max A,Residue A m→+*F)≃(A→+*F) :=
    (LPPProductFieldEmbeddings.actualEquiv (Residue A) F).trans
      (LPPReducedEmbeddingCard.transport (F:=F) (LPPReducedEmbeddingCard.residuesEquiv A)).symm
  let g (m : LPPFiniteRingUnits.Max A) := automorphism (q:=q) (Residue A m)
  have commutes (x : Σ m : LPPFiniteRingUnits.Max A,Residue A m→+*F) :
      E (Equiv.sigmaCongrRight g x)=permutation (q:=q) A (E x) := by
    rcases x with ⟨m,f⟩
    apply RingHom.ext
    intro y
    rfl
  unfold determinant
  rw [←LPPOrbitProduct.det_transport (Equiv.sigmaCongrRight g) (permutation (q:=q) A) E commutes t,
    LPPOrbitProduct.det_sigma]
  apply Finset.prod_congr rfl
  intro m _
  let B := Residue A m
  letI : Algebra (ZMod q) B := ZMod.algebra B q
  have pos : 0<Nat.card (B→+*F) := by
    rw [cardHom (q:=q) B]
    exact Module.finrank_pos
  letI : Nonempty (B→+*F) := (Nat.card_pos_iff.mp pos).1
  have orbit (x y : B→+*F) : ∃ n : ℕ,((g m)^n) x=y := by
    obtain ⟨i,hi⟩ := (orbit_bijective (q:=q) B x).2 y
    exact ⟨i.val,hi⟩
  rw [Nat.card_eq_fintype_card]
  exact LPPFrobeniusCycleDet.det_cycle (g m) orbit t

theorem unit_fraction [Finite A] [IsReduced A] (q0 : (q:A)=0) :
    (LPPFiniteRingRank.fraction A:ℂ)=determinant (q:=q) A (1/(q:ℂ)) := by
  unfold LPPFiniteRingRank.fraction
  rw [exact_ratio,Complex.ofReal_prod,orbit_product A q0]
  apply Finset.prod_congr rfl
  intro m _
  rw [LPPReducedEmbeddingCard.exact_card (Residue A m) (residue_zero A q0 m)]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_pow,Nat.cast_pow,one_div_pow]

end LPPResidueDet

set_option linter.hashCommand false in
#print axioms LPPResidueDet.orbit_product

set_option linter.hashCommand false in
#print axioms LPPResidueDet.unit_fraction
