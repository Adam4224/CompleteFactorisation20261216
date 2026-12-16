module

public import LPPWeilRootPairing
public import LPPWeilPrimitive
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-! Astra 6.2. If the actual regular splitting field has degree four,
its Galois group is cyclic. The elementary exclusion of the Klein group
uses the verified uniqueness of the trace quadratic subfield. -/
noncomputable section
namespace LPPWeilGaloisQuartic
open Polynomial LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing
open LPPQuarticRealSubfield LPPTraceField FiniteDimensional Module
open scoped Polynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

theorem galoisCard {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regOne : ¬∃d : ℤ,d^2=deltaOne a b) :
    Fintype.card (Quartic p a b).Gal=finrank ℚ (Splitting p a b) := by
  letI : IsGalois ℚ (Splitting p a b) :=
    IsGalois.of_separable_splitting_field (LPPWeilIrreducible.actual large box regOne).separable
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ (Splitting p a b)

def rootEmbed {p : ℕ} {a b : ℤ} (z : Roots p a b) :
    QuarticField p a b→ₐ[ℚ] Splitting p a b :=
  AdjoinRoot.liftAlgHom (Quartic p a b) (Algebra.ofId ℚ (Splitting p a b))
    (z:Splitting p a b) (mem_rootSet.mp z.property).2

theorem splitUniqueQuadratic {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regOne : ¬∃d : ℤ,d^2=deltaOne a b) (regTwo : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (hfour : finrank ℚ (Splitting p a b)=4)
    (I J : IntermediateField ℚ (Splitting p a b))
    (hi : finrank ℚ I=2) (hj : finrank ℚ J=2) : I=J := by
  classical
  let K := QuarticField p a b
  let M := Splitting p a b
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual large box regOne⟩
  letI : Field K := AdjoinRoot.instField
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible regOne⟩
  have hM : Nonempty (Roots p a b) :=
    Fintype.card_pos_iff.mp (by rw [rootsCard large box regOne]; decide)
  let z : Roots p a b := Classical.choice hM
  let f := rootEmbed z
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis (monic p a b).ne_zero).basis
  have sameRank : finrank ℚ K=finrank ℚ M := (finrankQuartic p a b).trans hfour.symm
  have surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=f.toLinearMap) sameRank).mp f.injective
  let e : K≃ₐ[ℚ]M := AlgEquiv.ofBijective f ⟨f.injective,surj⟩
  let g : K→ₐ[ℚ]ℂ := IsAlgClosed.lift
  let T := I.map e.symm.toAlgHom
  let U := J.map e.symm.toAlgHom
  have t : finrank ℚ T=2 := (I.equivMap e.symm.toAlgHom).toLinearEquiv.finrank_eq.symm.trans hi
  have u : finrank ℚ U=2 := (J.equivMap e.symm.toAlgHom).toLinearEquiv.finrank_eq.symm.trans hj
  have tReal := LPPWeilPrimitive.uniqueQuadratic large box regOne regTwo g T t
  have uReal := LPPWeilPrimitive.uniqueQuadratic large box regOne regTwo g U u
  exact IntermediateField.map_injective _ (tReal.trans uReal.symm)

theorem cyclicAtFour {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regOne : ¬∃d : ℤ,d^2=deltaOne a b) (regTwo : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (four : Fintype.card (Quartic p a b).Gal=4) : IsCyclic (Quartic p a b).Gal := by
  classical
  let G := (Quartic p a b).Gal
  let M := Splitting p a b
  have C : Nat.card G=2^2 := by rw [Nat.card_eq_fintype_card,four]; decide
  letI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rw [four]; decide)
  by_contra h
  have exp := (not_isCyclic_iff_exponent_eq_prime Nat.prime_two C).mp h
  have pow2 : ∀x : G,x≠1 → orderOf x=2 := (Monoid.exponent_eq_prime_iff Nat.prime_two).mp exp
  obtain ⟨x,x1⟩ := exists_ne (1:G)
  let X := Subgroup.zpowers x
  have xCard : Fintype.card X=2 := Fintype.card_zpowers.trans (pow2 x x1)
  have XnotTop : X≠⊤ := by
    intro e
    have c : Fintype.card X=Fintype.card G :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv (show ∀y : G,y∈X by simp [e]))
    change Fintype.card G=4 at four
    omega
  obtain ⟨y,hy⟩ : ∃y : G,y∉X := by
    by_contra! no
    exact XnotTop (eq_top_iff.mpr (fun y _=>no y))
  let Y := Subgroup.zpowers y
  have y1 : y≠1 := fun e=>hy (e ▸ X.one_mem)
  have yCard : Fintype.card Y=2 := Fintype.card_zpowers.trans (pow2 y y1)
  have d : finrank ℚ M=4 := (galoisCard large box regOne).symm.trans four
  have fixedQuad (L : Subgroup G) (l : Fintype.card L=2) :
      finrank ℚ (IntermediateField.fixedField L)=2 := by
    have hfin := IntermediateField.finrank_fixedField_eq_card L
    have hfin2 : finrank (IntermediateField.fixedField L) M=2 :=
      hfin.trans (Nat.card_eq_fintype_card.trans l)
    have hd := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField L) M
    rw [hfin2,d] at hd
    omega
  have e := splitUniqueQuadratic large box regOne regTwo d (IntermediateField.fixedField X)
    (IntermediateField.fixedField Y) (fixedQuad X xCard) (fixedQuad Y yCard)
  have eq := congrArg IntermediateField.fixingSubgroup e
  have hX : (IntermediateField.fixedField X).fixingSubgroup = X :=
    IntermediateField.fixingSubgroup_fixedField X
  have hY : (IntermediateField.fixedField Y).fixingSubgroup = Y :=
    IntermediateField.fixingSubgroup_fixedField Y
  have equal : X = Y := hX.symm.trans (eq.trans hY)
  exact hy (equal.symm ▸ Subgroup.mem_zpowers y)

theorem orderFourAtFour {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regOne : ¬∃d : ℤ,d^2=deltaOne a b) (regTwo : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (four : Fintype.card (Quartic p a b).Gal=4) :
    ∃g : (Quartic p a b).Gal,orderOf g=4 := by
  have cyc := cyclicAtFour large box regOne regTwo four
  obtain ⟨g,hg⟩ := cyc.exists_generator
  exact ⟨g,(orderOf_eq_card_of_forall_mem_zpowers hg).trans (by simpa using four)⟩

end LPPWeilGaloisQuartic
#print axioms LPPWeilGaloisQuartic.splitUniqueQuadratic
#print axioms LPPWeilGaloisQuartic.cyclicAtFour
#print axioms LPPWeilGaloisQuartic.orderFourAtFour
