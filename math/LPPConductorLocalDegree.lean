module

public import LPPConductorSpectral
public import LPPReducedIntersection

@[expose] public section

/-! Astra 6.2. The degree bound in LPP II 5.8 on the actual conductor
prime component. Two additive generators map to every quotient
A_red/(B_red+C_red), which is killed by the component prime. -/
noncomputable section
namespace LPPConductorLocalDegree
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField
open LPPCMMajorOrder LPPActualConductor LPPConductorRankTwo
open LPPConductorSpectral LPPReducedIntersection
open scoped BigOperators Polynomial
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 250

theorem two_card {G : Type*} [AddCommGroup G] {q : ℕ} (prime : q.Prime)
    (ann : ∀ x : G,(q:ℤ) • x=0)
    (gen : ∃ v : Fin 2→G,∀ x,∃ c : Fin 2→ℤ,∑ i,c i • v i=x) :
    Nat.card G≤q^2 := by
  letI : NeZero q := ⟨prime.ne_zero⟩
  obtain ⟨v,gen⟩ := gen
  let f : (Fin 2→ZMod q)→G := fun t=>∑ i,(t i).val • v i
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨c,hc⟩ := gen x
    refine ⟨fun i=>(c i:ZMod q),?_⟩
    apply Eq.trans ?_ hc
    apply Finset.sum_congr rfl
    intro i _
    let z : ZMod q := c i
    obtain ⟨k,eq⟩ := (ZMod.intCast_eq_iff q (c i) z).mp rfl
    change z.val • v i=c i • v i
    rw [eq,add_smul,mul_comm (q:ℤ) k,mul_smul,ann,smul_zero,add_zero,natCast_zsmul]
  have h := Nat.card_le_card_of_surjective f onto
  have card : Nat.card (Fin 2→ZMod q)=q^2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  exact h.trans_eq card

section Local
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

def primaryIdeal (R : Regular p a b) (q : ℕ) : Ideal (ConductorAlgebra R) :=
  Ideal.span {((q^(fullIndex R).factorization q:ℕ):ConductorAlgebra R)}

abbrev Primary (R : Regular p a b) (q : ℕ) := ConductorAlgebra R ⧸ primaryIdeal R q

abbrev primaryReduction (R : Regular p a b) (q : ℕ) :
    ConductorAlgebra R→+*Reduced (Primary R q) :=
  (reduction (A:=Primary R q)).comp (Ideal.Quotient.mk (primaryIdeal R q))

def leftImage (R : Regular p a b) (q : ℕ) : Submodule ℤ (Reduced (Primary R q)) :=
  AddSubgroup.toIntSubmodule (((realIntegers R).map (primaryReduction R q)).toAddSubgroup)

def rightImage (R : Regular p a b) (q : ℕ) : Submodule ℤ (Reduced (Primary R q)) :=
  AddSubgroup.toIntSubmodule (((fullResidues R).map (primaryReduction R q)).toAddSubgroup)

abbrev LocalQuotient (R : Regular p a b) (q : ℕ) :=
  Reduced (Primary R q) ⧸ (leftImage R q ⊔ rightImage R q)

theorem primaryCharacteristic (R : Regular p a b) (q : ℕ) :
    ((q^(fullIndex R).factorization q:ℕ):Primary R q)=0 := by
  rw [←map_natCast (Ideal.Quotient.mk (primaryIdeal R q))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem reducedCharacteristic (R : Regular p a b) (q : ℕ) : (q:Reduced (Primary R q))=0 := by
  rw [←map_natCast (reduction (A:=Primary R q)),Ideal.Quotient.eq_zero_iff_mem,mem_nilradical]
  exact ⟨_,by
    rw [←Nat.cast_pow]
    exact primaryCharacteristic R q⟩

theorem localKilled (R : Regular p a b) (q : ℕ) (x : LocalQuotient R q) :
    (q:ℤ) • x=0 := by
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (leftImage R q ⊔ rightImage R q) x
  rw [←map_smul]
  rw [zsmul_eq_mul,Int.cast_natCast,reducedCharacteristic,zero_mul,map_zero]

def relativeMap (R : Regular p a b) (q : ℕ) :
    (ConductorAlgebra R ⧸ image R) →ₗ[ℤ] LocalQuotient R q :=
  (image R).liftQ ((leftImage R q ⊔ rightImage R q).mkQ.comp
    (primaryReduction R q).toIntAlgHom.toLinearMap) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero (leftImage R q ⊔ rightImage R q)).mpr
    apply (le_sup_left : leftImage R q≤leftImage R q ⊔ rightImage R q)
    exact ⟨x,hx,rfl⟩)

theorem relativeMap_surj (R : Regular p a b) (q : ℕ) : Function.Surjective (relativeMap R q) := by
  intro y
  obtain ⟨r,rfl⟩ := Submodule.mkQ_surjective (leftImage R q ⊔ rightImage R q) y
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective t
  exact ⟨(image R).mkQ z,rfl⟩

theorem localTwo (R : Regular p a b) (q : ℕ) :
    ∃ v : Fin 2→LocalQuotient R q,∀ x,∃ c : Fin 2→ℤ,∑ i,c i • v i=x := by
  obtain ⟨v,gen⟩ := two_generators R
  refine ⟨fun i=>relativeMap R q (v i),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := relativeMap_surj R q x
  obtain ⟨c,hc⟩ := gen y
  exact ⟨c,by simpa only [map_sum,map_zsmul] using congrArg (relativeMap R q) hc⟩

theorem localCard (R : Regular p a b) {q : ℕ} (prime : q.Prime) :
    Nat.card (LocalQuotient R q)≤q^2 :=
  two_card prime (localKilled R q) (localTwo R q)

theorem degree_le (R : Regular p a b) {q n : ℕ} (prime : q.Prime)
    (card : Nat.card (LocalQuotient R q)=q^n) : n≤2 :=
  (Nat.pow_le_pow_iff_right prime.one_lt).mp (card ▸ localCard R prime)

end Local

/-- Exact LPP II Theorem 5.6 specialized to the actual conductor diagram.
Degree is specified by its local quotient cardinal, as in the source. -/
def PolynomialInput : Prop :=
  ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
   letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
   letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
   ∃ roots : ℕ→Multiset ℂ,
      (∀ q∈(fullIndex R).primeFactors,∀ z∈roots q,‖z‖=1) ∧
      (∀ q∈(fullIndex R).primeFactors,Nat.card (LocalQuotient R q)=q^(Multiset.card (roots q))) ∧
      (LPPActualClassNumber.actualFraction R:ℂ)=∏ q∈(fullIndex R).primeFactors,localFactor q (roots q)

theorem factors (H : PolynomialInput) : FactorInput := by
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  obtain ⟨w,unit,card,prod⟩ := H p a b R
  exact ⟨⟨w,unit,fun q hq=>degree_le R (Nat.prime_of_mem_primeFactors hq) (card q hq),prod⟩⟩

end LPPConductorLocalDegree

set_option linter.hashCommand false in
#print axioms LPPConductorLocalDegree.localCard
set_option linter.hashCommand false in
#print axioms LPPConductorLocalDegree.factors
