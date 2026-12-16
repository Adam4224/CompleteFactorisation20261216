module

public import LPPTraceDualLattice
public import LPPIntegralFrobenius
public import LPPWeilIrreducible

@[expose] public section

/-! Astra 6.2. The rationalization of the evaluated integral order is
the actual quartic field of the surviving LPP Weil polynomial. -/
noncomputable section
namespace LPPWeilFieldModel
open Polynomial LPPWeilBox LPPQuadraticOrder LPPIntegralTrace LPPIntegralFrobenius
open LPPTraceDualLattice LPPIntegralDiscriminant
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

abbrev Quartic (p : ℕ) (a b : ℤ) : ℚ[X] :=
  (weilPolynomial p a b).map (Int.castRingHom ℚ)

theorem integralRoot (p : ℕ) (a b : ℤ) :
    (weilPolynomial p a b).eval₂ (algebraMap ℤ (FullOrder (p:ℤ) a b))
      (unitRoot (p:ℤ) a b)=0 := by
  let R := FullOrder (p:ℤ) a b
  let π := unitRoot (p:ℤ) a b
  let π' := conjugateRoot (p:ℤ) a b
  let σ := π+π'
  let m := algebraMap ℤ R
  have πEq : π^2+m (p:ℤ)=σ*π := by
    have p := rootProduct (p:ℤ) a b
    change π*π'=m _ at p
    dsimp only [σ]
    linear_combination -p
  have σEq : σ^2-m a*σ+m b=0 := by
    have b := traceRelation (p:ℤ) a b
    change σ*(m a-σ)=m _ at b
    linear_combination -b
  simp only [weilPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X]
  change (π^2+m (p:ℤ))^2-m a*π*(π^2+m (p:ℤ))+m b*π^2=0
  rw [πEq]
  linear_combination π^2*σEq

def rationalRoot (p : ℕ) (a b : ℤ) : RationalOrder (p:ℤ) a b :=
  includeInt (p:ℤ) a b (unitRoot (p:ℤ) a b)

theorem rationalRootEquation (p : ℕ) (a b : ℤ) :
    aeval (rationalRoot p a b) (Quartic p a b)=0 := by
  let R := FullOrder (p:ℤ) a b
  let K := RationalOrder (p:ℤ) a b
  let i := includeInt (p:ℤ) a b
  have mapEq : (algebraMap ℚ K).comp (Int.castRingHom ℚ)=i.comp (algebraMap ℤ R) := by
    exact Subsingleton.elim _ _
  rw [aeval_def,eval₂_map,mapEq]
  change (weilPolynomial p a b).eval₂ (i.comp (algebraMap ℤ R))
    (i (unitRoot (p:ℤ) a b))=0
  rw [←hom_eval₂,integralRoot,map_zero]

def fieldMap (p : ℕ) (a b : ℤ) :
    AdjoinRoot (Quartic p a b) →ₐ[ℚ] RationalOrder (p:ℤ) a b :=
  AdjoinRoot.liftAlgHom (Quartic p a b) (Algebra.ofId ℚ (RationalOrder (p:ℤ) a b))
    (rationalRoot p a b) (rationalRootEquation p a b)

theorem fieldMapRoot (p : ℕ) (a b : ℤ) :
    fieldMap p a b (AdjoinRoot.root (Quartic p a b))=rationalRoot p a b :=
  AdjoinRoot.liftAlgHom_root (Quartic p a b) _ _ (rationalRootEquation p a b)

private theorem finiteDegree (p : ℕ) (a b : ℤ) :
    Module.finrank ℚ (AdjoinRoot (Quartic p a b)) =
      Module.finrank ℚ (RationalOrder (p:ℤ) a b) := by
  have qMon : (Quartic p a b).Monic := (LPPWeilSupply.monicQuartic p a b).1.map _
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis qMon.ne_zero).basis,
    Module.finrank_eq_card_basis (rationalBasis (p:ℤ) a b)]
  simp only [Fintype.card_fin,AdjoinRoot.powerBasis_dim]
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [natDegree_map_eq_of_injective inj]
  exact (LPPWeilSupply.monicQuartic p a b).2

theorem fieldMapBijective {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) : Function.Bijective (fieldMap p a b) := by
  have irr := LPPWeilIrreducible.actual large box regular
  letI : Fact (Irreducible (Quartic p a b)) := ⟨irr⟩
  letI : Nontrivial (RationalOrder (p:ℤ) a b) :=
    ⟨⟨rationalBasis (p:ℤ) a b 0,0,(rationalBasis (p:ℤ) a b).ne_zero 0⟩⟩
  have qMon : (Quartic p a b).Monic := (LPPWeilSupply.monicQuartic p a b).1.map _
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis qMon.ne_zero).basis
  letI := Module.Finite.of_basis (rationalBasis (p:ℤ) a b)
  have inj := (fieldMap p a b).injective
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(fieldMap p a b).toLinearMap) (finiteDegree p a b)).mp inj⟩

def quarticEquiv {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) :
    AdjoinRoot (Quartic p a b) ≃ₐ[ℚ] RationalOrder (p:ℤ) a b :=
  AlgEquiv.ofBijective (fieldMap p a b) (fieldMapBijective large box regular)

theorem quarticEquivRoot {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) :
    quarticEquiv large box regular (AdjoinRoot.root (Quartic p a b))=rationalRoot p a b :=
  fieldMapRoot p a b

theorem includeInjective (p a b : ℤ) : Function.Injective (includeInt p a b) := by
  intro x y eq
  apply (fullBasis p a b).repr.injective
  ext i
  have ini := congrArg (fun z=>(rationalBasis p a b).repr z i) eq
  simp only [rationalBasis,Module.Basis.localizationLocalization_repr_algebraMap] at ini
  exact Int.cast_injective ini

theorem domainOfRegular {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) : IsDomain (FullOrder (p:ℤ) a b) := by
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual large box regular⟩
  let i := ((quarticEquiv large box regular).symm.toRingEquiv.toRingHom).comp
    (includeInt (p:ℤ) a b)
  exact Function.Injective.isDomain i
    ((quarticEquiv large box regular).symm.injective.comp (includeInjective (p:ℤ) a b))

end LPPWeilFieldModel
#print axioms LPPWeilFieldModel.quarticEquiv
#print axioms LPPWeilFieldModel.quarticEquivRoot
#print axioms LPPWeilFieldModel.domainOfRegular
