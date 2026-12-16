module

public import MainPrintedCountMoments
public import MainSharedFieldSelection
public import FifthCleanOctaves
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-! Astra 6.2. The same centered form family is available to the source
and every internal level. The degree requirement on the binary polynomial
can be met for every degree, independently of future requests. -/
noncomputable section
namespace MainCommonPrintedBase
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic MainSelectedBand
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

theorem binary (n : ℕ) : ∃F : Polynomial (ZMod 2),F.Monic ∧ Irreducible F ∧ F.natDegree=n+2 := by
  let E := GaloisField 2 (n+2)
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) E
  exact ⟨minpoly (ZMod 2) pb.gen,minpoly.monic pb.isIntegral_gen,minpoly.irreducible pb.isIntegral_gen,
    pb.natDegree_minpoly.trans (pb.finrank.symm.trans (GaloisField.finrank 2 (by omega)))⟩

def internal {N n : ℕ} {F : Polynomial (ZMod 2)} (degree : n+2=mainDegree N)
    (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
    (a : FifthIncomingPublic.BaseFamily N n (M N) F) : OriginalMainLocalCount.BaseFamily N n := by
  intro Q hQ r hr
  let v := a.valid Q hQ r hr
  let eq := v.2.2.2.2
  refine ⟨a.c Q r,a.e Q r,?_,?_,v.2.2.1,v.2.2.2.1,eq.symm ▸ irr,eq.symm ▸ monic,eq.symm ▸ fd⟩
  · rw [←degree]; exact v.1
  · rw [←degree]; exact v.2.1

theorem same {N n Q r : ℕ} {F : Polynomial (ZMod 2)} (degree : n+2=mainDegree N)
    (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
    (a : FifthIncomingPublic.BaseFamily N n (M N) F) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) :
    fieldForm (internal degree monic irr fd a) Q r=a.form Q r := by
  rw [fieldForm_at _ hQ hr]
  rfl

theorem inhabited {N n : ℕ} (degree : n+2=mainDegree N) (large : 4≤M N) (odd : Odd N) :
    Nonempty (OriginalMainLocalCount.BaseFamily N n) := by
  obtain ⟨F,monic,irr,fd⟩ := binary n
  obtain ⟨a⟩ := centeredFamily N n (M N) large odd F irr fd
  exact ⟨internal degree monic irr fd a⟩

theorem shared (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,(degree : n+2=mainDegree N) →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀F : Polynomial (ZMod 2),(monic : F.Monic) → (irr : Irreducible F) → (fd : F.natDegree=n+2) →
    ∃a : FifthIncomingPublic.BaseFamily N n (M N) F,
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      fieldForm (internal degree monic irr fd a) Q r=a.form Q r ∧
      ∀p : ℕ,FifthOwnRationalPopulation.printedWindow N p → ¬FifthOwnRationalPopulation.actualBad N p Q r →
        FifthCleanOctaves.SourceTest N n p Q r (fieldForm (internal degree monic irr fd a) Q r) := by
  filter_upwards [FifthCleanOctaves.sourceFamily rh grh] with N src
  intro n degree rough F monic irr fd
  obtain ⟨a,good⟩ := src n degree rough F monic irr fd
  refine ⟨a,?_⟩
  intro Q hQ r hr
  rw [same degree monic irr fd a hQ hr]
  exact ⟨rfl,good Q hQ r hr⟩

end MainCommonPrintedBase
#print axioms MainCommonPrintedBase.binary
#print axioms MainCommonPrintedBase.shared
