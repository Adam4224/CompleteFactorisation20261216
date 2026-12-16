module

public import LPPDeligneTraceForm
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Semisimple

@[expose] public section

/-! Astra 6.2. Frobenius and Verschiebung on the actual integral order
submodules, and the characteristic polynomial at every positive iterate. -/
noncomputable section
namespace LPPDeligneFrobenius
open Polynomial LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing
open LPPQuarticRealSubfield LPPTraceField
open LPPIntegralTrace LPPIntegralFrobenius LPPTraceDualLattice
open scoped Polynomial IntermediateField
set_option maxHeartbeats 5400000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

def frobeniusQ (p : ℕ) (a b : ℤ) : Module.End ℚ (QuarticField p a b) :=
  Algebra.lmul ℚ (QuarticField p a b) (pi p a b)

instance finiteQuartic (p : ℕ) (a b : ℤ) : Module.Finite ℚ (QuarticField p a b) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero).basis

private theorem charpolyOfPowerBasis {K : Type*} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (pb : PowerBasis ℚ K) :
    (Algebra.lmul ℚ K pb.gen).charpoly=minpoly ℚ pb.gen := by
  rw [←LinearMap.charpoly_toMatrix _ pb.basis,←Algebra.leftMulMatrix_apply,
    charpoly_leftMulMatrix]

theorem frobeniusCharpoly {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) : (frobeniusQ p a b).charpoly=Quartic p a b := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual large box r1⟩
  let pb := AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero
  change (Algebra.lmul ℚ (QuarticField p a b) pb.gen).charpoly=_
  exact (charpolyOfPowerBasis pb).trans
    (AdjoinRoot.minpoly_powerBasis_gen_of_monic (LPPWeilRootPairing.monic p a b))

theorem frobeniusSemisimple {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) : (frobeniusQ p a b).IsSemisimple := by
  have irr := LPPWeilIrreducible.actual large box r1
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero irr.squarefree
  rw [frobeniusQ,aeval_algHom_apply,pi,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero]

theorem powerCharpoly {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (r2 : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (prime : p.Prime) (ordinary : ¬(p:ℤ)∣b) {n : ℕ} (positive : 0<n) :
    ((frobeniusQ p a b)^n).charpoly=minpoly ℚ ((pi p a b)^n) ∧
    Irreducible ((frobeniusQ p a b)^n).charpoly := by
  let K := QuarticField p a b
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual large box r1⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible r1⟩
  letI : Field K := AdjoinRoot.instField
  letI := Module.Finite.of_basis
    (AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero).basis
  let x : K := (pi p a b)^n
  have top : ℚ⟮x⟯=⊤ :=
    LPPWeilPrimitive.positivePowersGenerate prime large box r1 r2 ordinary positive
  have integral : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  let e : ℚ⟮x⟯≃ₐ[ℚ]K := (IntermediateField.equivOfEq top).trans IntermediateField.topEquiv
  let pb := (IntermediateField.adjoin.powerBasis integral).map e
  have gen : pb.gen=x := rfl
  have ch : ((frobeniusQ p a b)^n).charpoly=minpoly ℚ x := by
    rw [frobeniusQ,←map_pow]
    change (Algebra.lmul ℚ K x).charpoly=minpoly ℚ x
    rw [←gen]
    exact charpolyOfPowerBasis pb
  exact ⟨ch,ch.symm ▸ minpoly.irreducible integral⟩

def latticeAction (p a b : ℤ)
    (I : Submodule (FullOrder p a b) (RationalOrder p a b)) (r : FullOrder p a b) :
    I→ₗ[FullOrder p a b]I where
  toFun x := r • x
  map_add' x y := smul_add r x y
  map_smul' c x := smul_comm r c x

def frobeniusI (p : ℕ) (a b : ℤ)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b)) :
    I→ₗ[ℤ]I :=
  (latticeAction (p:ℤ) a b I (unitRoot (p:ℤ) a b)).restrictScalars ℤ

def verschiebungI (p : ℕ) (a b : ℤ)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b)) :
    I→ₗ[ℤ]I :=
  (latticeAction (p:ℤ) a b I (conjugateRoot (p:ℤ) a b)).restrictScalars ℤ

theorem frobeniusVerschiebung (p : ℕ) (a b : ℤ)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b)) (x : I) :
    frobeniusI p a b I (verschiebungI p a b I x)=(p:ℤ) • x ∧
    verschiebungI p a b I (frobeniusI p a b I x)=(p:ℤ) • x := by
  have A : unitRoot (p:ℤ) a b • (conjugateRoot (p:ℤ) a b • x)=(p:ℤ) • x := by
    rw [smul_smul,rootProduct,algebraMap_smul]
  have B : conjugateRoot (p:ℤ) a b • (unitRoot (p:ℤ) a b • x)=(p:ℤ) • x := by
    rw [smul_comm]
    exact A
  exact ⟨A,B⟩

end LPPDeligneFrobenius
#print axioms LPPDeligneFrobenius.frobeniusCharpoly
#print axioms LPPDeligneFrobenius.frobeniusSemisimple
#print axioms LPPDeligneFrobenius.powerCharpoly
#print axioms LPPDeligneFrobenius.frobeniusVerschiebung
