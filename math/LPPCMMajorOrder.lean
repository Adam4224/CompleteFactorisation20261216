module

public import LPPOrderIndex
public import LPPPrintedFibres
public import LPPQuarticRealSubfield
public import ProbeDifferentTower

@[expose] public section

/-! Astra 6.2. The maximal-order indices of the literal LPP quartic and
trace orders, and their square-discriminant identities. -/
noncomputable section
namespace LPPCMMajorOrder
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPIntegralTrace LPPQuadraticOrder LPPTraceField LPPIntegralDiscriminant
open LPPTraceDualLattice LPPOrderIndex NumberField Polynomial
open scoped Polynomial
set_option maxHeartbeats 8500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 250

variable {p : ℕ} {a b : ℤ}

def fullMap (R : Regular p a b) : FullOrder (p:ℤ) a b →+* QuarticField p a b :=
  (quarticEquiv R.large R.box R.regular).symm.toRingEquiv.toRingHom.comp (includeInt (p:ℤ) a b)

theorem fullMap_inj (R : Regular p a b) : Function.Injective (fullMap R) :=
  (quarticEquiv R.large R.box R.regular).symm.injective.comp (includeInjective p a b)

theorem fullMap_trace (R : Regular p a b) (x : FullOrder (p:ℤ) a b) :
    Algebra.trace ℚ (QuarticField p a b) (fullMap R x)=
      (Algebra.trace ℤ (FullOrder (p:ℤ) a b) x:ℚ) := by
  let E := (quarticEquiv R.large R.box R.regular).symm
  change Algebra.trace ℚ _ (E (includeInt (p:ℤ) a b x))=_
  exact (Algebra.trace_eq_of_algEquiv E _).trans (rationalTraceInt (p:ℤ) a b x)

theorem realRootIntegral (a b : ℤ) :
    (equation a b).eval₂ ((algebraMap ℚ (TraceOrder a b)).comp (Int.castRingHom ℚ)) (trGen a b)=0 := by
  rw [←Polynomial.eval₂_map]
  have mapEq : (equation a b).map (Int.castRingHom ℚ)=TracePolynomial a b := by
    simp [equation]
  rw [mapEq,←Polynomial.aeval_def]
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

def realMap (a b : ℤ) : RealOrder a b →+* TraceOrder a b :=
  AdjoinRoot.lift ((algebraMap ℚ (TraceOrder a b)).comp (Int.castRingHom ℚ)) (trGen a b) (realRootIntegral a b)

theorem realMap_gen (a b : ℤ) : realMap a b (gen a b)=trGen a b :=
  AdjoinRoot.lift_root (realRootIntegral a b)

theorem realMap_zMap (a b x : ℤ) :
    realMap a b (zMap a b x)=algebraMap ℚ (TraceOrder a b) (x:ℚ) :=
  AdjoinRoot.lift_of (realRootIntegral a b)

theorem realMap_coordinate (a b : ℤ) (x : RealOrder a b) (i : Fin 2) :
    coordinate (a:ℚ) (b:ℚ) (realMap a b x) i=((coordinate a b x i:ℤ):ℚ) := by
  conv_lhs => rw [←coordinateExpand a b x]
  change coordinate (a:ℚ) (b:ℚ)
    (realMap a b (zMap a b (coordinate a b x 0)+zMap a b (coordinate a b x 1)*gen a b)) i=((coordinate a b x i:ℤ):ℚ)
  rw [map_add,map_mul,realMap_zMap,realMap_zMap,realMap_gen]
  rw [trGen,coordinateAffine]
  fin_cases i <;> rfl

theorem realMap_inj (a b : ℤ) : Function.Injective (realMap a b) := by
  intro x y eq
  apply (basis a b).repr.injective
  ext i
  change coordinate a b x i=coordinate a b y i
  apply (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
  change ((coordinate a b x i:ℤ):ℚ)=((coordinate a b y i:ℤ):ℚ)
  rw [←realMap_coordinate,eq,realMap_coordinate]

theorem realMap_trace (a b : ℤ) (x : RealOrder a b) :
    Algebra.trace ℚ (TraceOrder a b) (realMap a b x) =
      (Algebra.trace ℤ (RealOrder a b) x:ℚ) := by
  change Algebra.trace ℚ (Order (a:ℚ) (b:ℚ)) (realMap a b x) = _
  rw [traceAny,traceAny,realMap_coordinate,realMap_coordinate]
  push_cast
  rfl

instance fullNumberField (p : ℕ) (a b : ℤ) [Fact (Irreducible (Quartic p a b))] :
    NumberField (QuarticField p a b) := by
  let B := AdjoinRoot.powerBasis ((LPPWeilSupply.monicQuartic p a b).1.map (Int.castRingHom ℚ)).ne_zero
  letI := Module.Finite.of_basis B.basis
  constructor

instance realNumberField (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] :
    NumberField (TraceOrder a b) := by
  letI := Module.Finite.of_basis (basis (a:ℚ) (b:ℚ))
  constructor

def fullIndex (R : Regular p a b) : ℕ := by
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  exact index (fullBasis (p:ℤ) a b) (fullMap R)

def realIndex (a b : ℤ) (reg : ¬∃d : ℤ,d^2=deltaOne a b) : ℕ := by
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible reg⟩
  exact index (basis a b) (realMap a b)

theorem fullIndex_pos (R : Regular p a b) : 0<fullIndex R := by
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  exact index_pos _ _ (fullMap_inj R) (finrankQuartic p a b)

theorem realIndex_pos (a b : ℤ) (reg : ¬∃d : ℤ,d^2=deltaOne a b) : 0<realIndex a b reg := by
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible reg⟩
  exact index_pos _ _ (realMap_inj a b) (finrankTrace a b)

def fullDisc (R : Regular p a b) : ℕ := by
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  exact (NumberField.discr (QuarticField p a b)).natAbs

def realDisc (a b : ℤ) (reg : ¬∃d : ℤ,d^2=deltaOne a b) : ℕ := by
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible reg⟩
  exact (NumberField.discr (TraceOrder a b)).natAbs

theorem full_disc (R : Regular p a b) :
    (fullIndex R)^2*fullDisc R=(deltaOne a b).natAbs^2*(deltaTwo p a b).natAbs := by
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  have H := index_discr (fullBasis (p:ℤ) a b) (fullMap R) (fullMap_inj R) (finrankQuartic p a b) (fullMap_trace R)
  apply H.trans
  have h := congrArg Int.natAbs (actualDiscriminant (p:ℤ) a b)
  rw [Int.natAbs_mul, Int.natAbs_pow] at h
  exact h

theorem real_disc (a b : ℤ) (reg : ¬∃d : ℤ,d^2=deltaOne a b) :
    (realIndex a b reg)^2*realDisc a b reg=(deltaOne a b).natAbs := by
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible reg⟩
  have H := index_discr (basis a b) (realMap a b) (realMap_inj a b) (finrankTrace a b) (realMap_trace a b)
  exact H.trans (congrArg Int.natAbs (traceDiscriminant a b))

end LPPCMMajorOrder

set_option linter.hashCommand false in
#print axioms LPPCMMajorOrder.full_disc
set_option linter.hashCommand false in
#print axioms LPPCMMajorOrder.real_disc
