module

public import LPPIntegralDiscriminant
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! Astra 6.2. The trace dual on the rationalized integral order,
including the exact lattice criterion used in LPP II Proposition 7.3. -/
noncomputable section
namespace LPPTraceDualLattice
open LPPIntegralTrace LPPIntegralDiscriminant LPPQuadraticOrder
open scoped nonZeroDivisors Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev RationalOrder (p a b : ℤ) :=
  Localization (Algebra.algebraMapSubmonoid (FullOrder p a b) ℤ⁰)

instance rationalAlgebra (p a b : ℤ) : Algebra ℚ (RationalOrder p a b) :=
  localizationAlgebra ℤ⁰ (FullOrder p a b)

instance rationalScalarTower (p a b : ℤ) : IsScalarTower ℤ ℚ (RationalOrder p a b) where
  smul_assoc n q x := by
    calc
      (n • q) • x = algebraMap ℚ (RationalOrder p a b) ((n : ℚ) * q) * x := by
        rw [zsmul_eq_mul, Algebra.smul_def]
      _ = (n : RationalOrder p a b) * (algebraMap ℚ (RationalOrder p a b) q * x) := by
        rw [map_mul, map_intCast, mul_assoc]
      _ = n • q • x := by rw [zsmul_eq_mul, Algebra.smul_def]

instance rationalAlgebraScalarTower (p a b : ℤ) :
    @IsScalarTower ℤ ℚ (RationalOrder p a b)
      (inferInstance : Algebra ℤ ℚ).toSMul (rationalAlgebra p a b).toSMul
      (inferInstance : Algebra ℤ (RationalOrder p a b)).toSMul :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

abbrev includeInt (p a b : ℤ) : FullOrder p a b →+* RationalOrder p a b :=
  algebraMap (FullOrder p a b) (RationalOrder p a b)

def rationalBasis (p a b : ℤ) : Module.Basis (Fin 4) ℚ (RationalOrder p a b) :=
  (fullBasis p a b).localizationLocalization ℚ ℤ⁰ (RationalOrder p a b)

private theorem coeffTop (p a b : ℤ) (x : FullOrder p a b) :
    (fullBasis p a b).repr x 3=top p a b x := by
  rw [fullBasis,Module.Basis.repr_reindex_apply]
  change (((basis a b).smulTower (basis (gen a b) (zMap a b p))).repr x) (1,1)=_
  rw [Module.Basis.smulTower_repr]
  rfl

def rationalTop (p a b : ℤ) (z : RationalOrder p a b) : ℚ :=
  (rationalBasis p a b).repr z 3

theorem rationalTopInt (p a b : ℤ) (x : FullOrder p a b) :
    rationalTop p a b (includeInt p a b x)=(top p a b x:ℚ) := by
  rw [rationalTop,rationalBasis,Module.Basis.localizationLocalization_repr_algebraMap,coeffTop]
  rfl

theorem rationalTraceInt (p a b : ℤ) (x : FullOrder p a b) :
    Algebra.trace ℚ (RationalOrder p a b) (includeInt p a b x)=
      (Algebra.trace ℤ (FullOrder p a b) x : ℚ) := by
  letI := Module.Free.of_basis (fullBasis p a b)
  letI := Module.Finite.of_basis (fullBasis p a b)
  exact Algebra.trace_localization ℤ ℤ⁰ x

theorem basisInt (p a b : ℤ) (i : Fin 4) :
    rationalBasis p a b i=includeInt p a b (fullBasis p a b i) :=
  Module.Basis.localizationLocalization_apply ℚ ℤ⁰ (RationalOrder p a b) (fullBasis p a b) i

theorem numeratorPairing (p a b : ℤ) (z : RationalOrder p a b) :
    Algebra.trace ℚ (RationalOrder p a b) (includeInt p a b (dualNumerator p a b)*z)=
      ((deltaReal a b*deltaFull p a b:ℤ):ℚ)*rationalTop p a b z := by
  let S := RationalOrder p a b
  let k : ℚ := (deltaReal a b*deltaFull p a b:ℤ)
  let x := includeInt p a b (dualNumerator p a b)
  let lhs : S→ₗ[ℚ] ℚ := (Algebra.trace ℚ S).comp (LinearMap.mulLeft ℚ x)
  let rhs : S→ₗ[ℚ] ℚ := k • (rationalBasis p a b).coord 3
  have e : lhs=rhs := by
    apply (rationalBasis p a b).ext
    intro i
    rw [basisInt]
    change Algebra.trace ℚ S (x*includeInt p a b (fullBasis p a b i)) =
      k*rationalTop p a b (includeInt p a b (fullBasis p a b i))
    rw [←map_mul,rationalTraceInt,traceDualNumerator,rationalTopInt]
    simp only [k,Int.cast_mul]
  exact DFunLike.congr_fun e z

theorem exactPairing (p a b : ℤ) (denominator : deltaReal a b*deltaFull p a b≠0)
    (y z : RationalOrder p a b) :
    Algebra.trace ℚ (RationalOrder p a b) (y*z)=
      rationalTop p a b (includeInt p a b (codifferentInverse p a b)*(y*z)) := by
  let e := includeInt p a b (codifferentInverse p a b)
  let f := includeInt p a b (dualNumerator p a b)
  let d : ℚ := (deltaReal a b*deltaFull p a b:ℤ)
  have d0 : d≠0 := Int.cast_ne_zero.mpr denominator
  have ef : f*e=algebraMap ℚ (RationalOrder p a b) d := by
    change includeInt p a b (dualNumerator p a b)*includeInt p a b (codifferentInverse p a b)=_
    rw [mul_comm,←map_mul,dualProduct]
    exact (IsScalarTower.algebraMap_apply ℤ ℚ (RationalOrder p a b) _)
  have h := numeratorPairing p a b (e*(y*z))
  change Algebra.trace ℚ (RationalOrder p a b) (f*(e*(y*z))) =
    d*rationalTop p a b (e*(y*z)) at h
  rw [←mul_assoc,ef,←Algebra.smul_def,map_smul,smul_eq_mul] at h
  exact mul_left_cancel₀ d0 h

private theorem topAtBasis (p a b : ℤ) (z : RationalOrder p a b) (j : Fin 4) :
    rationalTop p a b (z*includeInt p a b (fullBasis p a b j)) =
      ((fun i => (rationalBasis p a b).repr z i) ᵥ*
        (Int.castRingHom ℚ).mapMatrix (topMatrix a b)) j := by
  let basis := rationalBasis p a b
  let f := basis.coord 3
  let x := includeInt p a b (fullBasis p a b j)
  change f (z*x)=∑ i,(basis.repr z i)*(topMatrix a b i j:ℚ)
  conv_lhs => rw [←basis.sum_repr z]
  rw [Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [smul_mul_assoc,map_smul,smul_eq_mul]
  change basis.repr z i*rationalTop p a b (rationalBasis p a b i*x)=_
  dsimp only [x]
  rw [basisInt,←map_mul,rationalTopInt,topPairing]

private theorem integralCoords (a b : ℤ) (v : Fin 4→ℚ)
    (h : ∀j : Fin 4,∃e : ℤ,(e:ℚ)=
      (v ᵥ* (Int.castRingHom ℚ).mapMatrix (topMatrix a b)) j) :
    ∃u : Fin 4→ℤ, ∀i,(u i:ℚ)=v i := by
  classical
  choose w ew using h
  let T := topMatrix a b
  let f := (Int.castRingHom ℚ).mapMatrix (m:=Fin 4)
  have mul : T*T.adjugate=1 := by
    rw [Matrix.mul_adjugate,topPairingUnimodular,one_smul]
  have ratMul : f T*f T.adjugate=1 := by rw [←map_mul,mul,map_one]
  have ev : (fun j=>(w j:ℚ))=v ᵥ* f T := funext ew
  refine ⟨w ᵥ* T.adjugate,?_⟩
  intro i
  calc
    (((w ᵥ* T.adjugate) i : ℤ):ℚ) =
        ((fun j=>(w j:ℚ)) ᵥ* f T.adjugate) i :=
      (Int.castRingHom ℚ).map_vecMul T.adjugate w i
    _ = _ := by rw [ev,Matrix.vecMul_vecMul,ratMul,Matrix.vecMul_one]

theorem traceDualExact (p a b : ℤ) (denominator : deltaReal a b*deltaFull p a b≠0)
    (y : RationalOrder p a b) :
    (∀x : FullOrder p a b,∃r : ℤ,(r:ℚ)=Algebra.trace ℚ (RationalOrder p a b)
        (y*includeInt p a b x)) ↔
      ∃w : FullOrder p a b,includeInt p a b w=
        includeInt p a b (codifferentInverse p a b)*y := by
  let z := includeInt p a b (codifferentInverse p a b)*y
  let basis := rationalBasis p a b
  constructor
  · intro h
    have integrality :
        ∀j : Fin 4,∃e : ℤ,(e:ℚ)=
          ((fun i=>basis.repr z i) ᵥ* (Int.castRingHom ℚ).mapMatrix (topMatrix a b)) j := by
      intro j
      obtain ⟨e,eq⟩ := h (fullBasis p a b j)
      refine ⟨e,?_⟩
      rw [eq,exactPairing p a b denominator,←mul_assoc]
      exact topAtBasis p a b z j
    obtain ⟨u,hu⟩ := integralCoords a b _ integrality
    let w := (fullBasis p a b).equivFun.symm u
    refine ⟨w,?_⟩
    change includeInt p a b w=z
    apply basis.repr.injective
    ext i
    have ei : (fullBasis p a b).repr w i=u i := by
      change (fullBasis p a b).coord i ((fullBasis p a b).equivFun.symm u)=_
      exact (fullBasis p a b).coord_equivFun_symm i u
    change (rationalBasis p a b).repr (includeInt p a b w) i=basis.repr z i
    rw [rationalBasis,Module.Basis.localizationLocalization_repr_algebraMap,ei]
    exact hu i
  · rintro ⟨w,hw⟩ x
    refine ⟨top p a b (w*x),?_⟩
    rw [exactPairing p a b denominator,←mul_assoc,←hw,←map_mul,rationalTopInt]

theorem actualTraceDual {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : LPPWeilBox.InBox p a b)
    (y : RationalOrder (p:ℤ) a b) :
    (∀x : FullOrder (p:ℤ) a b,∃r : ℤ,(r:ℚ)=Algebra.trace ℚ (RationalOrder (p:ℤ) a b)
        (y*includeInt (p:ℤ) a b x)) ↔
      ∃w : FullOrder (p:ℤ) a b,includeInt (p:ℤ) a b w=
        includeInt (p:ℤ) a b (codifferentInverse (p:ℤ) a b)*y :=
  traceDualExact (p:ℤ) a b (positiveDenominator large box).ne' y

end LPPTraceDualLattice
#print axioms LPPTraceDualLattice.numeratorPairing
#print axioms LPPTraceDualLattice.exactPairing
#print axioms LPPTraceDualLattice.traceDualExact
#print axioms LPPTraceDualLattice.actualTraceDual
