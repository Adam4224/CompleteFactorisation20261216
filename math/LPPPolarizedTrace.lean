module

public import LPPTraceDualLattice
public import Mathlib.Algebra.Algebra.Operations

@[expose] public section

/-! Astra 6.2. Integral perfection of the LPP II Proposition 8.2
trace pairing on an actual ideal and its complementary ideal. -/
noncomputable section
namespace LPPPolarizedTrace
open LPPIntegralTrace LPPTraceDualLattice
open scoped Pointwise
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 700000

def etaInv (p a b : ℤ) : RationalOrder p a b :=
  algebraMap ℚ (RationalOrder p a b) (((deltaReal a b*deltaFull p a b:ℤ):ℚ)⁻¹)*
    includeInt p a b (dualNumerator p a b)

theorem etaInverse (p a b : ℤ) (d0 : deltaReal a b*deltaFull p a b≠0) :
    includeInt p a b (codifferentInverse p a b)*etaInv p a b=1 := by
  let K := RationalOrder p a b
  let d : ℚ := (deltaReal a b*deltaFull p a b:ℤ)
  let m := algebraMap ℚ K
  let i := includeInt p a b
  let e := i (codifferentInverse p a b)
  let f := i (dualNumerator p a b)
  have prod : e*f=m d := by
    dsimp only [e,f]
    rw [←map_mul,dualProduct]
    exact IsScalarTower.algebraMap_apply ℤ ℚ K _
  have rational : d≠0 := Int.cast_ne_zero.mpr d0
  change e*(m d⁻¹*f)=1
  calc
    _ = m d⁻¹*(e*f) := by ring
    _ = _ := by rw [prod,←map_mul,inv_mul_cancel₀ rational,map_one]

def tracePair (p a b : ℤ) (beta : (RationalOrder p a b)ˣ)
    (x y : RationalOrder p a b) : ℚ :=
  Algebra.trace ℚ (RationalOrder p a b) ((↑beta⁻¹)*x*y*etaInv p a b)

def integral (c : ℚ) : Prop := ∃n : ℤ,(n:ℚ)=c

private theorem twoTrace (p a b : ℤ) (d0 : deltaReal a b*deltaFull p a b≠0)
    (beta : (RationalOrder p a b)ˣ) (x y : RationalOrder p a b) :
    (∀r : FullOrder p a b,integral (tracePair p a b beta x (r • y))) ↔
      ∃w : FullOrder p a b,includeInt p a b w=(↑beta⁻¹)*x*y := by
  let e := includeInt p a b (codifferentInverse p a b)
  let v := (↑beta⁻¹ : RationalOrder p a b)*x*y
  let t := v*etaInv p a b
  have rule (r : FullOrder p a b) :
      tracePair p a b beta x (r • y)=
        Algebra.trace ℚ (RationalOrder p a b) (t*includeInt p a b r) := by
    unfold tracePair
    congr 1
    rw [Algebra.smul_def]
    dsimp only [t,v]
    ring
  simp_rw [rule]
  change (∀r : FullOrder p a b,∃n : ℤ,(n:ℚ)=Algebra.trace ℚ (RationalOrder p a b)
      (t*includeInt p a b r)) ↔ ∃w : FullOrder p a b,includeInt p a b w=v
  rw [traceDualExact p a b d0]
  have mul : e*t=v := by
    dsimp only [t,e]
    rw [mul_left_comm,etaInverse p a b d0,mul_one]
  change (∃w : FullOrder p a b,includeInt p a b w=e*t) ↔ _
  rw [mul]

private theorem traceAtOne (p a b : ℤ) (d0 : deltaReal a b*deltaFull p a b≠0)
    (beta : (RationalOrder p a b)ˣ) (x y : RationalOrder p a b)
    (h : ∃w : FullOrder p a b,includeInt p a b w=(↑beta⁻¹)*x*y) :
    integral (tracePair p a b beta x y) := by
  have yes := (twoTrace p a b d0 beta x y).mpr h 1
  simpa only [one_smul] using yes

theorem exactIdealDual (p a b : ℤ) (d0 : deltaReal a b*deltaFull p a b≠0)
    (I J : Submodule (FullOrder p a b) (RationalOrder p a b))
    (beta : (RationalOrder p a b)ˣ)
    (product : I*J=Submodule.span (FullOrder p a b) ({(beta:RationalOrder p a b)}:Set _))
    (x : RationalOrder p a b) :
    (∀y∈J,integral (tracePair p a b beta x y)) ↔ x∈I := by
  let K := RationalOrder p a b
  let R := FullOrder p a b
  let b0 := (beta:K)
  let c := (↑beta⁻¹:K)*x
  let f : K→ₗ[R] K := LinearMap.mulLeft R c
  constructor
  · intro h
    have elements (y : K) (hy : y∈J) : ∃w : R,includeInt p a b w=c*y :=
      (twoTrace p a b d0 beta x y).mp fun r=>h (r • y) (J.smul_mem r hy)
    have mapProd : I*J≤I.comap f := Submodule.mul_le.mpr (by
      intro u hu v hv
      obtain ⟨r,hr⟩ := elements v hv
      change c*(u*v)∈I
      have eq : c*(u*v)=(r:R) • u := by
        rw [Algebra.smul_def,hr]
        ring
      rw [eq]
      exact I.smul_mem r hu)
    have betaProduct : b0∈I*J := product.symm ▸ Submodule.mem_span_singleton_self b0
    have ok := mapProd betaProduct
    change c*b0∈I at ok
    have eq : c*b0=x := by
      change (↑beta⁻¹:K)*x*(beta:K)=x
      rw [mul_comm _ x,mul_assoc,Units.inv_mul, mul_one]
    rwa [eq] at ok
  · intro hx y hy
    have yxProd := Submodule.mul_mem_mul hx hy
    rw [product] at yxProd
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp yxProd
    apply traceAtOne p a b d0 beta x y
    refine ⟨r,?_⟩
    rw [Algebra.smul_def] at hr
    change (includeInt p a b) r*b0=x*y at hr
    rw [mul_assoc,←hr,←mul_assoc,mul_comm (↑beta⁻¹:K),mul_assoc,
      show (↑beta⁻¹:K)*b0=1 from beta.inv_mul, mul_one]

theorem actualIdealDual {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : LPPWeilBox.InBox p a b)
    (I J : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b))
    (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (product : I*J=Submodule.span (FullOrder (p:ℤ) a b)
      ({(beta:RationalOrder (p:ℤ) a b)}:Set _))
    (x : RationalOrder (p:ℤ) a b) :
    (∀y∈J,integral (tracePair (p:ℤ) a b beta x y)) ↔ x∈I :=
  exactIdealDual (p:ℤ) a b (positiveDenominator large box).ne' I J beta product x

end LPPPolarizedTrace
#print axioms LPPPolarizedTrace.etaInverse
#print axioms LPPPolarizedTrace.actualIdealDual
