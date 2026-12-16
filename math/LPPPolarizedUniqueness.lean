module

public import LPPWeilFieldModel
public import LPPPolarizedInvolution

@[expose] public section

/-! Astra 6.2. Rational Frobenius intertwiners for the surviving quartic
and the exact scaling rule for its polarized trace form. -/
noncomputable section
namespace LPPPolarizedUniqueness
open Polynomial LPPWeilBox LPPWeilFieldModel
open LPPTraceDualLattice LPPPolarizedInvolution LPPPolarizedTrace
open scoped Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000

theorem frobeniusCentralizer {p : ℕ} {a b : ℤ}
    (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b)
    (f : RationalOrder (p:ℤ) a b→ₗ[ℚ]RationalOrder (p:ℤ) a b)
    (commutes : ∀x,f (rationalRoot p a b*x)=rationalRoot p a b*f x) :
    ∀x,f x=x*f 1 := by
  let K := RationalOrder (p:ℤ) a b
  let e := quarticEquiv large box regular
  let t : ℚ[X]→+*K := e.toRingEquiv.toRingHom.comp (AdjoinRoot.mk (Quartic p a b))
  have tC (r : ℚ) : t (C r)=algebraMap ℚ K r := by
    change e (AdjoinRoot.mk (Quartic p a b) (C r))=_
    rw [AdjoinRoot.mk_C]
    exact e.commutes r
  have tX : t X=rationalRoot p a b := by
    change e (AdjoinRoot.mk (Quartic p a b) X)=_
    rw [AdjoinRoot.mk_X]
    exact quarticEquivRoot large box regular
  have hp (g : ℚ[X]) : f (t g)=t g*f 1 := by
    refine Polynomial.induction_on (motive:=fun h=>f (t h)=t h*f 1) g ?_ ?_ ?_
    · intro r
      rw [tC,←Algebra.smul_def]
      calc
        f (algebraMap ℚ K r)=f (r • (1:K)) := by rw [Algebra.smul_def,mul_one]
        _ = _ := map_smul f r 1
    · intro u v hu hv
      rw [map_add,map_add,hu,hv,add_mul]
    · intro n r ih
      have monomial : t (C r*X^(n+1))=rationalRoot p a b*t (C r*X^n) := by
        rw [pow_succ,←mul_assoc,map_mul,tX,mul_comm]
      rw [monomial,commutes,ih,mul_assoc]
  intro x
  obtain ⟨g,hg⟩ := e.surjective x
  obtain ⟨h,hh⟩ := AdjoinRoot.mk_surjective (g:=Quartic p a b) g
  have eq : t h=x := by
    change e (AdjoinRoot.mk (Quartic p a b) h)=_
    rw [hh,hg]
  rw [←eq]
  exact hp h

theorem isometryScaling {p : ℕ} {a b : ℤ}
    (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b)
    (beta gamma : (RationalOrder (p:ℤ) a b)ˣ)
    (c : RationalOrder (p:ℤ) a b) :
    (∀x y, paired (p:ℤ) a b gamma (c*x) (c*y)=paired (p:ℤ) a b beta x y) ↔
      c*conjugation (p:ℤ) a b c*(beta:RationalOrder (p:ℤ) a b)=gamma := by
  let K := RationalOrder (p:ℤ) a b
  let bar := conjugation (p:ℤ) a b
  let T := Algebra.trace ℚ K
  let eta := etaInv (p:ℤ) a b
  let k : K := (↑gamma⁻¹ : K)*c*bar c
  let d : K := (↑beta⁻¹ : K)
  have eq (x y : K) :
      paired (p:ℤ) a b gamma (c*x) (c*y)-paired (p:ℤ) a b beta x y =
        T ((k-d)*x*bar y*eta) := by
    unfold paired tracePair
    change T ((↑gamma⁻¹ : K)*(c*x)*bar (c*y)*eta)-T (d*x*bar y*eta)=_
    rw [←map_sub,map_mul]
    congr 1
    dsimp only [k]
    ring
  have scale : k=d ↔ c*bar c*(beta:K)=gamma := by
    constructor
    · intro h
      calc
        c*bar c*(beta:K)=(gamma:K)*k*(beta:K) := by
          dsimp only [k]
          rw [←mul_assoc (gamma:K) _ (bar c),←mul_assoc (gamma:K) _ c,gamma.mul_inv,one_mul]
        _ = _ := by rw [h,mul_assoc,show d*(beta:K)=1 from beta.inv_mul,mul_one]
    · intro h
      calc
        k=(↑gamma⁻¹ : K)*(c*bar c*(beta:K))*d := by
          rw [mul_assoc _ _ d,mul_assoc (c*bar c),show (beta:K)*d=1 from beta.mul_inv,mul_one]
          dsimp only [k]
          ring
        _ = _ := by rw [h,gamma.inv_mul,one_mul]
  rw [←scale]
  constructor
  · intro h
    by_contra ne
    let e := quarticEquiv large box regular
    letI : Fact (Irreducible (Quartic p a b)) :=
      ⟨LPPWeilIrreducible.actual large box regular⟩
    have z0 : e.symm (k-d)≠0 :=
      fun z=>ne (sub_eq_zero.mp (e.symm.injective (z.trans (map_zero e.symm).symm)))
    let inv := e ((e.symm (k-d))⁻¹)
    have cancel : (k-d)*inv=1 := by
      dsimp only [inv]
      calc
        (k-d)*e ((e.symm (k-d))⁻¹)=e (e.symm (k-d))*e ((e.symm (k-d))⁻¹) :=
          congrArg (fun x=>x*e ((e.symm (k-d))⁻¹)) (e.apply_symm_apply _).symm
        _ = _ := by rw [←map_mul,mul_inv_cancel₀ z0,map_one]
    let eta0 := includeInt (p:ℤ) a b (LPPIntegralTrace.codifferentInverse (p:ℤ) a b)
    have etaCancel : eta0*eta=1 :=
      etaInverse _ _ _ (LPPIntegralTrace.positiveDenominator large box).ne'
    have zero := eq (inv*eta0) 1
    rw [h,sub_self,map_one,mul_one,←mul_assoc (k-d),cancel,one_mul,etaCancel] at zero
    have nonzero : T 1=(4:ℚ) := by
      change Algebra.trace ℚ K 1=4
      rw [←map_one (algebraMap ℚ K),Algebra.trace_algebraMap_of_basis (rationalBasis (p:ℤ) a b)]
      norm_num
    norm_num [nonzero] at zero
  · intro h x y
    have zero := eq x y
    rw [h,sub_self,zero_mul,zero_mul,zero_mul,map_zero] at zero
    exact sub_eq_zero.mp zero

end LPPPolarizedUniqueness
#print axioms LPPPolarizedUniqueness.frobeniusCentralizer
#print axioms LPPPolarizedUniqueness.isometryScaling
