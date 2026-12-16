module

public import BitEllipticFrobeniusSecants
public import BitEllipticDegreeQuadratic

@[expose] public section

/-! Astra 6.2. Hasse's inequality for the actual short model follows
from the nonnegative degree of the single endomorphism [t]−[2]F. -/

noncomputable section
namespace BitEllipticInputHasse
open GuardedEllipticArithmetic EllipticVeluDescent FastEllipticShortOrbits
open BitEllipticGenericDegree BitEllipticDegreeQuadratic
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem trace_square {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (source : (model a b).Δ ≠ 0) (p3 : 3 < p) :
    EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point)^2 ≤ 4*(p:ℤ) := by
  let K := AlgebraicClosure (ZMod p)
  let g := generator (K := K) source
  let F := frobenius (a := a) (b := b) (K := K)
  let t := EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point)
  have two : (2:K) ≠ 0 := by
    intro bad
    have badBase : (2:ZMod p) = 0 := (algebraMap (ZMod p) K).injective (by simpa only [map_ofNat,map_zero] using bad)
    exact (shortCharacteristics p p3).1 badBase
  let D (X : Odd (a := a) (b := b) (K := K)) : ℤ := (degree two X:ℤ)
  have d0 : D 0=0 := by
    dsimp only [D]
    exact_mod_cast degree_zero (a := a) (b := b) two
  have pl (X Y : Odd (a := a) (b := b) (K := K)) : D (X+Y)+D (X-Y)=2*(D X+D Y) := by
    dsimp only [D]
    exact_mod_cast degree_parallelogram source two X Y
  have dg : D g=1 := by
    dsimp only [D,g]
    exact_mod_cast degree_generator source two
  have dF : D (F g)=(p:ℤ) := by
    dsimp only [D,F]
    rw [degree_frobenius,degree_generator source two,mul_one]
  have dSub : D (g-F g)=(Nat.card (model a b).toAffine.Point:ℤ) := by
    dsimp only [D,F,g]
    rw [BitEllipticFrobeniusSecants.minus_degree source p3 two]
  have pr : pair D g (F g)=t := by
    have e := degree_sub D pl g (F g)
    rw [dSub,dg,dF] at e
    dsimp only [t,EllipticTraceExceptions.trace]
    omega
  have identity : D (t • g-(2:ℤ) • F g)=4*(p:ℤ)-t^2 := by
    rw [degree_sub D pl,degree_zsmul D d0 pl,degree_zsmul D d0 pl,
      pair_zsmul_left D d0 pl,pair_zsmul_right D d0 pl,dg,dF,pr]
    ring
  have nn : 0 ≤ D (t • g-(2:ℤ) • F g) := by dsimp only [D]; positivity
  change t^2 ≤ 4*(p:ℤ)
  omega

theorem trace_bound {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (source : (model a b).Δ ≠ 0) (p3 : 3 < p) :
    |(EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point):ℝ)| ≤ 2*Real.sqrt (p:ℝ) := by
  have h := trace_square source p3
  have hr : (EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point):ℝ)^2 ≤ 4*(p:ℝ) := by
    exact_mod_cast h
  have sq : (EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point):ℝ)^2 ≤
      (2*Real.sqrt (p:ℝ))^2 := by
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),show (2:ℝ)^2=4 by norm_num] using hr
  simpa only [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.sqrt (p:ℝ))] using sq_le_sq.mp sq

end BitEllipticInputHasse

set_option linter.hashCommand false in
#print axioms BitEllipticInputHasse.trace_bound
