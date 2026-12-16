module

public import DeterminantMomentBound
public import Mathlib.Data.Nat.Size
public import TiltedPhysicalPrefix

@[expose] public section

/-! Astra 6.2. The determinant moment for the observed, divided coordinates.
The exponent here is computed from the saddle for the specified dyadic
smoothness cutoff. The determinant length is derived from the two points. -/
noncomputable section
namespace PhysicalDeterminantMoment
open Finset Filter Real
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalCommonContent SignedPhases DeterminantContentMoment
open scoped BigOperators Classical Topology

theorem determinantSize (g : Geometry) (n : ℕ) (r : Root g n) {K d : ℕ} (kd : K∣r.k.natAbs)
    (d3 : 3≤d) (width : g.width ≤ (2:ℝ)^(d^3)) : K.size≤d^4 := by
  have kp : 0<r.k.natAbs := Int.natAbs_pos.mpr (kNonzero g n r)
  have dk := Nat.le_of_dvd kp kd
  have det := congrArg Int.natAbs r.detEq
  rw [Int.natAbs_mul] at det
  have qp : 0<r.q.natAbs := Int.natAbs_pos.mpr r.qpos.ne'
  have kk : r.k.natAbs≤(PairGeometry.det g.a g.b g.A g.B).natAbs := by
    rw [det]
    simpa only [one_mul] using Nat.mul_le_mul_right r.k.natAbs (show 1≤r.q.natAbs from qp)
  have tri : |(g.a:ℝ)*g.B-(g.A:ℝ)*g.b|≤|(g.a:ℝ)*g.B|+|(g.A:ℝ)*g.b| := abs_sub _ _
  rw [abs_mul,abs_mul] at tri
  have m := add_le_add (mul_le_mul g.ba g.bB (abs_nonneg _) g.wp.le)
                       (mul_le_mul g.bA g.bb (abs_nonneg _) g.wp.le)
  have comp : (K:ℝ)≤2*g.width^2 := by
    have cast : (K:ℝ)≤((PairGeometry.det g.a g.b g.A g.B).natAbs:ℝ) := Nat.cast_le.mpr (dk.trans kk)
    rw [Nat.cast_natAbs,PairGeometry.det,Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_mul] at cast
    linarith only [cast,tri,m,show 2*g.width^2=g.width*g.width+g.width*g.width by ring]
  have wcmp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g.wp.le width 2) (by norm_num : (0:ℝ)≤2)
  have strict : 1+d^3*2<d^4 := by
    nlinarith only [Nat.mul_le_mul_right (d^3) d3,show 1<d^3 by
      exact one_lt_pow₀ (by omega : 1<d) (by decide)]
  have diff : 2*((2:ℝ)^(d^3))^2 < 2^(d^4) := by
    calc 2*((2:ℝ)^(d^3))^2 = (2:ℝ)^((d^3*2)+1) := by
           rw [pow_succ' (2:ℝ) (d^3*2), pow_mul (2:ℝ) (d^3) 2]
         _ < _ := by
           apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
           rw [Real.log_pow,Real.log_pow]
           exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (show (d^3*2)+1<d^4 by omega))
             (Real.log_pos (by norm_num))
  exact Nat.size_le.mpr (by exact_mod_cast ((comp.trans wcmp).trans_lt diff))

theorem physical (A ε : ℝ) (ep : 0<ε) :
    ∀ᶠ d : ℕ in atTop,∀(g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (form : FieldForm g n r a) (K : ℕ) (kp : 0<K) (kd : K∣r.k.natAbs) (hk : a.h.natAbs.Coprime K)
    (I : leftInterval g n r a) (J : rightInterval g n r a)
    (e : ℕ) (u : ℝ),64≤e → 2048≤u → 256*TiltedPrimeBand.L u≤u →
    let Y := log (((2^e:ℕ):ℝ))
    let β := SmoothRatios.saddle e (u*Y)
    g.width≤(2:ℝ)^(d^3) → u≤Y → (d:ℝ)*log (8*u)≤A*Y →
    let k := r.k.natAbs
    let x := leftWindow g n r a I
    let y := rightWindow g n r a J
    let left := (∑ j : Fin k, (((x.residue j).gcd K:ℕ):ℝ)^(4*(1-β)))/k
    let right := (∑ j : Fin k, (((y.residue j).gcd K:ℕ):ℝ)^(4*(1-β)))/k
    left = right ∧ 1≤left ∧ left<1+ε := by
  filter_upwards [eventually_ge_atTop 3, DeterminantMomentBound.uniform (128*A) ε ep] with d d3 price
  intro g n r a form K kp kd hk I J e u wide big slow Y β width uy rel k x y left right
  have definitionY : Y=log (((2^e:ℕ):ℝ)) := rfl
  have fixed := TiltedPhysicalPrefix.saddleAt e wide big slow (definitionY ▸ uy)
  have nonneg : 0≤4*(1-β) := by
    have bo : β≤1 := by simpa only [β,definitionY] using fixed.2.1
    linarith only [bo]
  have low : 3/4≤β := fixed.1
  have slope := (DyadicSaddle.steep e wide u β big
    (by linarith only [low] : 1/2≤β)
    (by simpa only [β,definitionY] using fixed.2.1)
    (by simpa only [β,definitionY] using fixed.2.2)).1
  rw [←definitionY] at slope
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have yp : 0<Y := by linarith only [big,uy]
  have pay : 4*(1-β)≤128*A/(d:ℝ) := by
    apply (le_div_iff₀ dp).mpr
    apply (mul_le_mul_iff_left₀ yp).mp
    nlinarith only [mul_le_mul_of_nonneg_left slope dp.le,rel]
  have target := price K (4*(1-β)) kp
    (by exact_mod_cast determinantSize g n r kd d3 width) nonneg pay
  have phases := DeterminantContentMoment.physical g n r a form K kp kd hk I J (4*(1-β))
  have fact : moment (4*(1-β)) K = _ := (primeProduct (4*(1-β)) kp).trans
    (prod_congr rfl (fun p hp => primePower _ (Nat.prime_of_mem_primeFactors hp) _))
  have same : left=moment (4*(1-β)) K := phases.1.trans fact.symm
  exact ⟨phases.1.trans phases.2.symm,same ▸ target⟩

end PhysicalDeterminantMoment
#print axioms PhysicalDeterminantMoment.physical
