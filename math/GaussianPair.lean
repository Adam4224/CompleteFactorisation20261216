module

public import GaussianSlice
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! Astra 6.2. The positive Gaussian estimate on the paired rectangular grids.
The second coordinate may have a different Gaussian centre on every first-coordinate
row. Both the numerator and its normalizer are sums on the actual integer lattice. -/

namespace GaussianPair
open Finset GaussianSlice GaussianFibres
open scoped BigOperators Classical

structure Mesh where
  width : ℝ
  step : ℝ
  origin : ℝ
  width_pos : 0 < width
  step_pos : 0 < step
  flat : thetaError (width/step) ≤ 1/2

noncomputable def Mesh.scale (m : Mesh) := m.width/m.step
noncomputable def Mesh.w (m : Mesh) (c : ℝ) := weight m.width m.step m.origin c
noncomputable def Mesh.central (m : Mesh) (c R : ℝ) := window m.width m.step m.origin c R

theorem Mesh.scale_pos (m : Mesh) : 0 < m.scale := div_pos m.width_pos m.step_pos
theorem Mesh.w_pos (m : Mesh) (c : ℝ) (i : ℤ) : 0 < m.w c i := Real.exp_pos _

theorem Mesh.bounds (m : Mesh) (c : ℝ) :
    Summable (m.w c) ∧ m.scale/2 ≤ ∑' i,m.w c i ∧ (∑' i,m.w c i) ≤ 2*m.scale :=
  scaleBounds m.width_pos m.step_pos _ _ m.flat

theorem Mesh.testBound (m : Mesh) (c R A : ℝ) (rz : 0 ≤ R) (f : ℤ → ℝ)
    (fz : ∀ i,0 ≤ f i) (fo : ∀ i,f i ≤ 1) (count : ∑ i∈m.central c R,f i ≤ m.scale*A) :
    (∑' i,m.w c i*f i) ≤ m.scale*(A+4*tail R) := by
  have est := (test m.width_pos m.step_pos rz m.flat f fz fo (a := m.origin) (c := c)).2
  calc
    (∑' i,m.w c i*f i) ≤ (∑ i∈m.central c R,f i)+4*m.scale*tail R := est
    _ ≤ m.scale*A+4*m.scale*tail R := add_le_add_left count _
    _ = _ := by ring

noncomputable def Mesh.outside (m : Mesh) (c R : ℝ) (i : ℤ) : ℝ :=
  if i ∈ m.central c R then 0 else 1

theorem Mesh.outsideBound (m : Mesh) (c R : ℝ) (rz : 0 ≤ R) :
    Summable (fun i => m.w c i * m.outside c R i) ∧
    (∑' i,m.w c i * m.outside c R i) ≤ 4*m.scale*tail R := by
  have z (i) : 0 ≤ m.outside c R i := by unfold Mesh.outside; split <;> norm_num
  have o (i) : m.outside c R i ≤ 1 := by unfold Mesh.outside; split <;> norm_num
  have h := test m.width_pos m.step_pos rz m.flat (m.outside c R) z o (a := m.origin) (c := c)
  have cancel : (∑ i∈m.central c R,m.outside c R i)=0 := sum_eq_zero (by
    intro i hi; simp [Mesh.outside,hi])
  have h2 : (∑' i,m.w c i * m.outside c R i) ≤ (∑ i∈m.central c R,m.outside c R i)+4*m.scale*tail R := h.2
  exact ⟨h.1,by simpa only [cancel,zero_add] using h2⟩

noncomputable def gridWeight (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ) (p : ℤ × ℤ) :=
  x.w cx p.1 * y.w (cy p.1) p.2

theorem gridSummable (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ) :
    Summable (gridWeight x y cx cy) := by
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (x.w_pos cx p.1).le (y.w_pos _ p.2).le)).2
  constructor
  · intro i; exact (y.bounds (cy i)).1.mul_left (x.w cx i)
  · simp only [gridWeight,tsum_mul_left]
    exact Summable.of_nonneg_of_le (fun i => mul_nonneg (x.w_pos cx i).le
      (tsum_nonneg (fun j => (y.w_pos _ j).le)))
      (fun i => mul_le_mul_of_nonneg_left (y.bounds (cy i)).2.2 (x.w_pos cx i).le)
      ((x.bounds cx).1.mul_right (2*y.scale))

theorem denominator (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ) :
    x.scale*y.scale/4 ≤ ∑' p,gridWeight x y cx cy p := by
  have total := gridSummable x y cx cy
  have rows := (summable_prod_of_nonneg (f := gridWeight x y cx cy)
    (fun p => mul_nonneg (x.w_pos _ _).le (y.w_pos _ _).le)).1 total
  rw [total.tsum_prod]
  simp only [gridWeight,tsum_mul_left] at rows ⊢
  calc
    x.scale*y.scale/4 = x.scale/2*(y.scale/2) := by ring
    _ ≤ (∑' i,x.w cx i)*(y.scale/2) := mul_le_mul_of_nonneg_right (x.bounds cx).2.1 (div_nonneg y.scale_pos.le (by norm_num))
    _ = ∑' i,x.w cx i*(y.scale/2) := tsum_mul_right.symm
    _ ≤ _ := ((x.bounds cx).1.mul_right _).tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_left (y.bounds (cy i)).2.1 (x.w_pos _ _).le) rows.2

theorem testSummable (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ) (f g : ℤ → ℝ)
    (fz : ∀ i,0 ≤ f i) (fo : ∀ i,f i ≤ 1) (gz : ∀ i,0 ≤ g i) (go : ∀ i,g i ≤ 1) :
    Summable (fun p : ℤ×ℤ => gridWeight x y cx cy p*(f p.1*g p.2)) := by
  have wz (p) : 0 ≤ gridWeight x y cx cy p := mul_nonneg (x.w_pos _ _).le (y.w_pos _ _).le
  exact Summable.of_nonneg_of_le (fun p => mul_nonneg (wz p) (mul_nonneg (fz _) (gz _)))
    (fun p => mul_le_of_le_one_right (wz p) ((mul_le_of_le_one_right (fz _) (go _)).trans (fo _)))
    (gridSummable x y cx cy)

theorem numerator (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ) (R A B : ℝ)
    (rz : 0 ≤ R) (bz : 0 ≤ B) (f g : ℤ → ℝ)
    (fz : ∀ i,0 ≤ f i) (fo : ∀ i,f i ≤ 1) (gz : ∀ i,0 ≤ g i) (go : ∀ i,g i ≤ 1)
    (outer : ∑ i∈x.central cx R,f i ≤ x.scale*A)
    (inner : ∀ i∈x.central cx R,∑ j∈y.central (cy i) R,g j ≤ y.scale*B) :
    (∑' p : ℤ×ℤ,gridWeight x y cx cy p*(f p.1*g p.2)) ≤
      x.scale*y.scale*((A+4*tail R)*(B+4*tail R)+8*tail R) := by
  have ts := testSummable x y cx cy f g fz fo gz go
  have tz : 0 ≤ tail R := (Real.exp_pos _).le
  let J (i : ℤ) := ∑' j,y.w (cy i) j*g j
  let H := y.scale*(B+4*tail R)
  have hz : 0 ≤ H := mul_nonneg y.scale_pos.le (add_nonneg bz (by positivity))
  have Eq (i j : ℤ) : gridWeight x y cx cy (i,j)*(f i*g j) =
      (x.w cx i*f i)*(y.w (cy i) j*g j) := by unfold gridWeight; ring
  have rowSum (i : ℤ) : (∑' j,gridWeight x y cx cy (i,j)*(f i*g j)) = (x.w cx i*f i)*J i := by
    simp_rw [Eq]; rw [tsum_mul_left]
  have jSumm (i) : Summable (fun j => y.w (cy i) j*g j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (y.w_pos _ _).le (gz j))
      (fun j => mul_le_of_le_one_right (y.w_pos _ _).le (go j)) (y.bounds (cy i)).1
  have jBound (i) : J i ≤ 2*y.scale := ((jSumm i).tsum_le_tsum (fun j => mul_le_of_le_one_right
    (y.w_pos _ j).le (go j)) (y.bounds (cy i)).1).trans (y.bounds (cy i)).2.2
  have whole := (summable_prod_of_nonneg (f := fun p : ℤ×ℤ => gridWeight x y cx cy p*(f p.1*g p.2))
    (fun p => mul_nonneg (mul_nonneg (x.w_pos _ _).le (y.w_pos _ _).le) (mul_nonneg (fz _) (gz _)))).1 ts
  simp_rw [rowSum] at whole
  have sumF : Summable (fun i => x.w cx i*f i) := (test x.width_pos x.step_pos rz x.flat f fz fo (a := x.origin) (c := cx)).1
  have out := x.outsideBound cx R rz
  have per (i) : (x.w cx i*f i)*J i ≤ (x.w cx i*f i)*H+(x.w cx i*x.outside cx R i)*(2*y.scale) := by
    by_cases hi : i ∈ x.central cx R
    · simp only [Mesh.outside,if_pos hi,mul_zero,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (y.testBound _ _ _ rz g gz go (inner i hi))
        (mul_nonneg (x.w_pos _ _).le (fz _))
    · simp only [Mesh.outside,if_neg hi,mul_one]
      apply le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (x.w_pos _ _).le (fz _)) hz)
      exact (mul_le_mul_of_nonneg_left (jBound i) (mul_nonneg (x.w_pos _ _).le (fz _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (x.w_pos _ _).le (fo i)) (mul_nonneg (by norm_num) y.scale_pos.le))
  rw [ts.tsum_prod]
  simp_rw [rowSum]
  have bound := whole.2.tsum_le_tsum per ((sumF.mul_right H).add (out.1.mul_right (2*y.scale)))
  rw [(sumF.mul_right H).tsum_add (out.1.mul_right (2*y.scale)),tsum_mul_right,tsum_mul_right] at bound
  exact bound.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (x.testBound _ _ _ rz f fz fo outer) hz)
    (mul_le_mul_of_nonneg_right out.2 (mul_nonneg (by norm_num) y.scale_pos.le))).trans_eq (by dsimp [H]; ring))

theorem probability (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ) (R A B : ℝ)
    (rz : 0 ≤ R) (az : 0 ≤ A) (bz : 0 ≤ B) (f g : ℤ → ℝ)
    (fz : ∀ i,0 ≤ f i) (fo : ∀ i,f i ≤ 1) (gz : ∀ i,0 ≤ g i) (go : ∀ i,g i ≤ 1)
    (outer : ∑ i∈x.central cx R,f i ≤ x.scale*A)
    (inner : ∀ i∈x.central cx R,∑ j∈y.central (cy i) R,g j ≤ y.scale*B) :
    (∑' p : ℤ×ℤ,gridWeight x y cx cy p*(f p.1*g p.2))/(∑' p,gridWeight x y cx cy p)
      ≤ 4*((A+4*tail R)*(B+4*tail R)+8*tail R) := by
  let L := (A+4*tail R)*(B+4*tail R)+8*tail R
  have t : 0 ≤ tail R := (Real.exp_pos _).le
  have Lz : 0 ≤ L := by dsimp [L]; positivity
  have den := denominator x y cx cy
  have pos : 0 < x.scale*y.scale/4 := div_pos (mul_pos x.scale_pos y.scale_pos) (by norm_num)
  apply (div_le_iff₀ (pos.trans_le den)).2
  apply (numerator x y cx cy R A B rz bz f g fz fo gz go outer inner).trans
  calc
    x.scale*y.scale*L = (4*L)*(x.scale*y.scale/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left den (mul_nonneg (by norm_num) Lz)

end GaussianPair
#print axioms GaussianPair.denominator
#print axioms GaussianPair.numerator
#print axioms GaussianPair.probability
