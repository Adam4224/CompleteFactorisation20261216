module

public import GaussianCells
public import GaussianPair

@[expose] public section

/-! Astra 6.2. Mass omitted from the genuine two-dimensional Gaussian
grid by either standardized tail and either physical low-value strip. -/
noncomputable section
namespace GaussianMarginals
open Finset GaussianPair GaussianSlice GaussianCells GaussianFibres
open scoped BigOperators Classical

theorem swapQ {ρ τ : ℝ} (tp : 0<τ) (unit : ρ^2+τ^2=1) (s t : ℝ) :
    Q ρ τ s t=Q ρ τ t s := by
  unfold Q;field_simp [tp.ne']
  linear_combination (s^2-t^2)*unit

structure Axis where
  width : ℝ
  step : ℝ
  origin : ℝ
  center : ℝ
  wp : 0<width
  sp : 0<step

def Axis.mesh (x : Axis) (f : ℝ) (fp : 0<f) (flat : thetaError ((f*x.width)/x.step)≤1/2) : Mesh :=
  ⟨f*x.width,x.step,x.origin,mul_pos fp x.wp,x.sp,flat⟩
def coord (x : Axis) (i : ℤ) := (pos x.origin x.step i-x.center)/x.width
def joint (x y : Axis) (ρ τ : ℝ) (p : ℤ×ℤ) := GaussianCells.weight ρ τ (coord x p.1) (coord y p.2)
def centre (x y : Axis) (ρ : ℝ) (i : ℤ) := y.center+ρ*y.width*coord x i

theorem factor (x y : Axis) {ρ τ : ℝ} (tp : 0<τ)
    (ax : thetaError ((1*x.width)/x.step)≤1/2) (ay : thetaError ((τ*y.width)/y.step)≤1/2) (p : ℤ×ℤ) :
    joint x y ρ τ p=gridWeight (x.mesh 1 zero_lt_one ax) (y.mesh τ tp ay) x.center (centre x y ρ) p := by
  dsimp only [joint,GaussianCells.weight,gridWeight,Axis.mesh,Mesh.w,GaussianSlice.weight,gaussian,Q,coord,centre]
  rw [←Real.exp_add,one_mul]
  congr 1
  field_simp [tp.ne',x.wp.ne',y.wp.ne'] <;> ring

theorem interchangeable (x y : Axis) {ρ τ : ℝ} (tp : 0<τ) (unit : ρ^2+τ^2=1) (p : ℤ×ℤ) :
    joint x y ρ τ p=joint y x ρ τ p.swap := by
  dsimp only [joint,GaussianCells.weight,Prod.swap]
  rw [swapQ tp unit]

theorem rowUpper (x y : Mesh) (cx : ℝ) (cy : ℤ→ℝ) (f : ℤ→ℝ) (fz : ∀i,0≤f i) (fo : ∀i,f i≤1) :
    (∑'p : ℤ×ℤ,gridWeight x y cx cy p*f p.1)≤(∑'i,x.w cx i*f i)*(2*y.scale) := by
  have ts := testSummable x y cx cy f (fun _ => 1) fz fo (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [mul_one] at ts
  have zs (p : ℤ×ℤ) : 0≤gridWeight x y cx cy p*f p.1 :=
    mul_nonneg (mul_nonneg (x.w_pos _ _).le (y.w_pos _ _).le) (fz _)
  have whole := (summable_prod_of_nonneg zs).mp ts
  have fs : Summable (fun i => x.w cx i*f i) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (x.w_pos _ _).le (fz i)) (fun i => mul_le_of_le_one_right (x.w_pos _ _).le (fo i))
    (x.bounds cx).1
  have row (i : ℤ) : (∑'j : ℤ, gridWeight x y cx cy (i,j)*f i)=(x.w cx i*f i)*(∑'j,y.w (cy i) j) := by
    rw [←tsum_mul_left];congr 1;funext j;unfold gridWeight;ring
  rw [ts.tsum_prod,←tsum_mul_right]
  apply whole.2.tsum_le_tsum _ (fs.mul_right _)
  intro i
  rw [row]
  exact mul_le_mul_of_nonneg_left (y.bounds (cy i)).2.2 (mul_nonneg (x.w_pos _ _).le (fz _))

theorem marginal (x y : Mesh) (cx : ℝ) (cy : ℤ→ℝ) (f : ℤ→ℝ) (fz : ∀i,0≤f i) (fo : ∀i,f i≤1)
    {U : ℝ} (uz : 0≤U) (bound : (∑'i,x.w cx i*f i)≤U) :
    (∑'p : ℤ×ℤ,gridWeight x y cx cy p*f p.1)/(∑'p : ℤ×ℤ,gridWeight x y cx cy p)≤8*U/x.scale := by
  have yPos := y.scale_pos
  have xPos := x.scale_pos
  have low := denominator x y cx cy
  apply (div_le_iff₀ ((by positivity : 0<x.scale*y.scale/4).trans_le low)).mpr
  calc
    _ ≤ U*(2*y.scale) := (rowUpper x y cx cy f fz fo).trans (mul_le_mul_of_nonneg_right bound (by positivity))
    _ = (8*U/x.scale)*(x.scale*y.scale/4) := by field_simp [xPos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

theorem tailBound (x y : Mesh) (cx : ℝ) (cy : ℤ→ℝ) {R : ℝ} (rz : 0≤R) :
    (∑'p : ℤ×ℤ,gridWeight x y cx cy p*x.outside cx R p.1)/(∑'p : ℤ×ℤ,gridWeight x y cx cy p)≤32*tail R := by
  have xp := x.scale_pos
  have tz := (Real.exp_pos _ : 0<tail R)
  apply (marginal x y cx cy (x.outside cx R) (U := 4 * x.scale * tail R)
    (fun i => by unfold Mesh.outside;split <;> norm_num) (fun i => by unfold Mesh.outside;split <;> norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) xp.le) tz.le) (x.outsideBound cx R rz).2).trans_eq
  field_simp [xp.ne'] <;> ring

def strip (m : Mesh) (L : ℝ) := window 1 m.step m.origin 0 L

theorem stripCount (m : Mesh) {L : ℝ} (lz : 0≤L) : ((strip m L).card:ℝ)≤1+2*L/m.step := by
  let a := ⌈(-L-m.origin)/m.step⌉
  let b := ⌊(L-m.origin)/m.step⌋
  have shape : strip m L=Icc a b := by simp [strip,window,a,b]
  rw [shape,Int.card_Icc]
  by_cases pos : 0≤b+1-a
  · have A := Int.le_ceil ((-L-m.origin)/m.step)
    have B := Int.floor_le ((L-m.origin)/m.step)
    change _≤(a:ℝ) at A;change (b:ℝ)≤_ at B
    rw [←Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg pos]
    push_cast
    have h := sub_le_sub B A
    rw [←sub_div,show L-m.origin-(-L-m.origin)=2*L by ring] at h
    linarith only [h]
  · rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge pos))];push_cast
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) lz) m.step_pos.le)

def mask (x : Mesh) (L : ℝ) (i : ℤ) : ℝ := if i∈strip x L then 1 else 0
theorem smallStrip (x y : Mesh) (cx : ℝ) (cy : ℤ→ℝ) {L : ℝ} (lz : 0≤L) :
    (∑'p : ℤ×ℤ,gridWeight x y cx cy p*mask x L p.1)/(∑'p : ℤ×ℤ,gridWeight x y cx cy p)
    ≤8*(x.step+2*L)/x.width := by
  have sum : (∑'i,x.w cx i*mask x L i)≤1+2*L/x.step := by
    rw [tsum_eq_sum (s := strip x L) (fun i hi => by simp [mask,hi])]
    apply (sum_le_sum (s := strip x L) (g := fun _ => (1:ℝ)) (fun i hi => ?_)).trans
    · simpa using stripCount x lz
    · simp only [mask,if_pos hi,mul_one,Mesh.w,GaussianSlice.weight,gaussian,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  have xs := x.step_pos
  apply (marginal x y cx cy (mask x L) (fun i => by unfold mask;split <;> norm_num)
    (fun i => by unfold mask;split <;> norm_num) (by positivity) sum).trans_eq
  dsimp only [Mesh.scale];field_simp [xs.ne',x.width_pos.ne']

def prob (x y : Axis) (ρ τ : ℝ) (f : ℤ×ℤ → ℝ) :=
  (∑'p : ℤ×ℤ,joint x y ρ τ p*f p)/(∑'p : ℤ×ℤ,joint x y ρ τ p)

theorem swapProb (x y : Axis) {ρ τ : ℝ} (tp : 0<τ) (unit : ρ^2+τ^2=1) (f : ℤ×ℤ → ℝ) :
    prob x y ρ τ f=prob y x ρ τ (fun p => f p.swap) := by
  unfold prob
  have den := (Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ×ℤ => joint y x ρ τ p)
  have num := (Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ×ℤ => joint y x ρ τ p*f p.swap)
  simp only [Equiv.prodComm_apply,Prod.swap_swap] at num den
  simp_rw [interchangeable x y tp unit]
  rw [num,den]

theorem axisBounds (x y : Axis) {ρ τ R L : ℝ} (tp : 0<τ) (rz : 0≤R) (lz : 0≤L)
    (ax : thetaError ((1*x.width)/x.step)≤1/2) (ay : thetaError ((τ*y.width)/y.step)≤1/2) :
    prob x y ρ τ (fun p => (x.mesh 1 zero_lt_one ax).outside x.center R p.1)≤32*tail R ∧
    prob x y ρ τ (fun p => mask (x.mesh 1 zero_lt_one ax) L p.1)≤8*(x.step+2*L)/x.width := by
  unfold prob
  simp_rw [factor x y tp ax ay]
  constructor
  · exact tailBound _ _ _ _ rz
  · simpa only [Axis.mesh,one_mul] using (smallStrip (x.mesh 1 zero_lt_one ax)
      (y.mesh τ tp ay) x.center (centre x y ρ) lz)

end GaussianMarginals
#print axioms GaussianMarginals.factor
#print axioms GaussianMarginals.interchangeable
#print axioms GaussianMarginals.tailBound
#print axioms GaussianMarginals.smallStrip
#print axioms GaussianMarginals.swapProb
#print axioms GaussianMarginals.axisBounds
