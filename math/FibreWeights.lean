module

public import CoefficientLaw

@[expose] public section

/-! Astra 6.2. Relative change of a countable positive mass on an arbitrary
supported root restriction, for signed observations. -/
noncomputable section
namespace FibreWeights
open CoefficientLaw
open scoped Classical

def mean {α : Type*} (a f : α→ℝ) := (∑'i,a i*f i)/(∑'i,a i)

theorem tilted {α : Type*} {a b : α→ℝ} {l u : ℝ} (lp : 0<l) (lu : l≤u)
    (sa : Summable a) (sb : Summable b) (bz : ∀i,0≤b i) (bp : 0<∑'i,b i)
    (low : ∀i,l*b i≤a i) (high : ∀i,a i≤u*b i) (f : α→ℝ) (hf : ∀i,|f i|≤1) :
    |mean a f| ≤ |mean b f| + (u/l-1)*mean b (fun i => |f i|) := by
  let r := fun i => a i-l*b i
  have rz (i) : 0≤r i := sub_nonneg.mpr (low i)
  have rh (i) : r i≤(u-l)*b i := by dsimp only [r];rw [sub_mul];linarith only [high i]
  have sr : Summable r := sa.sub (sb.mul_left l)
  have sf := boundedMul sb bz f hf
  have rf := boundedMul sr rz f hf
  have af := boundedMul sb bz (fun i => |f i|) (fun i => by simpa only [abs_abs] using hf i)
  have th : |∑'i,r i*f i|≤(u-l)*(∑'i,b i*|f i|) := by
    rw [←Real.norm_eq_abs,←tsum_mul_left]
    apply (norm_tsum_le_tsum_norm rf.norm).trans
    apply rf.norm.tsum_le_tsum _ (af.mul_left (u-l))
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rz i),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (rh i) (abs_nonneg _)
  have nId : (∑'i,a i*f i)=l*(∑'i,b i*f i)+(∑'i,r i*f i) := by
    rw [←tsum_mul_left,←(sf.mul_left l).tsum_add rf]
    exact tsum_congr (fun i => by dsimp only [r];ring)
  have den := (sb.mul_left l).tsum_le_tsum low sa
  rw [tsum_mul_left] at den
  have lb := mul_pos lp bp
  have ap := lb.trans_le den
  have pos : 0≤l*|∑'i,b i*f i|+(u-l)*(∑'i,b i*|f i|) :=
    add_nonneg (mul_nonneg lp.le (abs_nonneg _)) (mul_nonneg (sub_nonneg.mpr lu) (tsum_nonneg fun i => mul_nonneg (bz i) (abs_nonneg _)))
  unfold mean
  rw [abs_div,abs_of_pos ap,abs_div,abs_of_pos bp,nId]
  have top := (abs_add_le (l*(∑'i,b i*f i)) (∑'i,r i*f i)).trans
    (add_le_add_right th _)
  rw [abs_mul,abs_of_pos lp] at top
  apply (div_le_div_of_nonneg_right top ap.le).trans
  apply (div_le_div_of_nonneg_left pos lb den).trans_eq
  field_simp [lp.ne',bp.ne'] <;> ring

theorem maskMass {α : Type*} (S : Set α) (a : α→ℝ) (f : α→ℝ) :
    (fun i => a i * S.indicator f i)=(fun i => S.indicator a i*f i) := by
  funext i
  by_cases h : i∈S <;> simp [Set.indicator,h]

theorem positive {α : Type*} {b : α→ℝ} (sb : Summable b) (bz : ∀i,0≤b i) {j : α} (h : 0<b j) :
    0<∑'i,b i := h.trans_le (sb.le_tsum j (fun i _ => bz i))

def conditioned {α β : Type*} (a : α→ℝ) (t : α→β) (S : Set β) (f : β→ℝ) :=
  (∑' c,a c*S.indicator f (t c))/(∑' c,a c*S.indicator (fun _ => 1) (t c))

theorem conditioned_eq {α β : Type*} (t : α→β) (a : α→ℝ) (sa : Summable a) (az : ∀i,0≤a i)
    (S : Set β) (f : β→ℝ) (hf : ∀j,|f j|≤1) :
    conditioned a t S f=mean (S.indicator (mass a t)) f := by
  have sf (j) : |S.indicator f j|≤1 := by by_cases h : j∈S <;> simp [Set.indicator,h,hf]
  have so (j) : |S.indicator (fun _ => (1:ℝ)) j|≤1 := by by_cases h : j∈S <;> simp [Set.indicator,h]
  unfold conditioned mean
  rw [←(regroup t a sa az _ sf).tsum_eq,←(regroup t a sa az _ so).tsum_eq,maskMass,maskMass]
  simp only [mul_one]

theorem transfer {α β : Type*} (t : α→β) (a : α→ℝ) (sa : Summable a) (az : ∀i,0≤a i)
    (b : β→ℝ) (bz : ∀j,0≤b j) {l u : ℝ} (lp : 0<l) (lu : l≤u)
    (low : ∀j,l*b j≤mass a t j) (high : ∀j,mass a t j≤u*b j)
    (S : Set β) (witness : ∃j∈S,0<b j) (f : β→ℝ) (hf : ∀j,|f j|≤1) :
    |conditioned a t S f|≤|mean (S.indicator b) f|+(u/l-1)*mean (S.indicator b) (fun j => |f j|) := by
  have sm := massSummable t a sa az
  have sb : Summable b := Summable.of_nonneg_of_le bz
    (fun j => (le_div_iff₀ lp).mpr ((mul_comm _ _).le.trans (low j))) (sm.div_const l)
  have si := sb.indicator S
  have masked (j) : 0≤S.indicator b j := by by_cases h : j∈S <;> simp [Set.indicator,h,bz]
  obtain ⟨j,hj,pj⟩ := witness
  have p : 0<S.indicator b j := by simpa [Set.indicator,hj] using pj
  rw [conditioned_eq t a sa az S f hf]
  apply tilted lp lu (sm.indicator S) si masked (positive si masked p)
  · intro i;by_cases h : i∈S <;> simp [Set.indicator,h,low]
  · intro i;by_cases h : i∈S <;> simp [Set.indicator,h,high]
  · exact hf

end FibreWeights
#print axioms FibreWeights.tilted
#print axioms FibreWeights.transfer
