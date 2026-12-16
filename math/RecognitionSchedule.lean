module

public import RecognitionMesh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Astra 6.2. Eventual parameter selection for arbitrary log smoothness
cutoff between V^(1/3) and V^(2/3). This includes both recognition scales. -/
noncomputable section
namespace RecognitionSchedule
open Real Filter Asymptotics
open scoped Topology Classical

def omega (V : ℝ) := 1/Real.log V
def length (V Y : ℝ) := 2*⌈V/(2*((1-2*omega V)*Y))⌉₊
def centre (V Y : ℝ) := V/(length V Y:ℝ)
def width (V Y : ℝ) := omega V*Y
def root (V : ℝ) := V^(1/3:ℝ)

theorem rootCube {V : ℝ} (vz : 0≤V) : (root V)^3=V := by
  dsimp [root];rw [←Real.rpow_natCast,←Real.rpow_mul vz];norm_num

theorem rootEventually : Tendsto root atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)

theorem expDominates (C a : ℝ) (ap : 0<a) (n : ℕ) :
    ∀ᶠ V : ℝ in atTop,C*(V+1)^n≤Real.exp (a*root V) := by
  let K := |C| * 2^n+1
  have kpos : 0<K := by dsimp only [K];positivity
  have o := (isLittleO_pow_exp_pos_mul_atTop (3*n) ap).bound (one_div_pos.mpr kpos)
  filter_upwards [rootEventually.eventually o,eventually_ge_atTop (1:ℝ)] with V hv v₁
  have vz : 0≤V := by linarith
  have rx : 0≤root V := Real.rpow_nonneg vz _
  change ‖root V^(3*n)‖≤(1/K)*‖Real.exp (a*root V)‖ at hv
  rw [Real.norm_eq_abs,_root_.abs_of_nonneg (pow_nonneg rx _),Real.norm_eq_abs,
    _root_.abs_of_nonneg (Real.exp_pos _).le, pow_mul,rootCube vz] at hv
  have f := mul_le_mul_of_nonneg_left hv kpos.le
  have g : K*(1/K*Real.exp (a*root V))=Real.exp (a*root V) := by field_simp [kpos.ne']
  rw [g] at f
  have size : V+1≤2*V := by linarith only [v₁]
  have p := pow_le_pow_left₀ (by linarith : 0≤V+1) size n
  rw [mul_pow] at p
  have abs := _root_.le_abs_self C
  calc
    _ ≤ |C| * (V+1)^n := mul_le_mul_of_nonneg_right abs (by positivity)
    _ ≤ |C| * (2^n*V^n) := mul_le_mul_of_nonneg_left p (_root_.abs_nonneg _)
    _ ≤ K*V^n := by dsimp only [K];nlinarith only [pow_nonneg vz n]
    _ ≤ _ := f

theorem setup {V Y : ℝ} (v₁ : 1≤V) (logLarge : 400≤Real.log V)
    (rootLow : 6≤root V) (slow : 2*Real.log V≤root V)
    (small : root V≤Y) (big : Y≤(root V)^2) :
    let k := length V Y
    let b := centre V Y
    let w := width V Y
    Even k ∧ 2≤k ∧ (k:ℝ)*b=V ∧ root V≤(k:ℝ) ∧ root V/3≤b ∧ b≤V ∧
      2≤w ∧ w≤b/100 ∧ b+w≤Y ∧ (k:ℝ)≤V/((1-2*omega V)*Y)+2 := by
  intro k b w
  have vp : 0<V := by linarith only [v₁]
  have rp : 0<root V := by linarith only [rootLow]
  have y₁ : 1≤Y := by linarith only [small,rootLow]
  have yPos : 0<Y := by linarith
  have lpos : 0<Real.log V := by linarith only [logLarge]
  have op : 0<omega V := one_div_pos.mpr lpos
  have omax : omega V≤1/400 := one_div_le_one_div_of_le (by norm_num) logLarge
  let a := (1-2*omega V)*Y
  have ap : 0<a := mul_pos (by linarith only [omax]) yPos
  have smallA : Y/2≤a := by
    have c := mul_le_mul_of_nonneg_right (show 1/2≤1-2*omega V by linarith only [omax]) yPos.le
    dsimp only [a];linarith only [c]
  have aY : a≤Y := mul_le_of_le_one_left yPos.le (by linarith only [op])
  have vY : (root V)*Y≤V := by
    have h := mul_le_mul_of_nonneg_left big rp.le
    nlinarith only [h,rootCube vp.le]
  have lowK := Nat.le_ceil (V/(2*a))
  have highK := Nat.ceil_lt_add_one (div_nonneg vp.le (by positivity : 0≤2*a))
  change V/(2*a)≤(⌈V/(2*a)⌉₊:ℝ) at lowK
  have digits : (k:ℝ)=2*(⌈V/(2*a)⌉₊:ℝ) := by dsimp [k,length,a];push_cast;ring
  have bounds : V/a≤(k:ℝ) ∧ (k:ℝ)≤V/a+2 := by rw [digits];constructor <;> linarith only [lowK,highK,show V/a=2*(V/(2*a)) by field_simp [ap.ne'] <;> ring]
  have kr : root V≤(k:ℝ) := (le_div_iff₀ ap).mpr
    ((mul_le_mul_of_nonneg_left aY rp.le).trans vY) |>.trans bounds.1
  have kp : 0<(k:ℝ) := rp.trans_le kr
  have kv : (k:ℝ)*b=V := by dsimp [b,centre];change (k:ℝ)*(V/k)=V;field_simp
  have mid : b≤a := (div_le_iff₀ kp).mpr (by linarith only [(div_le_iff₀ ap).mp bounds.1])
  have yV : 2*Y≤V := by nlinarith only [vY,mul_nonneg (show 0≤root V-2 by linarith only [rootLow]) yPos.le]
  have inv := div_le_div_of_nonneg_left vp.le (by linarith only [yPos] : 0<Y/2) smallA
  have kY : (k:ℝ)*Y≤3*V := by
    have bnd := bounds.2.trans (add_le_add_left inv 2)
    have eq : V/(Y/2)+2=(2*V+2*Y)/Y := by field_simp [yPos.ne'] <;> ring
    have c := (le_div_iff₀ yPos).mp (bnd.trans_eq eq)
    linarith only [c,yV]
  have y3 : Y/3≤b := by
    change Y/3≤V/k
    apply (le_div_iff₀ kp).mpr;linarith only [kY]
  have wlim : w≤b/100 := by
    have n := mul_le_mul_of_nonneg_right omax yPos.le
    change omega V*Y≤b/100
    linarith only [n,y3,yPos]
  have w₁ : 2≤w := by
    change 2≤1/Real.log V*Y
    rw [one_div_mul_eq_div,le_div_iff₀ lpos];linarith only [slow,small]
  have k₂ : (2:ℕ)≤k := by exact_mod_cast (show (2:ℝ)≤k by linarith only [kr,rootLow])
  refine ⟨even_two.mul_right _,k₂,kv,kr,(div_le_div_of_nonneg_right small (by norm_num)).trans y3,
    mid.trans (aY.trans (by linarith only [yV,yPos])),w₁,wlim,?_,bounds.2⟩
  change b+omega V*Y≤Y
  dsimp [a] at mid;nlinarith only [mid,mul_nonneg op.le yPos.le]

theorem eventuallySetup :
    ∀ᶠ V : ℝ in atTop,1≤V ∧ 400≤Real.log V ∧ 6≤root V ∧ 2*Real.log V≤root V := by
  have o := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 400,
    rootEventually.eventually_ge_atTop 6,o] with V v l r e
  have ll : 0≤Real.log V := by linarith only [l]
  have rz : 0≤root V := by linarith only [r]
  change ‖Real.log V‖≤1/2*‖root V‖ at e
  simp only [Real.norm_eq_abs,_root_.abs_of_nonneg ll,_root_.abs_of_nonneg rz] at e
  exact ⟨v,l,r,by linarith only [e]⟩

end RecognitionSchedule
#print axioms RecognitionSchedule.expDominates
#print axioms RecognitionSchedule.setup
#print axioms RecognitionSchedule.eventuallySetup
