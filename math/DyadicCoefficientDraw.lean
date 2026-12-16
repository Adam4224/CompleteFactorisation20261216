module

public import PhysicalFiniteSampler
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The dyadic Gaussian acceptance probabilities used by
the bounded coefficient tape, computed by rational arithmetic. -/
namespace DyadicCoefficientDraw
open Finset Real
open scoped BigOperators

def mesh (k : ℕ) : ℚ := (1/2 : ℚ)^k

def arctanTerm (x : ℚ) (i : ℕ) : ℚ :=
  (-1 : ℚ)^i * x^(2*i+1) / (2*i+1 : ℕ)

def arctanPrefix (x : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ range k, arctanTerm x i

def piUpper (k : ℕ) : ℚ :=
  16*arctanPrefix (1/5) k - 4*arctanPrefix (1/239) k + 40*mesh k

private theorem term_bound {x : ℚ} (hx : 0≤x) (h : x≤1/2) (i : ℕ) :
    |(arctanTerm x i : ℝ)| ≤ (1/2 : ℝ)^i := by
  have xr : 0≤(x:ℝ) := by exact_mod_cast hx
  have small : (x:ℝ)≤1/2 := (show (x:ℝ)≤((1/2:ℚ):ℝ) from Rat.cast_le.mpr h).trans_eq (by norm_num)
  have den : (1:ℝ)≤↑(2*i+1 : ℕ) := by exact_mod_cast (by omega : 1≤2*i+1)
  have bound := (pow_le_pow_left₀ xr small (2*i+1)).trans
    (pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (by omega : i≤2*i+1))
  unfold arctanTerm
  push_cast
  rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_nonneg xr]
  norm_num only [abs_neg,abs_one,one_pow,one_mul]
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) (by push_cast at den; exact den)).trans bound

theorem arctan_error {x : ℚ} (hx : 0≤x) (h : x≤1/2) (k : ℕ) :
    |Real.arctan (x:ℝ) - (arctanPrefix x k:ℝ)| ≤ 2*(mesh k:ℝ) := by
  have xr : 0≤(x:ℝ) := by exact_mod_cast hx
  have small : (x:ℝ)≤1/2 := (show (x:ℝ)≤((1/2:ℚ):ℝ) from Rat.cast_le.mpr h).trans_eq (by norm_num)
  have hs : HasSum (fun i => (arctanTerm x i : ℝ)) (Real.arctan (x:ℝ)) := by
    simpa [arctanTerm] using (Real.hasSum_arctan (x:=(x:ℝ))
      (by rw [Real.norm_eq_abs,abs_of_nonneg xr];linarith))
  have tail : Summable (fun i : ℕ => (arctanTerm x (i+k):ℝ)) :=
    (summable_nat_add_iff (f:=fun i => (arctanTerm x i : ℝ)) k).mpr hs.summable
  have major : HasSum (fun i : ℕ => (1/2:ℝ)^i * (1/2:ℝ)^k) (2*(1/2:ℝ)^k) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right ((1/2:ℝ)^k) using 1
    norm_num
  have est (i : ℕ) : ‖(arctanTerm x (i+k):ℝ)‖≤(1/2:ℝ)^i*(1/2:ℝ)^k := by
    rw [Real.norm_eq_abs, ← pow_add]
    exact term_bound hx h (i+k)
  have norm := norm_tsum_le_tsum_norm tail.norm
  have upper := norm.trans ((tail.norm.tsum_le_tsum est major.summable).trans_eq major.tsum_eq)
  have decomp := hs.summable.sum_add_tsum_nat_add k
  rw [hs.tsum_eq] at decomp
  have eq : Real.arctan (x:ℝ) - (arctanPrefix x k:ℝ) =
      ∑' i : ℕ, (arctanTerm x (i+k):ℝ) := by
    unfold arctanPrefix
    push_cast
    linarith only [decomp]
  rw [eq]
  simpa [Real.norm_eq_abs,mesh] using upper

theorem pi_bounds (k : ℕ) : 0≤(piUpper k:ℝ)-Real.pi ∧
    (piUpper k:ℝ)-Real.pi≤80*(mesh k:ℝ) := by
  have h5 := abs_le.mp (arctan_error (x:=1/5) (by norm_num) (by norm_num) k)
  have h239 := abs_le.mp (arctan_error (x:=1/239) (by norm_num) (by norm_num) k)
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,one_div] at h5 h239
  have machin := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [←one_div (5:ℝ),←one_div (239:ℝ)] at machin
  unfold piUpper
  push_cast
  constructor <;> linarith only [h5.1,h5.2,h239.1,h239.2,machin]


def expPrefix (v : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ range k, (-v)^i / (i.factorial : ℚ)

def lowerExp (v : ℚ) (k : ℕ) : ℚ :=
  max 0 (expPrefix v k - 2*mesh k)

private theorem expPrefix_bounds {v : ℚ} (vn : 0≤v) (vh : v≤1/2) {k : ℕ} (kp : 0<k) :
    |exp (-(v:ℝ)) - (expPrefix v k:ℝ)| ≤ 2*(mesh k:ℝ) := by
  have v0 : (0:ℝ)≤v := by exact_mod_cast vn
  have v1 : (v:ℝ)≤1/2 := (show (v:ℝ)≤((1/2:ℚ):ℝ) from Rat.cast_le.mpr vh).trans_eq (by norm_num)
  have vt : |-(v:ℝ)|≤1 := by rw [abs_neg,abs_of_nonneg v0]; linarith
  have h := Real.exp_bound vt kp
  rw [abs_neg,abs_of_nonneg v0] at h
  have fact : (1:ℝ)≤k.factorial := by exact_mod_cast Nat.factorial_pos k
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have prod := mul_le_mul_of_nonneg_right fact (Nat.cast_nonneg k : (0:ℝ)≤k)
  have fac : ((k.succ:ℕ):ℝ)/((k.factorial:ℝ)*k)≤2 := by
    apply (div_le_iff₀ (mul_pos (by positivity) (Nat.cast_pos.mpr kp))).mpr
    push_cast
    linarith
  have c := mul_le_mul (pow_le_pow_left₀ v0 v1 k) fac (by positivity) (by positivity)
  unfold expPrefix mesh
  push_cast
  exact h.trans (c.trans_eq (mul_comm _ _))

theorem lowerExp_bounds {v : ℚ} (vn : 0≤v) (vh : v≤1/2) {k : ℕ} (kp : 0<k) :
    0≤(lowerExp v k:ℝ) ∧ (lowerExp v k:ℝ)≤exp (-(v:ℝ)) ∧
    exp (-(v:ℝ)) - (lowerExp v k:ℝ) ≤ 4*(mesh k:ℝ) := by
  have err := abs_le.mp (expPrefix_bounds vn vh kp)
  have nz := (exp_pos (-(v:ℝ))).le
  unfold lowerExp
  push_cast
  exact ⟨le_max_left _ _, max_le nz (by linarith only [err.1]),
    by linarith only [err.2, le_max_right (0:ℝ) ((expPrefix v k:ℝ) - 2*(mesh k:ℝ))]⟩

private theorem power_diff {x y : ℝ} (xn : 0≤x) (xy : x≤y) (yu : y≤1) (m : ℕ) :
    y^m-x^m≤m*(y-x) := by
  have yn := xn.trans xy
  induction m with
  | zero => simp
  | succ m ih =>
    have lp := pow_le_pow_left₀ xn xy m
    have one := pow_le_one₀ (n := m) yn yu
    have first := mul_le_mul_of_nonneg_right one (sub_nonneg.mpr xy)
    have second := mul_le_mul_of_nonneg_right (xy.trans yu) (sub_nonneg.mpr lp)
    calc
      y^(m+1)-x^(m+1) = y^m*(y-x)+x*(y^m-x^m) := by rw [pow_succ,pow_succ]; ring
      _ ≤ 1*(y-x)+1*(y^m-x^m) := add_le_add first second
      _ ≤ 1*(y-x)+1*((m:ℝ)*(y-x)) := add_le_add_right (mul_le_mul_of_nonneg_left ih zero_le_one) _
      _ = ((m+1:ℕ):ℝ)*(y-x) := by push_cast; ring

private theorem exp_diff {x y : ℝ} (xn : 0≤x) (xy : x≤y) :
    exp (-x) - exp (-y) ≤ y-x := by
  have h := Real.one_sub_le_exp_neg (y-x)
  have ex := (exp_pos (-x)).le
  have one : exp (-x)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr xn)
  have first := mul_le_mul_of_nonneg_left h ex
  have second := mul_le_mul_of_nonneg_right one (sub_nonneg.mpr xy)
  rw [←exp_add,show -x + -(y-x) = -y by ring] at first
  nlinarith only [first,second]


def bits (j : ℕ) := 16*j^12
def halvings (j : ℕ) := 20*j.size+5
def stages (j : ℕ) := 2^(halvings j)
def terms (j : ℕ) := bits j+halvings j+10

def squareRatio (σ : ℕ) (a : ℤ) : ℚ := ((a:ℚ)/σ)^2
def argument (σ j : ℕ) (a : ℤ) : ℚ :=
  piUpper (terms j)*squareRatio σ a/(stages j:ℚ)
def lowerWeight (σ j : ℕ) (a : ℤ) : ℚ :=
  (lowerExp (argument σ j a) (terms j))^(stages j)
def coins (σ j : ℕ) (a : ℤ) : ℕ := ⌊(2:ℚ)^(bits j)*lowerWeight σ j a⌋₊
def weight (σ j : ℕ) (a : ℤ) : ℚ := (coins σ j a:ℚ)/(2:ℚ)^(bits j)

private theorem width_budget (j : ℕ) : 32*(j:ℝ)^20≤(stages j:ℝ) := by
  have h := (Nat.lt_size_self j).le
  have nat : 32*j^20≤stages j := by
    unfold stages halvings
    rw [pow_add,Nat.mul_comm 20 j.size,pow_mul]
    nlinarith only [Nat.pow_le_pow_left h 20]
  exact_mod_cast nat

private theorem resolution (j : ℕ) :
    (stages j:ℝ)*(mesh (terms j):ℝ) = (mesh (bits j):ℝ)/1024 := by
  unfold stages terms mesh
  push_cast
  rw [pow_add,pow_add,one_div_pow,one_div_pow,one_div_pow]
  field_simp
  ring

private theorem ratio_le {σ j : ℕ} (hp : 0<σ) {a : ℤ}
    (ha : a∈FiniteGaussianCost.points σ j) :
    0≤(squareRatio σ a:ℝ) ∧ (squareRatio σ a:ℝ)≤(j:ℝ)^20 := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ha
  have absInt : |a|≤(FiniteGaussianCost.radius σ j:ℤ) := abs_le.mpr ⟨lo,hi⟩
  have bound : |(a:ℝ)|≤(σ:ℝ)*(j:ℝ)^10 := by
    exact_mod_cast (show |a|≤((σ*j^10:ℕ):ℤ) from absInt)
  have sr : (0:ℝ)<σ := Nat.cast_pos.mpr hp
  have div : |(a:ℝ)/σ|≤(j:ℝ)^10 := by
    rw [abs_div,abs_of_pos sr]
    apply (div_le_iff₀ sr).mpr
    linarith only [bound]
  have sq := pow_le_pow_left₀ (abs_nonneg _) div 2
  rw [sq_abs,←pow_mul] at sq
  unfold squareRatio
  push_cast
  exact ⟨sq_nonneg _,sq⟩

private theorem stage_error {σ j : ℕ} (hp : 0<σ) {a : ℤ}
    (ha : a∈FiniteGaussianCost.points σ j) :
    0≤(lowerWeight σ j a:ℝ) ∧
    (lowerWeight σ j a:ℝ)≤GaussianFibres.gaussian σ a ∧
    GaussianFibres.gaussian σ a-(lowerWeight σ j a:ℝ) ≤ (mesh (bits j):ℝ) := by
  let m := stages j
  let k := terms j
  let z : ℝ := (squareRatio σ a:ℝ)
  let v := argument σ j a
  let p : ℝ := piUpper k
  let e : ℝ := mesh k
  have mp : 0<m := by dsimp [m,stages]; positivity
  have kp : 0<k := by dsimp [k,terms]; omega
  have mr : (0:ℝ)<m := Nat.cast_pos.mpr mp
  have en : 0≤e := by dsimp [e,mesh]; positivity
  have pk := pi_bounds k
  change 0≤p-Real.pi ∧ p-Real.pi≤80*e at pk
  have p0 : 0≤p := by linarith only [pk.1,Real.pi_pos]
  have et : e≤(1/2:ℝ)^10 := by
    dsimp only [e,mesh,k]
    push_cast
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    dsimp [terms]; omega
  norm_num at et
  have p5 : p≤5 := by linarith only [pk.2,et,Real.pi_le_four]
  obtain ⟨zn,zu⟩ := ratio_le hp ha
  change 0≤z at zn
  change z≤(j:ℝ)^20 at zu
  have ub : 32*z≤(m:ℝ) := by linarith only [width_budget j,zu]
  have veq : (v:ℝ)=p*z/m := by
    dsimp only [v,p,z,m,k,argument]
    push_cast
    rfl
  have v0 : (0:ℝ)≤v := by rw [veq]; positivity
  have vh : (v:ℝ)≤1/2 := by
    rw [veq]; apply (div_le_iff₀ mr).mpr
    nlinarith only [mul_le_mul_of_nonneg_right p5 zn,ub,zn]
  have vn : 0≤v := by exact_mod_cast v0
  have vq : v≤1/2 := Rat.cast_le.mp
    (show (v:ℝ)≤((1/2:ℚ):ℝ) from vh.trans_eq (by norm_num))
  let b : ℝ := lowerExp v k
  have bnd := lowerExp_bounds vn vq kp
  change 0≤b ∧ b≤exp (-(v:ℝ)) ∧ exp (-(v:ℝ))-b≤4*e at bnd
  have up : exp (-(v:ℝ))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr v0)
  have powgap := (power_diff bnd.1 bnd.2.1 up m).trans
    (mul_le_mul_of_nonneg_left bnd.2.2 mr.le)
  have expid : exp (-(v:ℝ))^m=exp (-(p*z)) := by
    rw [←Real.exp_nat_mul,veq]
    congr 1
    field_simp <;> ring
  have beq : (lowerWeight σ j a:ℝ)=b^m := by
    dsimp only [lowerWeight,b,v,k,m]; push_cast; rfl
  have geq : GaussianFibres.gaussian σ a=exp (-(Real.pi*z)) := by
    dsimp only [GaussianFibres.gaussian,z,squareRatio]
    push_cast
    ring_nf
  have order := mul_le_mul_of_nonneg_right (sub_nonneg.mp pk.1) zn
  have diff := exp_diff (mul_nonneg Real.pi_pos.le zn) order
  have pierr := mul_le_mul_of_nonneg_right pk.2 zn
  have zer := mul_le_mul_of_nonneg_left ub en
  have paid := resolution j
  change (m:ℝ)*e=(mesh (bits j):ℝ)/1024 at paid
  rw [beq,geq]
  constructor
  · exact pow_nonneg bnd.1 _
  constructor
  · calc
      b^m ≤ exp (-(v:ℝ))^m := pow_le_pow_left₀ bnd.1 bnd.2.1 _
      _ = _ := expid
      _ ≤ _ := exp_le_exp.mpr (neg_le_neg order)
  · rw [expid] at powgap
    nlinarith only [diff,pierr,powgap,zer,paid,en,mul_nonneg mr.le en]


private theorem rounding {j σ : ℕ} {a : ℤ} (nz : 0≤lowerWeight σ j a) :
    0≤weight σ j a ∧ weight σ j a≤lowerWeight σ j a ∧
    lowerWeight σ j a-weight σ j a≤mesh (bits j) := by
  let B : ℚ := 2^(bits j)
  let v := lowerWeight σ j a
  have bp : 0<B := by dsimp [B]; positivity
  have lo := Nat.floor_le (mul_nonneg bp.le nz)
  have hi := Nat.lt_floor_add_one (B*v)
  change ((coins σ j a:ℕ):ℚ)≤B*v at lo
  change B*v<(coins σ j a:ℚ)+1 at hi
  change 0≤(coins σ j a:ℚ)/B ∧ (coins σ j a:ℚ)/B≤v ∧ v-(coins σ j a:ℚ)/B≤_
  rw [mesh,one_div_pow]
  refine ⟨by positivity,(div_le_iff₀ bp).mpr (by linarith only [lo]),?_⟩
  change _≤1/B
  rw [sub_le_iff_le_add,← add_div]
  exact (le_div_iff₀ bp).mpr (by linarith only [hi])

theorem weights {σ j : ℕ} (hp : 0<σ) {a : ℤ}
    (ha : a∈FiniteGaussianCost.points σ j) :
    0≤(weight σ j a:ℝ) ∧
    0≤GaussianFibres.gaussian σ a-(weight σ j a:ℝ) ∧
    GaussianFibres.gaussian σ a-(weight σ j a:ℝ)≤FiniteGaussianCost.precision j := by
  obtain ⟨lo,up,err⟩ := stage_error hp ha
  have nz : 0≤lowerWeight σ j a := by exact_mod_cast lo
  obtain ⟨w0,w1,w2⟩ := rounding nz
  have wr0 : 0≤(weight σ j a:ℝ) := by exact_mod_cast w0
  have wr1 : (weight σ j a:ℝ)≤(lowerWeight σ j a:ℝ) := by exact_mod_cast w1
  have wr2 : (lowerWeight σ j a:ℝ)-(weight σ j a:ℝ)≤(mesh (bits j):ℝ) := by exact_mod_cast w2
  have price : FiniteGaussianCost.precision j=2*(mesh (bits j):ℝ) := by
    unfold FiniteGaussianCost.precision mesh bits
    push_cast
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),one_div_pow,←one_div]
    congr 2
    norm_cast
  exact ⟨wr0,sub_nonneg.mpr (wr1.trans up),price ▸ (by linarith only [wr2,err])⟩

def proposalSize (σ j : ℕ) := 2^(2*FiniteGaussianCost.radius σ j).size

theorem proposal_bounds {σ j : ℕ} (hp : 0<σ) (jp : 0<j) :
    (FiniteGaussianCost.points σ j).card ≤ proposalSize σ j ∧
    proposalSize σ j ≤ 6*FiniteGaussianCost.radius σ j := by
  let R := FiniteGaussianCost.radius σ j
  have rp : 0<R := by dsimp [R,FiniteGaussianCost.radius]; positivity
  have card : (FiniteGaussianCost.points σ j).card=2*R+1 := by
    unfold FiniteGaussianCost.points; rw [Int.card_Icc]
    have eq : ((R:ℤ)+1- -(R:ℤ))=((2*R+1:ℕ):ℤ) := by push_cast;ring
    rw [eq,Int.toNat_natCast]
  rw [card]
  refine ⟨Nat.lt_size_self (2*R),?_⟩
  change 2^(2*R).size≤6*R
  cases eq : (2*R).size with
  | zero => simp;omega
  | succ k =>
    have ke : k<(2*R).size := by omega
    have bound := Nat.lt_size.mp ke
    rw [pow_succ]; omega

noncomputable def tape (σ j d : ℕ) :=
  SamplerTransfer.vector
    (SamplerTransfer.draw (FiniteGaussianCost.points σ j)
      (fun a => (weight σ j a:ℝ)) (proposalSize σ j) (j^24)) d

theorem original (j σ d : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (f : List (Option ℤ)→ℝ) (hf : ∀xs,0≤f xs ∧ f xs≤1) :
    |tape σ j d f-SamplerTransfer.vector (SamplerTransfer.ideal σ) d f|
      ≤exp (-(j:ℝ)^10) := by
  obtain ⟨a,b⟩ := proposal_bounds sp (by omega : 0<j)
  exact FiniteGaussianCost.product j σ d jl sp dj _ _
    (by exact_mod_cast a) (by exact_mod_cast b) (fun i hi => (weights sp hi).1)
    (fun i hi => (weights sp hi).2) f hf

end DyadicCoefficientDraw
#print axioms DyadicCoefficientDraw.original
