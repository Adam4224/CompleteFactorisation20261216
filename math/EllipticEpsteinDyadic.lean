module

public import EllipticEpsteinLattice
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Astra 6.2. A one-sided Epstein estimate from the exact lattice points in
dyadic shells. The absolute constant is intentionally larger than the
covolume residue and costs no change in the implemented trial schedule. -/

noncomputable section
namespace EllipticEpsteinDyadic
open EllipticReducedKronecker EllipticGaussReduction EllipticEpsteinLattice Finset Real
open scoped Classical BigOperators
set_option maxHeartbeats 4300000

def shell (q : Form) (k : ℕ) : Finset (Σ _ : ℤ,ℤ) :=
  (countBox q ((2:ℝ)^(k+1))).filter (fun z=>
    (2:ℤ)^k≤value q z.2 z.1 ∧ value q z.2 z.1<(2:ℤ)^(k+1))

def term (q : Form) (s : ℝ) (k : ℕ) : ℝ :=
  ∑z∈shell q k,(value q z.2 z.1:ℝ)^(-s)

def energy (q : Form) (s : ℝ) : ℝ := ∑'k : ℕ,term q s k

def tail (q : Form) : ℝ := 2*(xWidth q 2+yWidth q 2)+1

def smallRatio : ℝ := sqrt 2/2

def mainRatio (s : ℝ) : ℝ := (2:ℝ)^(1-s)

private theorem smallRatio_range : 0≤smallRatio ∧ smallRatio<1 := by
  refine ⟨by unfold smallRatio; positivity,?_⟩
  change sqrt 2/2<1
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have e : sqrt 2<2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith only [e]

private theorem mainRatio_range {s : ℝ} (s1 : 1<s) :
    0≤mainRatio s ∧ mainRatio s<1 := by
  refine ⟨by unfold mainRatio; positivity,?_⟩
  unfold mainRatio
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

private theorem sqrtDyadic (k : ℕ) : sqrt ((2:ℝ)^(k+1))=sqrt 2*(sqrt 2)^k := by
  have eq (j : ℕ) : sqrt ((2:ℝ)^j)=(sqrt 2)^j := by
    induction j with
    | zero => simp
    | succ n h =>
      rw [pow_succ',sqrt_mul (by norm_num : (0:ℝ)≤2),h,pow_succ']
  rw [eq,pow_succ']

private theorem widths (q : Form) (k : ℕ) :
    xWidth q ((2:ℝ)^(k+1))=xWidth q 2*(sqrt 2)^k ∧
      yWidth q ((2:ℝ)^(k+1))=yWidth q 2*(sqrt 2)^k := by
  simp only [xWidth,yWidth,sqrtDyadic]
  constructor <;> ring

private theorem shellCard (q : Form) (a0 : 0<q.1) (d0 : disc q<0) (k : ℕ) :
    ((shell q k).card:ℝ)≤16*(2:ℝ)^k/sqrt (-(disc q:ℝ))+tail q*(sqrt 2)^k := by
  let X := (2:ℝ)^(k+1)
  have X0 : 0≤X := by dsimp [X]; positivity
  have a := Nat.card_congr (boxEquiv q a0 d0 X X0)
  have ca : Nat.card ↥(countBox q X)=(countBox q X).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have h := pointBound q a0 d0 X0
  rw [a,ca] at h
  have cf : ((shell q k).card:ℝ)≤(countBox q X).card := by
    apply Nat.cast_le.mpr
    exact card_filter_le (s:=countBox q X)
      (p:=fun z=>(2:ℤ)^k≤value q z.2 z.1 ∧ value q z.2 z.1<(2:ℤ)^(k+1))
  have x := (widths q k).1
  have y := (widths q k).2
  change xWidth q X=_ at x
  change yWidth q X=_ at y
  rw [x,y,show X=(2:ℝ)^k*2 by simp only [X,pow_succ]] at h
  have r1 : 1≤sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have pw : 1≤(sqrt 2)^k := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) r1 k
  apply cf.trans (h.trans ?_)
  unfold tail
  rw [show 8*((2:ℝ)^k*2)/sqrt (-(disc q:ℝ))=16*(2:ℝ)^k/sqrt (-(disc q:ℝ)) by ring]
  linarith only [pw]

private theorem rpowDyadic (k : ℕ) (s : ℝ) :
    (((2:ℝ)^k):ℝ)^(-s)=((2:ℝ)^(-s))^k := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

theorem termBound (q : Form) (a0 : 0<q.1) (d0 : disc q<0) {s : ℝ} (s1 : 1<s) (k : ℕ) :
    term q s k≤(16/sqrt (-(disc q:ℝ)))*(mainRatio s)^k+tail q*smallRatio^k := by
  have tail0 : 0≤tail q := by unfold tail xWidth yWidth; positivity
  have h₀ : (0:ℝ)<(2:ℝ)^k := by positivity
  have second : sqrt 2*((2:ℝ)^(-s))≤smallRatio := by
    unfold smallRatio
    have hs : (2:ℝ)^(-s)≤(2:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at hs
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)
  have ratio : (2:ℝ)*((2:ℝ)^(-s))=mainRatio s := by
    rw [mainRatio,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  have each {z : Σ _ : ℤ,ℤ} (hz : z∈shell q k) :
      (value q z.2 z.1:ℝ)^(-s)≤(((2:ℝ)^k):ℝ)^(-s) := by
    have p := (mem_filter.mp hz).2.1
    have hk : (2:ℝ)^k≤(value q z.2 z.1:ℝ) := by exact_mod_cast p
    exact Real.rpow_le_rpow_of_nonpos h₀ hk (by linarith)
  calc
    _ ≤ ∑_z∈shell q k,(((2:ℝ)^k):ℝ)^(-s) := sum_le_sum (fun _ h=>each h)
    _ = (shell q k).card*(((2:ℝ)^k):ℝ)^(-s) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (16*(2:ℝ)^k/sqrt (-(disc q:ℝ))+tail q*(sqrt 2)^k)*(((2:ℝ)^k):ℝ)^(-s) :=
      mul_le_mul_of_nonneg_right (shellCard q a0 d0 k) (by positivity)
    _ = (16/sqrt (-(disc q:ℝ)))*(mainRatio s)^k+
          tail q*(sqrt 2*((2:ℝ)^(-s)))^k := by
      rw [rpowDyadic,←ratio,mul_pow,mul_pow]
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) second _) tail0) _

theorem summableTerms (q : Form) (a0 : 0<q.1) (d0 : disc q<0) {s : ℝ} (s1 : 1<s) :
    Summable (term q s) := by
  obtain ⟨a,b⟩ := mainRatio_range s1
  obtain ⟨c,d⟩ := smallRatio_range
  have A := (summable_geometric_of_lt_one a b).mul_left (16/sqrt (-(disc q:ℝ)))
  have B := (summable_geometric_of_lt_one c d).mul_left (tail q)
  exact Summable.of_nonneg_of_le (fun k=>sum_nonneg (fun _ _=>by
    have h : 0≤(value q ‹Σ _ : ℤ,ℤ›.2 ‹Σ _ : ℤ,ℤ›.1:ℝ) := by
      have e := (mem_filter.mp ‹_∈shell q k›).2.1
      exact (by positivity : (0:ℝ)≤(2:ℝ)^k).trans (by exact_mod_cast e)
    positivity)) (termBound q a0 d0 s1) (A.add B)

theorem energyBound (q : Form) (a0 : 0<q.1) (d0 : disc q<0) {s : ℝ} (s1 : 1<s) :
    energy q s≤(16/sqrt (-(disc q:ℝ)))/(1-mainRatio s)+tail q/(1-smallRatio) := by
  obtain ⟨a,b⟩ := mainRatio_range s1
  obtain ⟨c,d⟩ := smallRatio_range
  have A := (summable_geometric_of_lt_one a b).mul_left (16/sqrt (-(disc q:ℝ)))
  have B := (summable_geometric_of_lt_one c d).mul_left (tail q)
  have bound := (summableTerms q a0 d0 s1).tsum_le_tsum (termBound q a0 d0 s1) (A.add B)
  rw [A.tsum_add B,tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one a b,
    tsum_geometric_of_lt_one c d,←div_eq_mul_inv,←div_eq_mul_inv] at bound
  exact bound

theorem mainQuotient {s : ℝ} (s1 : 1<s) (s2 : s≤2) :
    (s-1)/(1-mainRatio s)≤2/log 2 := by
  let u := (s-1)*log 2
  have log0 : 0<log 2 := log_pos (by norm_num)
  have log1 : log 2≤1 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith
  have u0 : 0<u := mul_pos (sub_pos.mpr s1) log0
  have u1 : u≤1 := by
    dsimp only [u]
    have h := mul_le_mul (show s-1≤1 by linarith) log1 log0.le (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have up : 1+u≤exp u := by simpa only [add_comm] using Real.add_one_le_exp u
  have step : u/(1+u)≤1-mainRatio s := by
    have h := inv_anti₀ (by positivity : 0<1+u) up
    have eq : mainRatio s=exp (-u) := by
      rw [mainRatio,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      congr 1
      dsimp [u]
      ring
    rw [eq,Real.exp_neg]
    have id : u/(1+u)=1-(1+u)⁻¹ := by field_simp [show 1+u≠0 by positivity] <;> ring
    rw [id]
    linarith only [h]
  have x0 : 0<u/(1+u) := by positivity
  calc
    _ ≤ (s-1)/(u/(1+u)) := div_le_div_of_nonneg_left (by linarith) x0 step
    _ = (1+u)/log 2 := by
      dsimp [u]
      field_simp [log0.ne',show s-1≠0 by linarith,show 1+(s-1)*log 2≠0 by positivity]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [u1]) log0.le

theorem residueUpper (q : Form) (a0 : 0<q.1) (d0 : disc q<0) {s : ℝ} (s1 : 1<s) (s2 : s≤2) :
    (s-1)*energy q s ≤ 32/(sqrt (-(disc q:ℝ))*log 2)+(s-1)*(tail q/(1-smallRatio)) := by
  have m := energyBound q a0 d0 s1
  have e := mul_le_mul_of_nonneg_left m (by linarith : 0≤s-1)
  have gain := mul_le_mul_of_nonneg_left (mainQuotient s1 s2)
    (by positivity : 0≤16/sqrt (-(disc q:ℝ)))
  calc
    _ ≤ _ := e
    _ = (16/sqrt (-(disc q:ℝ)))*((s-1)/(1-mainRatio s))+
        (s-1)*(tail q/(1-smallRatio)) := by ring
    _ ≤ _ := by
      refine (add_le_add_left gain _).trans_eq ?_
      ring

end EllipticEpsteinDyadic

#print axioms EllipticEpsteinDyadic.residueUpper
