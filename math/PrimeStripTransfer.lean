module

public import PrincipalStrip
public import HassePrimeSupply

@[expose] public section

/-! Astra 6.2. The local zero expansion and the ordinary critical-line
condition supply the exact finite prime-prefix inputs of (D1) and (D3). -/
noncomputable section
namespace PrimeStripTransfer
open Finset Set CharacterPhases MangoldtPerron MangoldtStrip EulerCutoff PrimePowerRemoval PrimeLogTransform
open scoped Classical BigOperators

def Data (B Z : ℝ) : Prop := ∃G : ℂ→ℂ,(∀s:ℂ,s.re∈Icc left 2 → DifferentiableAt ℂ G s) ∧
  (∀s:ℂ,s.re=2 → G s=logDer (1:Character 1) s-1/(s-1)) ∧
  (∀s:ℂ,s.re∈Icc left 2 → ∃J:Finset ℂ,∃mult:ℂ→ℕ,
    (∀ρ∈J,ρ.re=1/2) ∧ (∑ρ∈J,(mult ρ:ℝ))≤Z*Real.log (2+|s.im|) ∧
    ‖G s+∑ρ∈J,(mult ρ:ℂ)/(s-ρ)‖≤B*Real.log (2+|s.im|)+2)

theorem source {B Z : ℝ} (data : Data B Z) : PrincipalStrip.Source (B+Z/d+4) := by
  obtain ⟨G,hol,eq,loc⟩ := data
  refine ⟨G,hol,eq,?_⟩
  intro s hs
  obtain ⟨J,f,zeros,count,err⟩ := loc s hs
  let l := Real.log (2+|s.im|)
  have ln : 1/2≤l := by
    have p := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at p
    have t := Real.log_le_log (by norm_num : (0:ℝ)<2) (le_add_of_nonneg_right (_root_.abs_nonneg s.im))
    dsimp only [l];linarith only [p,t]
  have h := LocalZeroStrip.finiteLogDerivative (z:=G s) dpos hs.1 J f zeros count err
  change ‖G s‖≤B*l+2+Z*l/d at h
  change ‖G s‖≤(B+Z/d+4)*l
  linarith only [h,ln,show Z*l/d=Z/d*l by ring]

def constant (C : ℝ) := ((4*8^(2*d))*(2/d))*(C*growthConst)
def W (C T : ℝ) (c : ℕ) := 3+2*constant C*(2+Real.log (2+T))*(c:ℝ)^(3*d)

theorem Wnonneg {C T : ℝ} (cz : 0≤C) (tz : 0≤T) (c : ℕ) : 0≤W C T c := by
  have g := growthPos
  have dp := dpos
  have l := Real.log_nonneg (show 1≤2+T by linarith)
  dsimp [W,constant];positivity

theorem bandOfSource {C : ℝ} (cz : 0≤C) (src : PrincipalStrip.Source C) {a c : ℕ} (ap : 0<a)
    {T ξ : ℝ} (height : |ξ|≤T) {n : ℕ} (mem : n∈Finset.Icc a c) :
    ‖partialSum (mangoldt ξ) n-main ξ n‖≤W C T c*Real.sqrt n := by
  have np := ap.trans_le (Finset.mem_Icc.mp mem).1
  have n₁ : 1≤(n:ℝ) := by exact_mod_cast np
  have nx : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have d₀ : 0≤3*d := by have := dpos;positivity
  have exp₀ : 0≤left+2*d := by dsimp [left];linarith only [dpos]
  have exp₁ : left+2*d≤1 := by norm_num [left,d,SmoothPrefixTransfer.eta]
  have k₀ : 0≤constant C := by dsimp [constant];have := dpos;have := growthPos;positivity
  have u₀ : 0≤size 1 (-ξ) := zero_le_one.trans (sizeOne Nat.zero_lt_one _)
  have vmax : size 1 (-ξ)≤2+Real.log (2+T) := by
    simp only [size,Nat.cast_one,one_mul,_root_.abs_neg]
    exact add_le_add_right (Real.log_le_log (by positivity) (add_le_add_right height 2)) 2
  have power : ((n+1:ℕ):ℝ)^(left+2*d)≤2*(Real.sqrt n*(c:ℝ)^(3*d)) := by
    have q := Real.rpow_le_rpow (Nat.cast_nonneg (n+1)) (show ((n+1:ℕ):ℝ)≤2*(n:ℝ) by push_cast;linarith only [n₁]) exp₀
    rw [Real.mul_rpow (by norm_num) nx.le] at q
    have one : (2:ℝ)^(left+2*d)≤2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exp₁
    apply q.trans (mul_le_mul one _ (Real.rpow_nonneg nx.le _) (by norm_num))
    rw [show left+2*d=1/2+(3*d) by dsimp [left];ring,Real.rpow_add nx,←Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow nx.le (Nat.cast_le.mpr (Finset.mem_Icc.mp mem).2) d₀) (Real.sqrt_nonneg _)
  have val := PrincipalStrip.weak cz src ξ np
  have price := mul_le_mul (mul_le_mul_of_nonneg_left vmax k₀) power (Real.rpow_nonneg (Nat.cast_nonneg (n+1)) _)
    (mul_nonneg k₀ (u₀.trans vmax))
  have one : 1≤Real.sqrt n := (Real.le_sqrt (by norm_num) nx.le).mpr (by simpa using n₁)
  change _≤(3+2*constant C*(2+Real.log (2+T))*(c:ℝ)^(3*d))*Real.sqrt n
  change ‖partialSum (mangoldt ξ) n-main ξ n‖≤((4*8^(2*d))*(2/d))*(C*(growthConst*size 1 (-ξ)))*_+3 at val
  rw [show ((4*(8:ℝ)^(2*d))*(2/d))*(C*(growthConst*size 1 (-ξ)))=constant C*size 1 (-ξ) by dsimp [constant];ring] at val
  nlinarith only [val,price,one]

theorem band {B Z : ℝ} (bz : 0≤B) (zz : 0≤Z) (data : Data B Z) {a c : ℕ} (ap : 0<a)
    {T ξ : ℝ} (height : |ξ|≤T) {n : ℕ} (mem : n∈Finset.Icc a c) :
    ‖partialSum (mangoldt ξ) n-main ξ n‖≤W (B+Z/d+4) T c*Real.sqrt n := by
  exact bandOfSource (by have := dpos;positivity) (source data) ap height mem

end PrimeStripTransfer
#print axioms PrimeStripTransfer.band
