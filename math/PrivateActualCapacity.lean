module

public import PrivateWindowMinimum
public import Mathlib.Data.Nat.Size

@[expose] public section

noncomputable section
namespace PrivateActualCapacity
open Filter Finset Real MainRoutedSchedule MainRoutedRational PrivateWindowPopulations PrivateWindowMinimum
open FifthWindowCase FifthOwnRationalPopulation IntegerInputScales
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1500000

private theorem linearPow {a : ℕ} (h : 16≤a) : 1024*(a+1)≤2^a := by
  induction a,h using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

private theorem exponential {s k n : ℕ} (sb : 2*n.size+16≤s) (kb : k≤2*n) :
    128*s*(k+1)≤2^s := by
  let a := s-n.size
  have eq : s=a+n.size := by dsimp only [a]; omega
  have big : 16≤a := by dsimp only [a]; omega
  have first : 256*s≤2^a := by
    have h := linearPow big
    omega
  have second : k+1≤2*(2^n.size) := by have := Nat.lt_size_self n; omega
  have res : 128*s*(k+1)≤(2^a)*(2^n.size) := by
    have c := Nat.mul_le_mul_left (128*s) second
    have d := Nat.mul_le_mul_right (2^n.size) first
    nlinarith only [c,d]
  simpa only [←pow_add,←eq] using res

private theorem countLe {N : ℕ} (j : Fin 5) (sz : 1≤N.size.size) (big : 100000000≤topBits N) :
    MainRoutedSchedule.count N j≤2*N.size := by
  have m : 0≤mass j ∧ mass j≤1 := by fin_cases j <;> norm_num [mass]
  have target : (normTargetBits N:ℝ)≤N.size := Nat.cast_le.mpr (by unfold normTargetBits; omega)
  have inv : 1/(N.size.size:ℝ)≤1 := (div_le_one (by exact_mod_cast (show 0<N.size.size by omega))).mpr
    (by exact_mod_cast sz)
  have large : (100000000:ℝ)≤topBits N := by exact_mod_cast big
  have e : (1:ℝ)≤tagBits N j := by
    have z := mul_le_mul_of_nonneg_right (xfracRange j).1 (Nat.cast_nonneg (topBits N) : 0≤(topBits N:ℝ))
    linarith only [z,(tagApprox (N:=N) j).1,large]
  have a := mul_le_mul_of_nonneg_right (show 1+1/(N.size.size:ℝ)≤2 by linarith) m.1
  have c := mul_le_mul_of_nonneg_right (show (1+1/(N.size.size:ℝ))*mass j≤2 by linarith only [a,m.2])
    (Nat.cast_nonneg (normTargetBits N) : (0:ℝ)≤normTargetBits N)
  have d := mul_le_mul_of_nonneg_left e (show (0:ℝ)≤2*(N.size:ℝ) by positivity)
  apply Nat.ceil_le.mpr
  push_cast
  apply (div_le_iff₀ (zero_lt_one.trans_le e)).mpr
  linarith only [d,c,target]

private theorem prices {s k T : ℕ} (spos : 0<s) (le : s≤T) (power : 128*s*(k+1)≤2^s) :
    let P:=lowEdge s
    let b:=⌊(P:ℝ)/(16*log (2*(P:ℝ)))⌋₊
    k≤b ∧ 2^s≤64*T*(b+1-k) := by
  intro P b
  have eq : 2*P=2^s := by
    dsimp only [P,lowEdge]; rw [←pow_succ',show s-1+1=s by omega]
  have rEq : 2*(P:ℝ)=(2:ℝ)^s := by exact_mod_cast eq
  have l : log (2*(P:ℝ))=(s:ℝ)*log 2 := by rw [rEq,Real.log_pow]
  have positive : 0<log (2*(P:ℝ)) := by rw [l]; exact mul_pos (Nat.cast_pos.mpr spos) (log_pos (by norm_num))
  have top : log (2*(P:ℝ))≤s := by
    rw [l]
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg s)
    linarith only [h]
  have natPrice : 64*s*(k+1)≤P := by nlinarith only [power,eq]
  have kk : (64:ℝ)*(s:ℝ)*((k:ℝ)+1)≤P := by exact_mod_cast natPrice
  have bs : (P:ℝ)/(16*log (2*(P:ℝ))) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have bl := (div_lt_iff₀ (mul_pos (by norm_num) positive)).mp bs
  have bt := mul_le_mul_of_nonneg_left top (show 0≤16*((b:ℝ)+1) by positivity)
  have sr : (0:ℝ)<s := Nat.cast_pos.mpr spos
  have bige : k≤b := by
    by_contra! he
    have k1 : (b:ℝ)+1≤k := by exact_mod_cast he
    nlinarith only [kk,bl,bt,mul_le_mul_of_nonneg_left k1 sr.le,sr]
  refine ⟨bige,?_⟩
  have final : 2*P≤64*s*(b+1-k) := by
    have base : 2*(P:ℝ)≤64*(s:ℝ)*(((b:ℝ)+1)-k) := by nlinarith only [kk,bl,bt,sr]
    exact_mod_cast (show (2:ℝ)*(P:ℝ) ≤ 64*(s:ℝ)*((b+1-k:ℕ):ℝ) by
      rw [Nat.cast_sub (by omega : k≤b+1),Nat.cast_add_one]; exact base)
  rw [←eq]
  exact final.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))

theorem bands :
    ∀ᶠ N : ℕ in atTop,(∀j,radius N j≤centre N j) ∧
      ∀ i : Bin N, MainRoutedSchedule.count N i.1 ≤ capacity i ∧
      2^(expn i) ≤ (64*topBits N)*(capacity i+1-MainRoutedSchedule.count N i.1) := by
  filter_upwards [MainRoutedSchedule.windowBounds,MainRoutedSchedule.smallTime,PrivateWindowPopulations.ranges,
    (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 1] with N win big ranges sz
  constructor
  · intro j
    have b : centre N j-radius N j ∈ Icc (centre N j-radius N j) (centre N j+radius N j) := mem_Icc.mpr ⟨le_rfl,by omega⟩
    have pos := ranges.1 ⟨j,_,b⟩
    change 0<centre N j-radius N j at pos
    omega
  · intro i
    have hh:=win i.1 (expn i) i.2.property
    have frac:=mul_le_mul_of_nonneg_right (xfracRange i.1).1 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
    have upper:=mul_le_mul_of_nonneg_right (xfracRange i.1).2 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
    have large : (100000000:ℝ)≤topBits N := by exact_mod_cast big.1
    have d : 1≤mainDegree N := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
    have time : (N.size.size:ℝ)≤timeBits N := Nat.cast_le.mpr (by
      simpa only [one_mul,timeBits] using Nat.mul_le_mul_right N.size.size d)
    have step : ((expn i-1:ℕ):ℝ)≤expn i := Nat.cast_le.mpr (Nat.sub_le _ _)
    have sb : 2*N.size.size+16≤expn i := by exact_mod_cast
      (show 2*(N.size.size:ℝ)+16≤expn i by linarith only [time,big.2.1,hh.1,frac,large,step])
    have top : expn i≤topBits N := by exact_mod_cast
      (show (expn i:ℝ)≤topBits N by linarith only [upper,hh.2,large])
    exact prices (ranges.1 i) top (exponential sb (countLe i.1 sz big.1))

end PrivateActualCapacity
#print axioms PrivateActualCapacity.bands
