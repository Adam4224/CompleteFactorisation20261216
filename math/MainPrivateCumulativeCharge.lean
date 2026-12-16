module

public import MainPrivateScreenPrice
public import Mathlib.Data.Nat.Size
public import MainPrivateEntropyLimit

@[expose] public section

noncomputable section
namespace MainPrivateCumulativeCharge
open Filter Finset Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation MainRoutedSchedule
open PrivateWindowPopulations MainPrivateScreenCharge
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2300000

private theorem sizes :
    ∀ᶠ N : ℕ in atTop, 6≤N.size ∧ ∀ j : Fin 5, 0<k N j ∧ k N j≤N.size ∧ radius N j≤N.size := by
  filter_upwards [PrivateWindowPopulations.ranges, InputDegreeScale.sizeTop.eventually_ge_atTop 6] with N R six
  refine ⟨six,?_⟩
  intro j
  have inBand : Bands N j (centre N j) := mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have cpos : 0<centre N j := R.1 ⟨j,centre N j,inBand⟩
  have kp : 0<k N j := by
    by_contra! z
    have e := Nat.eq_zero_of_le_zero z
    change MainRoutedSchedule.count N j=0 at e
    simp only [centre,e,Nat.cast_zero,div_zero,Nat.floor_zero] at cpos
    omega
  have m : 0≤mass j ∧ mass j≤1 := by fin_cases j <;> norm_num [mass]
  have ns : normTargetBits N≤N.size := by unfold normTargetBits; omega
  have l := Nat.floor_le (div_nonneg (mul_nonneg m.1 (Nat.cast_nonneg (normTargetBits N))) (Nat.cast_nonneg (k N j)))
  change (centre N j:ℝ)≤_ at l
  have ck := (le_div_iff₀ (Nat.cast_pos.mpr kp)).mp l
  have low := mul_le_mul_of_nonneg_right (show (1:ℝ)≤centre N j by exact_mod_cast cpos) (Nat.cast_nonneg (k N j))
  have high := mul_le_mul_of_nonneg_right m.2 (Nat.cast_nonneg (normTargetBits N))
  have count : k N j≤N.size := Nat.le_trans (by exact_mod_cast (show (k N j:ℝ)≤normTargetBits N by linarith only [ck,low,high])) ns
  have f:=mul_le_mul_of_nonneg_right ((xfracRange j).2.trans (by norm_num : (25/36:ℝ)≤1)) (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
  have e:tagBits N j≤topBits N := Nat.cast_le.mp ((tagApprox (N:=N) j).2.trans (by simpa only [one_mul] using f))
  have top : topBits N≤N.size := by
    unfold topBits
    have h := Nat.div_le_self (N.size-5) (2*kTop N)
    omega
  exact ⟨kp,count,(Nat.div_le_self _ _).trans (e.trans top)⟩

def entropy (N : ℕ) := ∑ j : Fin 5,(k N j:ℝ)*log (k N j:ℝ)
def rankCost (N : ℕ) := log 16384 + 2*log (N.size.size:ℝ)
theorem logBound :
    ∀ᶠ N : ℕ in atTop,log (MainPrivateScreenPrice.cost N:ℝ) ≤
      log (1024*3^5) + 12*log (N.size:ℝ) + entropy N + ∑ j : Fin 5,(k N j:ℝ)*rankCost N := by
  filter_upwards [sizes] with N size
  let n:=N.size
  let b:=N.size.size
  have np : 0<n := by have := size.1; dsimp only [n]; omega
  have bp : 0<b := Nat.size_pos.mpr np
  let w (j : Fin 5) := (k N j)^(k N j)*(16384*b^2)^(k N j)
  have field (j : Fin 5) : MainPrivateScreenPrice.window N j≤(3*n^2)*w j := by
    have bounds:=size.2 j
    have m:=Nat.mul_le_mul bounds.2.1 bounds.2.2
    have wr : 2*k N j*radius N j+1≤3*n^2 := by dsimp only [n] at *; nlinarith only [m,np]
    exact Nat.mul_le_mul wr (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
  have tar : normTargetBits N+6≤2*n := by unfold normTargetBits; dsimp only [n]; have := size.1; omega
  have co := Nat.mul_le_mul (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left tar 2))
    (prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun j _ => field j))
  have plain : MainPrivateScreenPrice.cost N≤1024*3^5*n^12*(∏ j : Fin 5,w j) := by
    refine co.trans_eq ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  have fpos (j : Fin 5) : 0<MainPrivateScreenPrice.window N j := Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos bp))))
  have cp : 0<MainPrivateScreenPrice.cost N := Nat.mul_pos (by positivity) (prod_pos (fun j _ => fpos j))
  have wpos (j : Fin 5) : 0<w j := Nat.mul_pos (Nat.pow_pos (size.2 j).1)
    (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos bp)))
  have label (j : Fin 5) : log ((w j:ℕ):ℝ) = (k N j:ℝ)*log (k N j:ℝ)+(k N j:ℝ)*rankCost N := by
    have kr : (0:ℝ)<k N j := Nat.cast_pos.mpr (size.2 j).1
    change log (((k N j)^(k N j)*(16384*b^2)^(k N j):ℕ):ℝ)=_
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by norm_num) (by positivity),log_pow]
    rfl
  have big := log_le_log (Nat.cast_pos.mpr cp) (Nat.cast_le.mpr plain : (MainPrivateScreenPrice.cost N:ℝ)≤_)
  push_cast at big
  rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun j _ => (Nat.cast_pos.mpr (wpos j) : (0:ℝ)<w j).ne')),
    log_mul (by norm_num) (by positivity),log_pow,Real.log_prod (fun j _ => (Nat.cast_pos.mpr (wpos j) : (0:ℝ)<w j).ne')] at big
  simp only [label,sum_add_distrib] at big
  dsimp only [entropy]
  push_cast at big
  rw [show (1024*3^5:ℝ)=248832 by norm_num]
  simpa only [n,add_assoc] using big

end MainPrivateCumulativeCharge
#print axioms MainPrivateCumulativeCharge.logBound
