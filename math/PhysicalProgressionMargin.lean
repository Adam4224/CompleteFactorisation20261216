module

public import PhysicalSignedPhase
public import Charges

@[expose] public section

/-! Astra 6.2. One- and two-point progression errors on an actual cell.
The one-point version uses its original coefficient period. -/
noncomputable section
namespace PhysicalProgressionMargin
open Finset Real PhysicalSignedPhase PhasePooling
open scoped Classical BigOperators

def parent {y : ℕ} (o : Test y) : ℕ :=
  match o with
  | .ordinary => 1
  | .band P _ _ _ _ _ _ => P

theorem parentPos {y : ℕ} (o : Test y) : 0<parent o := by
  cases o with
  | ordinary => exact Nat.zero_lt_one
  | band _ _ _ pp _ _ _ => exact pp

theorem surcharge {y : ℕ} (o : Test y) : o.surcharge=((parent o:ℕ):ℝ)^(15/32:ℝ) := by
  cases o with
  | ordinary => simp [Test.surcharge,parent]
  | band P J w pp sub pr wt =>
    simp only [Test.surcharge,parent,SmoothPrefixTransfer.loss]
    norm_num
    exact Real.one_le_rpow (Nat.one_le_cast.mpr pp) (by norm_num : (0:ℝ)≤15/32)

theorem normalized (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀(y x len m a : ℕ) (o : Test y) (X θ trim debt : ℝ),
    0<m → 0<len → ((x+len:ℕ):ℝ)≤X → 1≤θ →
    log X-trim-log θ≤log (len:ℝ) →
    33*log ((m:ℝ)*θ)-15*log X+15*log (parent o:ℝ)+32*trim≤ -32*debt →
    let P := ProgressionSieve.progression (x+1) len m a
    let S := pool (x+1) len m (a.gcd m)
    let φ : ℝ := (m/(a.gcd m)).totient
    |(∑n∈P,o.read n)-(∑n∈S,o.read n)/φ| *((m:ℝ)/len)≤2*C*exp (-debt) := by
  obtain ⟨C,cz,all⟩ := rawPhase grh
  refine ⟨C,cz,?_⟩
  intro y x len m a o X θ trim debt mp lp endCap θ1 lenCap margin P S φ
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have xr : 0<((x+len:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have θr := zero_lt_one.trans_le θ1
  have pr : 0<(parent o:ℝ) := Nat.cast_pos.mpr (parentPos o)
  have h := mul_le_mul_of_nonneg_right (all y x len m a o mp) (div_nonneg mr.le lr.le)
  dsimp only [discrepancy,SmoothPrefixTransfer.loss] at h
  rw [surcharge] at h
  have epo : (1/2+1/32:ℝ)=17/32 := by norm_num
  rw [epo] at h
  have δ := log_le_log xr endCap
  have θz := log_nonneg θ1
  rw [log_mul mr.ne' θr.ne'] at margin
  have exponent : log (m:ℝ)/32+17*log ((x+len:ℕ):ℝ)/32+15*log (parent o:ℝ)/32+
       log (m:ℝ)-log (len:ℝ) ≤ -debt := by
    linarith only [δ,θz,lenCap,margin]
  have e := mul_le_mul_of_nonneg_left (exp_le_exp.mpr exponent) (show 0≤2*C by positivity)
  apply h.trans
  apply le_trans _ e
  apply le_of_eq
  rw [Real.rpow_def_of_pos mr,Real.rpow_def_of_pos xr,Real.rpow_def_of_pos pr,
    exp_sub,exp_add,exp_add,exp_add,exp_log mr,exp_log lr]
  ring_nf

def mainBase : ℝ := (1/(83/100:ℝ)^3)
def mainLeading : ℝ := (1+(5001/10000:ℝ)/((718/1000)/(83/100)))*mainBase
def mainMargin (A r : ℝ) := (15*(mainLeading-r+(101/100:ℝ)*A/(83/100))-33*(mainBase+r))/32

theorem strictMain {A r : ℝ} (a : (96149970/100000000:ℝ)≤A) (rr : r≤1/(10^9:ℝ)) :
    (3862/100000:ℝ)<mainMargin A r := by
  have base : (3862/100000:ℝ)<mainMargin (96149970/100000000) (1/(10^9)) := by
    norm_num [mainMargin,mainLeading,mainBase]
  apply base.trans_le
  dsimp only [mainMargin]
  linarith only [a,rr]

theorem strictAux {d e : ℝ} (dd : (144224/100000:ℝ)≤d) (ee : (96149/100000:ℝ)≤e) :
    (259/1000:ℝ)<(15*d*e-18/d)/32 := by
  have dp : 0<d := lt_of_lt_of_le (by norm_num) dd
  have num := mul_le_mul dd ee (by norm_num) dp.le
  have inv := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤18) (by norm_num) dd)
  linarith only [num,inv]

/-- This directly yields the preceding arithmetic margin after a logarithm
base change. E1 and E2 include the measured finite height and trim errors. -/
theorem mainDebt (A r d t i j M X P E₁ E₂ trim debt : ℝ)
    (dt : 0≤d*t)
    (period : M≤(mainBase+r)*d*t+E₁)
    (size : (mainLeading-r+(101/100:ℝ)*A/(83/100))*d*t+(5001/10000:ℝ)*d*(i-j)-E₂≤X)
    (overhead : 33*E₁+15*E₂+15*P+32*trim+32*debt≤
      (3862/100000:ℝ)*32*d*t+15*(5001/10000:ℝ)*d*(i-j))
    (a : (96149970/100000000:ℝ)≤A) (rr : r≤1/(10^9:ℝ)) :
    33*M-15*X+15*P+32*trim≤ -32*debt := by
  have mu := mul_le_mul_of_nonneg_right (strictMain a rr).le dt
  dsimp only [mainMargin] at mu
  linarith only [mul_le_mul_of_nonneg_left period (by norm_num : 0≤(33:ℝ)),
    mul_le_mul_of_nonneg_left size (by norm_num : 0≤(15:ℝ)),overhead,mu]

end PhysicalProgressionMargin
#print axioms PhysicalProgressionMargin.normalized
#print axioms PhysicalProgressionMargin.mainDebt
#print axioms PhysicalProgressionMargin.strictAux
