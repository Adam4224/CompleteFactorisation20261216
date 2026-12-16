module

public import NativeLateMainSchedule
public import Batteries.Tactic.OpenPrivate
public import MainPrivatePrintedScarcity

@[expose] public section

/-! Astra 6.2. Executable integer schedule parameters for the late
private screens and the single cumulative raw cap. -/
noncomputable section
namespace LatePrivateCutoffs
open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open LateAuxiliarySchedule (denominator baseDigit integerBase)
open MainPrivateScreenReports (cutoff)
open scoped Topology Classical BigOperators
open MainPrivatePrintedScarcity (counterRate)
set_option maxHeartbeats 4550000
set_option maxRecDepth 13000

def digits (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let l := 2*digits k i
    let p := (l+1)*2^(3*k+1-(i+1))
    if 9*p^3≤8*(denominator k)^3 then l+1 else l

def digit (k : ℕ) := digits k (3*k+1)

private theorem fullBound (k : ℕ) : baseDigit k<denominator k := by
  apply lt_of_not_ge
  intro h
  have d := (integerBase k (denominator k)).mp h
  have nz : 0<(denominator k)^3 := Nat.pow_pos (Nat.pow_pos (by decide))
  omega

private theorem digitsBound (k : ℕ) :
    ∀ i≤3*k+1, digits k i*2^(3*k+1-i)≤baseDigit k ∧
      baseDigit k<(digits k i+1)*2^(3*k+1-i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa only [digits,Nat.sub_zero,zero_mul,zero_add,one_mul,zero_le,true_and,denominator] using fullBound k
  | succ i ih =>
    intro h
    have s : 3*k+1-i=(3*k+1-(i+1))+1 := by omega
    have split : (2:ℕ)^(3*k+1-i)=2*2^(3*k+1-(i+1)) := by rw [s,pow_succ']
    obtain ⟨lower,upper⟩:=ih (by omega)
    rw [split] at lower upper
    let a:=digits k i
    let unit:ℕ:=2^(3*k+1-(i+1))
    change a*(2*unit)≤_ at lower
    change _<(a+1)*(2*unit) at upper
    have lower' : (2*a)*unit≤baseDigit k := by simpa only [Nat.mul_assoc,Nat.mul_left_comm] using lower
    have upper' : baseDigit k<(2*a+1+1)*unit := by (convert upper using 1; ring)
    rw [digits]
    change _ * unit≤baseDigit k ∧ baseDigit k < (_+1)*unit
    by_cases test : 9*((2*a+1)*unit)^3≤8*(denominator k)^3
    · rw [if_pos test]
      exact ⟨(integerBase k _).mpr test,upper'⟩
    · rw [if_neg test]
      exact ⟨lower',lt_of_not_ge (fun h=>test ((integerBase k _).mp h))⟩

theorem digit_eq (k : ℕ) : digit k=baseDigit k := by
  obtain ⟨lo,hi⟩:=digitsBound k (3*k+1) le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at lo hi
  unfold digit
  omega

def baseQ (k : ℕ) : ℚ := (digit k:ℚ)/(denominator k:ℚ)
def zetaQ (k : ℕ) : ℚ := (1/(2^k:ℕ))^2
def rawQ (k : ℕ) : ℚ := baseQ k+zetaQ k/4+1077/1375
def counterQ (k : ℕ) (i : Fin 6) : ℚ :=
  baseQ k+zetaQ k/2+(5-(i.val:ℚ))*(1077/6875)

def units (c : ℚ) (N : ℕ) : ℕ := 2^⌈c*(timeBits N:ℚ)/(83/100)⌉₊
def raw (k N : ℕ) : ℕ := units (rawQ k) N
def counter (k N : ℕ) (i : Fin 6) : ℕ := units (counterQ k i) N
def base (k N : ℕ) : ℕ := units (baseQ k) N

def baseCutoff (k N : ℕ) (j : Fin 5) : ℕ := min (base k N) (cutoff N j)

def caps (k N columns : ℕ) : MainPrivateScreenScan.Caps :=
  ⟨fun j=>counter k N ⟨j.val,by omega⟩,counter k N 5,2^Nat.clog 2 (8*columns)⟩

theorem baseValue (k : ℕ) : ((baseQ k:ℚ):ℝ)=LateAuxiliarySchedule.base k := by
  rw [baseQ,digit_eq,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  rfl

theorem zetaValue (k : ℕ) : ((zetaQ k:ℚ):ℝ)=LateAuxiliarySchedule.reserve k := by
  unfold zetaQ LateAuxiliarySchedule.reserve LateAuxiliarySchedule.epsilon
  simp only [Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]

theorem zetaPos (k : ℕ) : 0<LateAuxiliarySchedule.reserve k := by
  unfold LateAuxiliarySchedule.reserve LateAuxiliarySchedule.epsilon
  positivity

private theorem ceilCast (x : ℚ) : ⌈(x:ℝ)⌉₊=⌈x⌉₊ := by
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil x))
  · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil (x:ℝ)))

theorem base_eq (k N : ℕ) : base k N=LateAuxiliarySchedule.baseCut k N := by
  unfold base units LateAuxiliarySchedule.baseCut AuxiliaryPrintedScales.alphabet
  congr 1
  rw [←ceilCast, Rat.cast_div, Rat.cast_mul,baseValue,Rat.cast_natCast]
  norm_num [LateAuxiliarySchedule.mainD,FifthWindowCase.timeBits,AuxiliaryPrintedScales.bits,
    AuxiliaryPrintedScales.time,FifthWindowCase.mainDegree]

theorem raw_pos (k N : ℕ) : 0<raw k N := Nat.pow_pos (by decide)
theorem counter_pos (k N : ℕ) (i : Fin 6) : 0<counter k N i := Nat.pow_pos (by decide)

theorem units_limit {c : ℚ} (pos : 0<(c:ℝ)) :
    Tendsto (fun N =>log (units c N:ℝ)/H N) atTop (𝓝 (c:ℝ)) := by
  have a := AuxiliaryPrintedScales.alphabetScale (83/100) (c:ℝ) (by norm_num) pos
  apply a.congr
  intro N
  congr 2
  unfold AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits units
  congr 1
  rw [←ceilCast,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
  norm_num [FifthWindowCase.timeBits,AuxiliaryPrintedScales.time,FifthWindowCase.mainDegree]

theorem rawValue (k : ℕ) :
    ((rawQ k:ℚ):ℝ)=LateAuxiliarySchedule.base k+LateAuxiliarySchedule.reserve k/4+1077/1375 := by
  unfold rawQ
  push_cast
  rw [baseValue,zetaValue]

theorem counterValue (k : ℕ) (i : Fin 6) :
    ((counterQ k i:ℚ):ℝ)=LateAuxiliarySchedule.base k+LateAuxiliarySchedule.reserve k/2+
      (5-(i.val:ℝ))*(1077/6875) := by
  unfold counterQ
  push_cast
  rw [baseValue,zetaValue]

theorem raw_limit {k : ℕ} (late : 15≤k) :
    Tendsto (fun N =>log (raw k N:ℝ)/H N) atTop
      (𝓝 (LateAuxiliarySchedule.base k+LateAuxiliarySchedule.reserve k/4+1077/1375)) := by
  unfold raw
  rw [←rawValue]
  apply units_limit
  rw [rawValue]
  have b := (NativeLateMainSchedule.tightBase late).1
  linarith only [b,zetaPos k]

theorem counter_limit {k : ℕ} (late : 15≤k) (i : Fin 6) :
    Tendsto (fun N =>log (counter k N i:ℝ)/H N) atTop
      (𝓝 (LateAuxiliarySchedule.base k+LateAuxiliarySchedule.reserve k/2+(5-(i.val:ℝ))*(1077/6875))) := by
  unfold counter
  rw [←counterValue]
  apply units_limit
  rw [counterValue]
  have b := (NativeLateMainSchedule.tightBase late).1
  have i5 : (i.val:ℝ)≤5 := by exact_mod_cast (show i.val≤5 by omega)
  linarith only [b,zetaPos k,mul_nonneg (sub_nonneg.mpr i5) (by norm_num : (0:ℝ)≤1077/6875)]

/-- A displayed launch buffer cannot satisfy the late quota even when
every reached search succeeds. Its normalized log rate is separated
from every late terminal coefficient by fixed rational bounds. -/
theorem displayed_launch_gap {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,MainPrivateStoppedDriver.printedCounter N 5<base k N := by
  have h := MainPrivatePrintedScarcity.counter_limit (5:Fin 6)
  have l := (AuxiliaryPrintedScales.alphabetScale (83/100) (LateAuxiliarySchedule.base k) (by norm_num)
    ((by norm_num : (0:ℝ)<96149971/100000000).trans_le (NativeLateMainSchedule.tightBase late).1))
  have r : counterRate (5:Fin 6).val < (961499703/1000000000:ℝ) := by
    change 38384993411/22000000000-(5:ℝ)*(1077/6875)<_
    norm_num
  have low := h.eventually (gt_mem_nhds r)
  have high := l.eventually (lt_mem_nhds ((by norm_num : (961499708/1000000000:ℝ)<96149971/100000000).trans_le
    (NativeLateMainSchedule.tightBase late).1))
  filter_upwards [low,high,timeTop.eventually_gt_atTop 0] with N low high Hp
  change log (MainPrivateStoppedDriver.printedCounter N 5:ℝ)/H N<961499703/1000000000 at low
  change (961499708/1000000000:ℝ)<log (LateAuxiliarySchedule.baseCut k N:ℝ)/H N at high
  have p : 0<(MainPrivateStoppedDriver.printedCounter N 5:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q : 0<(base k N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have t : log (MainPrivateStoppedDriver.printedCounter N 5:ℝ)/H N<log (base k N:ℝ)/H N := by
    rw [base_eq]
    linarith only [low,high]
  have z := mul_lt_mul_of_pos_right t Hp
  rw [div_mul_cancel₀ _ Hp.ne',div_mul_cancel₀ _ Hp.ne'] at z
  exact_mod_cast (log_lt_log_iff p q).mp z

end LatePrivateCutoffs
set_option linter.hashCommand false in
#print axioms LatePrivateCutoffs.digit_eq
set_option linter.hashCommand false in
#print axioms LatePrivateCutoffs.raw_limit
set_option linter.hashCommand false in
#print axioms LatePrivateCutoffs.displayed_launch_gap
