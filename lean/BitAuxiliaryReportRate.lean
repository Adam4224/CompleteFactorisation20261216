module

public import Batteries.Tactic.OpenPrivate
public import BitAuxiliaryPaidReport
public import LateInternalOverhead
public import LateAuxiliaryPrimePrices
public import LateAuxiliaryExecutedSchedule
import all LateInternalGatePrices

@[expose] public section

/-! Astra 6.2. Price the charged auxiliary genus report at cutoffs whose
binary logarithm is at most a fixed multiple of the epoch scale. -/
noncomputable section
namespace BitAuxiliaryReportRate

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (scaleTop timeTop)
open FifthHighBoxes (E)
open GuardedCantorRecognition (cutoff cutoffBits cutoffBitsExact)
open private genusLog from LateInternalGatePrices
open scoped Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

def primeCoefficient : ℕ :=
  let c := NativeLiteralPrimeTest.constant
  128*(c+1)*(8+c.size)^2

def factor : ℕ := 7*(2^50+primeCoefficient+1)+128

private theorem distribute (c w : ℕ) : 7*(c*w)+128*w=(7*c+128)*w := by
  rw [Nat.add_mul (7*c) 128 w,Nat.mul_assoc]

private theorem groupPowers (g c w : ℕ) : w*(g*w*(c*w^12))=g*(c*w^14) := by ring

private theorem size_self (a : ℕ) : a.size≤a := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a))

private theorem binaryWidth {N e : ℕ} (fit : e+1≤N.size) : cutoffBits (2^e)≤N.size := by
  rw [cutoffBitsExact]
  apply Nat.ceil_le.mpr
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [←Nat.cast_pow]
  apply Nat.cast_le.mpr
  rw [pow_two]
  exact Nat.mul_le_mul (Nat.size_pow.trans_le fit)
    ((size_self ((2^e:ℕ).size)).trans (Nat.size_pow.trans_le fit))

theorem finite {N e : ℕ} (pos : 0<N) (fit : e+1≤N.size) :
    BitAuxiliaryPaidReport.reportAllowance N (2^e)≤
      LateInternalGatePrices.genus (2^e)*(factor*(10*(N.size+1))^14) := by
  let a := N^3
  let y := 2^e
  let z := cutoff y
  let w := 10*(N.size+1)
  have zsize : z.size≤N.size+1 := by
    dsimp only [z,cutoff]
    rw [Nat.size_pow]
    exact Nat.add_le_add_right (binaryWidth fit) 1
  have ab : a<2^(3*N.size) := calc
    _ < (2^N.size)^3 := Nat.pow_lt_pow_left (Nat.lt_size_self N) (by decide : 3≠0)
    _ = _ := by rw [←pow_mul,Nat.mul_comm 3]
  have asize : a.size≤3*N.size := Nat.size_le.mpr ab
  have loga : Nat.log 2 a≤3*N.size :=
    (Nat.log_lt_of_lt_pow (Nat.pow_pos pos).ne' ab).le
  have nz : 0<N.size := Nat.size_pos.mpr pos
  have aw : a.size+z.size+4+1≤w := by dsimp only [w]; omega
  have wone : 1≤w := by dsimp only [w]; omega
  have pw : BitCantorBudgetedTrial.price a z≤(2^50+primeCoefficient+1)*w^12 := by
    unfold BitCantorBudgetedTrial.price BitCantorBudgetedTrial.extra
    dsimp only
    have main := Nat.pow_le_pow_left (show a.size+z.size+4≤w by omega) 12
    have test := (Nat.pow_le_pow_left aw 8).trans (Nat.pow_le_pow_right (by omega : 0<w) (by decide : 8≤12))
    have ahead : 1≤w^12 := Nat.one_le_pow 12 w wone
    calc
      _ ≤ 2^50*w^12+primeCoefficient*w^12+w^12 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ main) (Nat.mul_le_mul_left _ test)) ahead
      _ = _ := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have sw : BitCantorPaidNode.parsePrice a≤128*w^12 := by
    unfold BitCantorPaidNode.parsePrice
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show a.size+1≤w by omega) 4).trans
      (Nat.pow_le_pow_right (by omega : 0<w) (by decide : 4≤12)))
  have cof : BitCantorPaidTreeBound.potential a≤w := by
    unfold BitCantorPaidTreeBound.potential
    dsimp only [w]
    exact max_le (by omega) (by omega)
  have base : 7*BitCantorBudgetedTrial.price a z+BitCantorPaidNode.parsePrice a≤factor*w^12 := calc
    _ ≤ 7*((2^50+primeCoefficient+1)*w^12)+128*w^12 := Nat.add_le_add (Nat.mul_le_mul_left _ pw) sw
    _ = _ := distribute _ _
  change BitCantorPaidTreeBound.potential a*BitCantorPaidNode.allowance a y N.size≤_
  calc
    _ ≤ w*(LateInternalGatePrices.genus y*w*(factor*w^12)) :=
      Nat.mul_le_mul cof ((BitCantorPaidNode.allowance_scale a y N.size nz).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show N.size≤w by dsimp only [w]; omega)) base))
    _ = _ := groupPowers _ _ _

private theorem withFactor (c : ℕ) (cp : 0<c)
    (bound : ∀ {N e : ℕ},0<N→e+1≤N.size→BitAuxiliaryPaidReport.reportAllowance N (2^e)≤
      LateInternalGatePrices.genus (2^e)*(c*(10*(N.size+1))^14))
    (K η : ℝ) (hp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ e : ℕ,e+1≤N.size → E e≤K*H N →
      (BitAuxiliaryPaidReport.reportAllowance N (2^e):ℝ)≤exp (η*H N) := by
  obtain ⟨v,vp,price⟩ := LateInternalCutoffCost.negligible (show 0<η/12 by positivity)
  let C : ℝ := (c:ℝ)*10^14
  filter_upwards [price,scaleTop.eventually_ge_atTop (K/v),timeTop.eventually_ge_atTop (4*log 2/η),
    timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    LateInternalOverhead.polynomial (η/2) C (by positivity)
      (mul_pos (Nat.cast_pos.mpr cp) (by norm_num)) 14]
    with N pay scale time H0 pos poly
  intro e fit ePrice
  have space : K≤v*FifthOwnRationalPopulation.rootScale N :=
    ((div_le_iff₀ vp).mp scale).trans_eq (mul_comm _ _)
  have logBound : E e≤v*FifthOwnRationalPopulation.workScale N :=
    ePrice.trans ((mul_le_mul_of_nonneg_right space H0.le).trans_eq
      (by unfold FifthOwnRationalPopulation.workScale; ring))
  have g : (LateInternalGatePrices.genus (2^e):ℝ)≤exp (η/2*H N) := by
    apply (log_le_log_iff (by unfold LateInternalGatePrices.genus; positivity) (exp_pos _)).mp
    rw [log_exp]
    have used := mul_le_mul_of_nonneg_left (pay e fit logBound) (by norm_num : (0:ℝ)≤2001/1000)
    have rounded : 4*log 2≤H N*η := (div_le_iff₀ hp).mp time
    linarith only [genusLog (2^e),used,rounded,mul_nonneg hp.le H0.le]
  have p : ((c*(10*(N.size+1))^14:ℕ):ℝ)≤exp (η/2*H N) := by
    push_cast
    rw [mul_pow,←mul_assoc]
    exact poly
  calc
    _ ≤ (LateInternalGatePrices.genus (2^e):ℝ)*((c*(10*(N.size+1))^14:ℕ):ℝ) := by
      exact_mod_cast bound pos fit
    _ ≤ exp (η/2*H N)*exp (η/2*H N) := mul_le_mul g p (Nat.cast_nonneg _) (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

theorem actual (K η : ℝ) (hp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ e : ℕ,e+1≤N.size → E e≤K*H N →
      (BitAuxiliaryPaidReport.reportAllowance N (2^e):ℝ)≤exp (η*H N) :=
  withFactor factor (lt_of_lt_of_le (by decide : 0<128) (Nat.le_add_left _ _)) finite K η hp

open LateAuxiliarySchedule (mainD baseCut childAt table first firstInTable)
open AuxiliaryPrintedScales (alphabet alphabetScale)

theorem frames {k : ℕ} (late : 12≤k) (η : ℝ) (positive : 0<η) :
    ∀ᶠ N : ℕ in atTop,
      (BitAuxiliaryPaidReport.reportAllowance N (baseCut k N):ℝ)≤exp (η*H N) ∧
      ∀ R∈table k,(BitAuxiliaryPaidReport.reportAllowance N (childAt k R N):ℝ)≤exp (η*H N) := by
  have ratio := alphabetScale mainD 1024 (by norm_num [mainD]) (by norm_num)
  filter_upwards [actual 1025 η positive, LateAuxiliaryExecutedSchedule.widths late,
    LateAuxiliaryPrimePrices.actual late 1 (by norm_num),
    ratio.eventually (gt_mem_nhds (by norm_num : (1024:ℝ)<1025)),
    timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N pay width site logSize H0 pos
  let ceiling := alphabet mainD 1024 N
  have top : ceiling≤2^FifthWindowCase.topBits N :=
    (site ceiling (Nat.pow_pos (by decide)) (by
      dsimp only [ceiling,alphabet]
      apply Nat.pow_le_pow_right (by decide)
      unfold AuxiliaryPrintedScales.bits
      exact Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (by norm_num [mainD])))).2.2.2.1
  have logCap : E (AuxiliaryPrintedScales.bits mainD 1024 N)≤1025*H N := by
    change log (ceiling:ℝ) / H N<1025 at logSize
    have used := ((div_lt_iff₀ H0).mp logSize).le
    simpa only [ceiling,alphabet,Nat.cast_pow,Nat.cast_ofNat,log_pow,E] using used
  have sub (y : ℕ) (pow : ∃ e,y=2^e) (less : y≤ceiling) :
      (BitAuxiliaryPaidReport.reportAllowance N y:ℝ)≤exp (η*H N) := by
    obtain ⟨e,rfl⟩ := pow
    have expCap : e≤AuxiliaryPrintedScales.bits mainD 1024 N := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp less
    have expTop : e≤FifthWindowCase.topBits N :=
      (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp (less.trans top)
    exact pay e ((Nat.add_le_add_right expTop 1).trans (LateInternalCutoffCost.topPlus pos))
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr expCap) (log_nonneg (by norm_num))).trans logCap)
  have power (R : LateAuxiliarySchedule.Row) : ∃ e,childAt k R N=2^e := by
    unfold childAt
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  have firstWidth := width (first k) (firstInTable k)
  exact ⟨sub _ ⟨_,rfl⟩ (firstWidth.2.2.2.1.trans firstWidth.2.2.1),
    fun R h=>sub _ (power R) (width R h).2.2.1⟩

end BitAuxiliaryReportRate

set_option linter.hashCommand false in
#print axioms BitAuxiliaryReportRate.actual
set_option linter.hashCommand false in
#print axioms BitAuxiliaryReportRate.frames
