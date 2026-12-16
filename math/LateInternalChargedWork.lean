module

public import LateInternalRecursiveWork
public import LateInternalGatePrices
public import LateInternalQuotaCost
public import LateInternalOverhead

@[expose] public section

/-! Astra 6.2. Aggregates the actual staged numerical scanner lengths,
raw counts, and reached-child work at the printed depths. The input
polynomial accounts for the arithmetic and tape bookkeeping performed
per scanner step. -/
noncomputable section
namespace LateInternalChargedWork

open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open FifthIncomingNormalization (y)
open NativeLateMainSchedule LateInternalGeometry
open MainInternalRationalOddsScale (high)
open LateInternalGatePrices (genus elliptic)
open LateInternalStopped (rawCount algCount candCount)
open LateInternalCounterQuotas (raw alg)
open AuxiliaryExecutedCounters (Calls)
open LateInternalRecursiveWork (LocalBudget work)
open LateInternalRecursiveMachine (Key FamilyTape)
open MainInternalRecursiveExecution (Recognizers)
open scoped Classical Topology
set_option maxRecDepth 23500
set_option maxHeartbeats 12000000
universe u

def poly (N C d : ℕ) : ℕ := C*(N.size+1)^d

def localWork (k N C d e : ℕ) (u : Calls) : ℕ :=
  poly N C d*(u.raw*genus (y N)+u.algebraic*(if high N e then
    genus (2^lower k N)+elliptic (2^cut k N e) else genus (2^cut k N e))+u.candidates)

def mainLimit (N : ℕ) : ℕ := ⌊exp ((957/1000:ℝ)*H N)⌋₊

private theorem caps (k N e : ℕ) :
    rawCount k N e≤(4194304*(N.size+1))*raw k N e ∧
    algCount k N e≤(4194304*(N.size+1))*alg k N e ∧
    candCount N≤4194304*(N.size+1) := by
  have rep : FifthPrintedRawQuota.repeats N≤7*(N.size+1) :=
    (AuxiliaryPrintedWork.repeatsUpper N).trans (by omega)
  constructor
  · unfold rawCount FifthPrintedStoppedSource.rawFromInverse
    apply Nat.mul_le_mul_right
    omega
  · constructor
    · unfold algCount
      rw [Nat.mul_right_comm]
      apply Nat.mul_le_mul_right
      omega
    · unfold candCount
      omega

private theorem scaled (P H : ℝ) (P0 : 0≤P) (Hp : 0≤H) {u v a b : ℝ}
    (U : u≤P*exp (a*H)) (V : v≤exp (b*H)) (v0 : 0≤v) (cut : a+b≤9561/10000) :
    u*v≤P*exp ((9561/10000:ℝ)*H) := calc
  _ ≤ (P*exp (a*H))*exp (b*H) := mul_le_mul U V v0 (mul_nonneg P0 (exp_pos _).le)
  _ = P*exp ((a+b)*H) := by rw [mul_assoc,←exp_add,add_mul]
  _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right cut Hp)) P0

theorem localBudget {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,LocalBudget k N (mainLimit N) (poly N C d) (localWork k N C d) := by
  by_cases cz : C=0
  · subst C
    filter_upwards with N
    exact ⟨by simp [poly],by simp [localWork,poly]⟩
  have Cp : 0<(C:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero cz)
  have polyBound := LateInternalOverhead.polynomial (9/10000) (5*4194304*(C:ℝ)) (by norm_num)
    (mul_pos (by norm_num) Cp) (d+1)
  filter_upwards [polyBound,LateInternalGatePrices.actual late,LateInternalQuotaCost.actual late,
    timeTop.eventually_gt_atTop 0] with N overhead gate quotas Hp
  let P : ℝ := 4194304*((N.size:ℝ)+1)
  have P0 : 0≤P := by dsimp only [P];positivity
  have P1 : 1≤P := by
    dsimp only [P]
    have h : (0:ℝ)≤N.size := Nat.cast_nonneg _
    linarith only [h]
  have exp1 : 1≤exp ((9561/10000:ℝ)*H N) :=
    one_le_exp (mul_nonneg (by norm_num) Hp.le)
  have plain : P≤P*exp ((9561/10000:ℝ)*H N) := le_mul_of_one_le_right P0 exp1
  have overhead' : (5:ℝ)*P*(poly N C d:ℝ)≤exp ((9/10000:ℝ)*H N) := by
    dsimp only [P,poly]
    push_cast
    rw [pow_succ] at overhead
    convert overhead using 1; ring
  have join (w : ℕ) (price : (w:ℝ)≤(5:ℝ)*P*(poly N C d:ℝ)*exp ((9561/10000:ℝ)*H N)) :
      w≤mainLimit N := by
    apply Nat.le_floor
    refine price.trans ?_
    calc
      _ ≤ exp ((9/10000:ℝ)*H N)*exp ((9561/10000:ℝ)*H N) :=
        mul_le_mul_of_nonneg_right overhead' (exp_pos _).le
      _ = exp ((957/1000:ℝ)*H N) := by rw [←exp_add];congr 1;ring
  refine ⟨join _ ?_,?_⟩
  · have pp : 0≤(poly N C d:ℝ) := Nat.cast_nonneg _
    have coef : (1:ℝ)≤5*P*exp ((9561/10000:ℝ)*H N) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [P1] : 1≤(5:ℝ)*P) exp1
    exact (le_mul_of_one_le_right pp coef).trans_eq (by ring)
  · intro j u e rawLimit algLimit candLimit
    obtain ⟨rr,aa,cc⟩ := caps k N e
    have rCast : (u.raw:ℝ)≤P*(raw k N e:ℝ) := by
      dsimp only [P]
      exact_mod_cast (rawLimit.trans rr)
    have aCast : (u.algebraic:ℝ)≤P*(alg k N e:ℝ) := by
      dsimp only [P]
      exact_mod_cast (algLimit.trans aa)
    have cCast : (u.candidates:ℝ)≤P := by
      dsimp only [P]
      exact_mod_cast (candLimit.trans cc)
    have rHigh := rCast.trans (mul_le_mul_of_nonneg_left (quotas e).1 P0)
    have hRaw := scaled P (H N) P0 Hp.le rHigh gate.1 (Nat.cast_nonneg _) (by norm_num)
    have side := join (poly N C d+localWork k N C d e u)
    apply side
    unfold localWork
    push_cast
    have total : 1+(u.raw:ℝ)*genus (y N)+(u.algebraic:ℝ)*(if high N e then
        (genus (2^lower k N):ℝ)+elliptic (2^cut k N e) else genus (2^cut k N e))+(u.candidates:ℝ)≤
        5*P*exp ((9561/10000:ℝ)*H N) := by
      by_cases hh : high N e
      · have ac := (quotas e).2
        rw [if_pos hh] at ac
        have aHigh := aCast.trans (mul_le_mul_of_nonneg_left ac P0)
        have one := scaled P (H N) P0 Hp.le aHigh gate.2.1 (Nat.cast_nonneg _) (by norm_num)
        have two := scaled P (H N) P0 Hp.le aHigh (gate.2.2 j).1 (Nat.cast_nonneg _) (by norm_num)
        rw [if_pos hh,mul_add]
        linarith only [cCast,P0,P1,plain,hRaw,one,two]
      · have ac := (quotas e).2
        rw [if_neg hh] at ac
        have aLow := aCast.trans (mul_le_mul_of_nonneg_left ac P0)
        have one := scaled P (H N) P0 Hp.le aLow ((gate.2.2 j).2 hh) (Nat.cast_nonneg _) (by norm_num)
        rw [if_neg hh]
        linarith only [cCast,P0,P1,plain,hRaw,one]
    have paid := mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (poly N C d))
    nlinarith only [paid]

theorem total {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀{n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {Hist GR GA : Type u}
    (R : Recognizers N n Q r F Hist GR GA) (fieldBad : ℤ) (j : ℕ) (key : Key k N)
    (bits : FamilyTape k N Q r GR GA N.size.size j) (h : Hist),
    (work (localWork k N C d) (poly N C d) R fieldBad N.size.size j key bits h:ℝ)≤
      exp ((958/1000:ℝ)*H N) := by
  filter_upwards [localBudget late C d,LateInternalOverhead.multiplierRate (1/1000) (by norm_num)]
    with N cap mulCap
  intro n Q r F Hist GR GA R fieldBad j key bits h
  have raw := LateInternalRecursiveWork.shaped (localWork k N C d) cap R fieldBad j key bits h
  have asReal : ((work (localWork k N C d) (poly N C d) R fieldBad N.size.size j key bits h:ℕ):ℝ)≤
      (mainLimit N:ℝ)*(LateInternalOverhead.multiplier N:ℝ) := by unfold LateInternalOverhead.multiplier;exact_mod_cast raw
  have one : (mainLimit N:ℝ)≤exp ((957/1000:ℝ)*H N) := Nat.floor_le (exp_pos _).le
  calc
    _ ≤ _ := asReal
    _ ≤ exp ((957/1000:ℝ)*H N)*exp ((1/1000:ℝ)*H N) :=
      mul_le_mul one mulCap (Nat.cast_nonneg _) (exp_pos _).le
    _ = _ := by rw [←exp_add];congr 1;ring

end LateInternalChargedWork
set_option linter.hashCommand false in
#print axioms LateInternalChargedWork.total
