module

public import LateAuxiliaryRawQuota

@[expose] public section

/-! Astra 6.2. A single strict reserve pays both measured density losses
at the exact late auxiliary quotas. -/
noncomputable section
namespace LateAuxiliaryQuotaDensity
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryRawQuota
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 16700

def slack (j : ℕ) := reserve j/16

def floor (j : ℕ) (r : Row) (N : ℕ) := exp (-((ratio j r/3+slack j)*H N))

theorem slackPos (j : ℕ) : 0<slack j := div_pos (LateAuxiliaryRows.reservePos j) (by norm_num)

theorem relativeRoom {j : ℕ} (late : 12≤j) : rationalLoss j+slack j/2<base j := by
  have E := LateAuxiliaryMargins.epsilonSmall late
  have ep := (LateAuxiliaryMargins.epsilonPos j).le
  have a := baseRange late
  have defect := (LateAuxiliaryMargins.lossDefect late).2
  have small : epsilon j≤1/4 := E.trans (by norm_num)
  have power : epsilon j^3≤(1/4:ℝ)^3 := pow_le_pow_left₀ ep small _
  have two : epsilon j^2≤(1/4:ℝ)^2 := pow_le_pow_left₀ ep small _
  change rationalLoss j-base j/4≤epsilon j^3 at defect
  unfold slack reserve
  linarith only [a.1,defect,power,two]

theorem covered (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j)
    (K : ℝ) (Kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
    let m:=LateAuxiliaryDensity.reference j r N q p
    let V:=widthAt j r N
    K*((V:ℝ)^2/((p:ℝ)*q))≤(inverse j N:ℝ)*(m*floor j r N) ∧
      K≤(inverse j N:ℝ)*floor j r N := by
  let η:=slack j
  let σ:=rationalLoss j+ratio j r/3
  have ηp : 0<η := slackPos j
  have rat0 : 0≤rationalLoss j := by
    have h := scalePos late r
    unfold rationalLoss
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) h.2.1.le) h.1.le)
  have g:= (LateAuxiliaryRows.all late r row).loss
  have sEq : σ=LateAuxiliaryMargins.totalLoss j r := by
    dsimp only [σ,LateAuxiliaryMargins.totalLoss,ratio]
    rw [div_div,mul_comm r.child]
  have gap : σ+3*η<charge j := by
    rw [sEq]
    dsimp only [η,slack]
    linarith only [g,LateAuxiliaryRows.reservePos j]
  filter_upwards [rationalRelative rh late row η ηp (relativeRoom late), inverseLower late gap,
    timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log K/η)] with N rat inv Hp big
  intro q p qp pp kind req m V
  let u := (V:ℝ)^2/((p:ℝ)*q)
  have u0 : 0≤u := by dsimp only [u]; positivity
  have Kexp : K≤exp (η*H N) := by
    rw [←exp_log Kp,exp_le_exp,mul_comm]
    exact (div_le_iff₀ ηp).mp big
  have m' : u*exp (-((rationalLoss j+η)*H N))≤m := rat q p qp pp kind req
  have expEq : exp (η*H N)=exp ((σ+3*η)*H N)*exp (-((rationalLoss j+η)*H N))*floor j r N := by
    unfold floor
    rw [←exp_add,←exp_add]
    congr 1
    dsimp only [σ,η]
    ring
  refine ⟨?_,?_⟩
  · calc
      _ ≤ exp (η*H N)*u := mul_le_mul_of_nonneg_right Kexp u0
      _ = exp ((σ+3*η)*H N)*((u*exp (-((rationalLoss j+η)*H N)))*floor j r N) := by rw [expEq]; ring
      _ ≤ _ := mul_le_mul inv (mul_le_mul_of_nonneg_right m' (exp_pos _).le)
        (mul_nonneg (mul_nonneg u0 (exp_pos _).le) (exp_pos _).le) (Nat.cast_nonneg _)
  · have x : exp ((σ+3*η)*H N)*floor j r N≤(inverse j N:ℝ)*floor j r N :=
      mul_le_mul_of_nonneg_right inv (exp_pos (-((ratio j r/3+η)*H N))).le
    apply Kexp.trans (le_trans _ x)
    change exp (η*H N)≤exp ((σ+3*η)*H N)*exp (-((ratio j r/3+η)*H N))
    rw [←exp_add]
    apply exp_le_exp.mpr
    dsimp only [σ]
    nlinarith only [mul_nonneg rat0 Hp.le,mul_nonneg ηp.le Hp.le]

end LateAuxiliaryQuotaDensity
set_option linter.hashCommand false in
#print axioms LateAuxiliaryQuotaDensity.covered
