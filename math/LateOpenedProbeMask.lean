module

public import LateOpenedProbeInputs
public import PhysicalProbePayoff

@[expose] public section

/-! Astra 6.2. Average the certified proper-factor payoff on the actual
limiting probe book. The zero on an unsafe book is a lower payoff; the
sampler need not decide the separating predicate. -/
noncomputable section
namespace LateOpenedProbeMask
open Finset NativeProbeRejectionTable
open MainPrivateGenusLimit (squareMapCard squareMapCard_positive)
open PhysicalProbePayoff (average onReturns)
open PrivateVirtualUniform (prob)
open scoped Classical BigOperators

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 200000

def rateFloor (N : ℕ) : ℝ := (1/(squareMapCard N:ℝ))*(1/4:ℝ)

def netFloor (N : ℕ) : ℝ := (1-1/64:ℝ)/(4*(squareMapCard N:ℝ))

private theorem floor_eq (N : ℕ) : rateFloor N*(1-1/64:ℝ)=netFloor N := by
  unfold rateFloor netFloor
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem floor_nonneg (N : ℕ) : 0≤rateFloor N := by unfold rateFloor; positivity

private theorem net_le_one {N : ℕ} (np : 0<N) : netFloor N≤1 := by
  have h : (1:ℝ)≤squareMapCard N := by exact_mod_cast (squareMapCard_positive np : 1≤squareMapCard N)
  unfold netFloor
  apply (div_le_iff₀ (by linarith only [h] : (0:ℝ)<4*squareMapCard N)).mpr
  linarith only [h]

section Local
open LateOpenedProbePayoff (Data)
variable {k N n m : ℕ} [NeZero N] (D : Data k N n m)

abbrev RowMass := ∀forms : List (FieldIncidences.Form (m+2)),D.auxResult=.row forms →
  ∀out : D.Probes,LateUniformProbeFamily.Good D.P out→ℝ

abbrev Covers := ∀ p∈LateAuxiliaryPoolSupply.targets k N,∃i : Fin N.size,
  LateAuxiliaryPoolSupply.succeeds (j:=k) D.auxSeed.base.form D.positiveBits p
    (LateUniformOpenedProbes.trip (D.aux i).val)

variable (V : RowMass D)

def Positive : Prop := ∀form ret out good,0≤V form ret out good

def rowValue {forms : List (FieldIncidences.Form (m+2))} (ret : D.auxResult=.row forms)
    (o : Option D.Probes) : ℝ :=
  match o with
  | none => 0
  | some out =>
    if h : LateUniformProbeFamily.Good D.P out then V forms ret out h else 0

def payoff (t : D.Coins) : ℝ :=
  match eq : D.auxResult with
  | .failed => 0
  | .factor _ _ => 1
  | .row _ => rowValue D V eq (LateUniformProbeFamily.run D.P t)

def mean : ℝ := average (payoff D V)

def TupleRate : Prop :=
  ∀forms (ret : D.auxResult=.row forms) (out : D.Probes) (good : LateUniformProbeFamily.Good D.P out),
    Covers D →
    rateFloor (N)≤V forms ret out good

def ProbePrice : Prop :=
  prob (fun t : D.Coins=>Bad (LateUniformProbeFamily.Good D.P) (LateUniformProbeFamily.run D.P t))≤1/64

theorem rowPayoff {forms : List (FieldIncidences.Form (m+2))} (ret : D.auxResult=.row forms) (t : D.Coins) :
    payoff D V t=rowValue D V ret (LateUniformProbeFamily.run D.P t) := by
  unfold payoff
  split
  · simp_all
  · simp_all
  · rename_i fs h
    have same : fs=forms := MainInternalChildLoop.Outcome.row.inj (h.symm.trans ret)
    subst fs
    rfl

theorem rowGood {forms : List (FieldIncidences.Form (m+2))} (ret : D.auxResult=.row forms)
    (t : D.Coins) (out : D.Probes) (good : LateUniformProbeFamily.Good D.P out)
    (born : LateUniformProbeFamily.run D.P t=some out) :
    payoff D V t=V forms ret out good := by
  simp only [rowPayoff D V ret t,rowValue,born,dif_pos good]

theorem factorPayoff (d : ℕ) (proper : 1<d ∧ d<N ∧ d∣N)
    (ret : D.auxResult=.factor d proper) (t : D.Coins) : payoff D V t=1 := by
  unfold payoff
  split <;> simp_all

theorem failedPayoff (ret : D.auxResult=.failed) (t : D.Coins) : payoff D V t=0 := by
  unfold payoff
  split <;> simp_all

theorem rowBad {forms : List (FieldIncidences.Form (m+2))} (ret : D.auxResult=.row forms)
    (t : D.Coins) (bad : Bad (LateUniformProbeFamily.Good D.P) (LateUniformProbeFamily.run D.P t)) :
    payoff D V t=0 := by
  cases e : LateUniformProbeFamily.run D.P t with
  | none => simp only [rowPayoff D V ret t,rowValue,e]
  | some out =>
    have no := (bad_some (LateUniformProbeFamily.Good D.P) out).mp (by simpa only [e] using bad)
    simp only [rowPayoff D V ret t,rowValue,e,dif_neg no]

/-- The full success probability can assign any nonnegative value to an
unsafe branch. On the certified branches the lower payoff uses exactly
the proper setup factor or the opened-epoch success mass. -/
theorem lowerCertificate (t : D.Coins) (actual : ℝ) (nonneg : 0≤actual)
    (early : ∀(d : ℕ) (proper : 1<d ∧ d<N ∧ d∣N),D.auxResult=.factor d proper → 1≤actual)
    (later : ∀forms (ret : D.auxResult=.row forms) (out : D.Probes)
      (good : LateUniformProbeFamily.Good D.P out),LateUniformProbeFamily.run D.P t=some out →
      V forms ret out good≤actual) : payoff D V t≤actual := by
  cases eq : D.auxResult with
  | failed => rw [failedPayoff D V eq t];exact nonneg
  | factor d proper => rw [factorPayoff D V d proper eq t];exact early d proper eq
  | row forms =>
    by_cases bad : Bad (LateUniformProbeFamily.Good D.P) (LateUniformProbeFamily.run D.P t)
    · rw [rowBad D V eq t bad];exact nonneg
    · obtain ⟨out,ret,good⟩:=Classical.not_not.mp bad
      rw [rowGood D V eq t out good ret]
      exact later forms eq out good ret

private theorem row_nonneg (hn : Positive D V) {forms : List (FieldIncidences.Form (m+2))} (ret : D.auxResult=.row forms)
    (o : Option D.Probes) : 0≤rowValue D V ret o := by
  cases o with
  | none => exact le_refl _
  | some out =>
    simp only [rowValue]
    split
    · exact hn forms ret out _
    · exact le_refl _

theorem nonnegative (hn : Positive D V) (t : D.Coins) : 0≤payoff D V t := by
  cases e : D.auxResult with
  | failed => simp only [failedPayoff D V e t,le_refl]
  | factor d proper => rw [factorPayoff D V d proper e t]; norm_num
  | row forms =>
    rw [rowPayoff D V e t]
    exact row_nonneg D V hn e (LateUniformProbeFamily.run D.P t)

theorem mean_nonnegative (hn : Positive D V) : 0≤mean D V := by
  unfold mean average
  exact div_nonneg (sum_nonneg (fun t _=>nonnegative D V hn t)) (Nat.cast_nonneg _)

theorem factorMean (d : ℕ) (proper : 1<d ∧ d<N ∧ d∣N)
    (ret : D.auxResult=.factor d proper) : mean D V=1 := by
  letI : Nonempty D.Coins := D.live
  have count : (Fintype.card D.Coins:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold mean average
  simp only [factorPayoff D V d proper ret,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self count]

theorem failedMean (ret : D.auxResult=.failed) : mean D V=0 := by
  unfold mean average
  simp only [failedPayoff D V ret,sum_const_zero,zero_div]

theorem usableFloor (hn : Positive D V) (use : D.usable) (price : ProbePrice D) (rate : TupleRate D V) :
    netFloor (N)≤mean D V := by
  letI : Nonempty D.Coins := D.live
  cases e : D.auxResult with
  | failed =>
    have failed : OriginalPhysicalSetupPool.auxRun
        (OriginalPhysicalSetupPool.physical (N:=N) D.auxSeed.base.form)
        (LateUniformOpenedProbes.auxiliaryDraws D.aux)=.failed := e
    simp only [Data.usable,LateAuxiliaryCoveringSetup.usable,failed] at use
  | factor d proper =>
    rw [factorMean D V d proper e]
    exact net_le_one (Nat.pos_of_ne_zero (NeZero.ne (N)))
  | row forms =>
    have cover : Covers D :=
      LateAuxiliaryCoveringSetup.fixed D.auxSeed D.positiveBits D.auxEnv D.aux forms e use
    have each (t : D.Coins) (out : D.Probes) (_ret : LateUniformProbeFamily.run D.P t=some out)
        (good : LateUniformProbeFamily.Good D.P out) : rateFloor (N)≤rowValue D V e (some out) := by
      simp only [rowValue,dif_pos good]
      exact rate forms e out good cover
    have h := onReturns (LateUniformProbeFamily.run D.P) (LateUniformProbeFamily.Good D.P) (rowValue D V e)
      (rateFloor (N)) (1/64) (floor_nonneg _) (fun t=>row_nonneg D V hn e _) each price
    rw [←floor_eq]
    have eq : payoff D V=fun t=>rowValue D V e (LateUniformProbeFamily.run D.P t) := funext (rowPayoff D V e)
    unfold mean
    rw [eq]
    exact h

end Local
end LateOpenedProbeMask
set_option linter.hashCommand false in
#print axioms LateOpenedProbeMask.usableFloor



set_option linter.hashCommand false in
#print axioms LateOpenedProbeMask.lowerCertificate
