module

public import LateAuxiliaryWeightedProjectionGuarded
public import LateAuxiliaryRates

@[expose] public section

/-! Astra 6.2. The sum of the true per-site auxiliary references has
the required fixed-threshold tail in the original marked experiment. -/
noncomputable section
namespace LateAuxiliaryPhysicalCentre
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryOuterComparison LateAuxiliaryProjectionReference
open LateAuxiliaryWeightedProjection LateAuxiliaryWeightedProjectionGuarded
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (scaleTop timeTop workScale)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 7600000
set_option maxRecDepth 17000

def points {j : ℕ} {r : Row} {N : ℕ} (q p Q a : ℕ) (s : ZMod q) :=
  AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q a s

def siteSum {j : ℕ} {r : Row} {N : ℕ} (q p Q a : ℕ) (s : ZMod q) (o : Request (exponent j r N)) :=
  if Q∣N then 0 else
    ∑v∈points (j:=j) (r:=r) (N:=N) q p Q a s,actualDensity q Q a o v

def weightedSum {j : ℕ} {r : Row} {N : ℕ} (q p Q a : ℕ) (s : ZMod q) (o : Request (exponent j r N)) :=
  if Q∣N then 0 else
    ∑v∈points (j:=j) (r:=r) (N:=N) q p Q a s,denominator j r N q v.2 o

def test {j : ℕ} {r : Row} {N : ℕ} (q p Q a : ℕ) (s : ZMod q) (o : Request (exponent j r N)) : ℝ :=
  if (1/100:ℝ)<abs (siteSum q p Q a s o/weightedReference q p o-bias (fieldHeight j N) Q) then 1 else 0

theorem siteCompare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω η : ℝ) (ω0 : 0<ω) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests j r N q p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),∀s : ZMod q,
      |siteSum q p Q a s o.ask-weightedSum q p Q a s o.ask|≤
        η*weightedSum q p Q a s o.ask := by
  filter_upwards [LateAuxiliaryDenominator.actual rh grh late row ω η ω0 ep] with N sharp
  intro q p qp pp req o Q hQ a ha s
  unfold siteSum weightedSum
  by_cases h : Q∣N
  · simp [h]
  · simp only [if_neg h,←sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun v vm=>sharp q p qp pp req o Q hQ a ha s v vm)

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      avg q (fieldHeight j N) (fun Q t=>test q p Q t.1 t.2 o.ask) ≤
        40000*(2*exp (-(reserve j/2)*H N)+8*exp (-workScale N/16)+4*exp (-workScale N/4)) := by
  have d0 := (scalePos late r).2.1
  filter_upwards [LateAuxiliaryWeightedProjectionGuarded.prospective rh grh late row ω ω0,
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0,
    siteCompare rh grh late row ω (1/1000) ω0 (by norm_num),
    (AuxiliaryFieldGeometry.heightTop (du j) d0).eventually_ge_atTop 32] with N raw component sites M32
  intro q p inst pp pc cond req o
  let M := fieldHeight j N
  let m := weightedReference q p o.ask
  have m0 : 0<m := (exp_pos _).trans_le (component q p pp cond req o)
  have hx (Q : ℕ) (a : ℕ) (s : ZMod q) :
      guardedError q p Q o.ask (a,s)=(weightedSum q p Q a s o.ask/m-bias M Q)^2 := by
    unfold guardedError weightedSum
    by_cases h : Q∣N
    · simp [h,M]
    · rw [if_neg h,if_neg h]
      rfl
  have compare (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      test q p Q t.1 t.2 o.ask≤40000*guardedError q p Q o.ask t := by
    obtain ⟨a,s⟩ := t
    have ha := (mem_product.mp (mem_filter.mp ht).1).1
    let X := siteSum q p Q a s o.ask/m
    let Y := weightedSum q p Q a s o.ask/m
    let B := bias M Q
    have wb : |X-Y|≤(1/1000:ℝ)*Y := by
      dsimp only [X,Y]
      rw [←sub_div,abs_div,abs_of_pos m0,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (sites q p (NeZero.pos q) pp req o Q hQ a ha s) m0.le
    have bias2 : B≤2 := (biasCap M32 hQ).2
    have H (h : |Y-B|≤1/200) : |X-B|≤1/100 := by
      have y : Y≤2+1/200 := by linarith only [le_abs_self (Y-B),h,bias2]
      have main := abs_sub_le X Y B
      linarith only [main,wb,h,y]
    change (if (1/100:ℝ)<abs (X-B) then 1 else 0)≤40000*guardedError q p Q o.ask (a,s)
    rw [hx]
    change (if (1/100:ℝ)<abs (X-B) then 1 else 0)≤40000*(Y-B)^2
    by_cases h : (1/100:ℝ)<abs (X-B)
    · have bad : (1/200:ℝ) < abs (Y-B) := lt_of_not_ge (fun e=>not_le_of_gt h (H e))
      have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/200) bad.le 2
      rw [sq_abs] at hs
      rw [if_pos h]
      linarith only [hs]
    · rw [if_neg h]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  have z := avgMono (q:=q) (M:=M) compare
  rw [avgScale] at z
  exact z.trans (mul_le_mul_of_nonneg_left (raw q p pp pc cond req o) (by norm_num))

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N →
      0<p → p.Coprime q → baseCut j N≤q → requests j r N q p →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
        (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      let M := fieldHeight j N
      let u := AuxiliaryActualRootLaw.sampler N large
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      1/8≤mass ∧ mass≤3 ∧
      markedMean u M f (fun Q a s _=>test q p Q a s o.ask)/mass≤(D N)^(-7*B N) := by
  let η := min (reserve j/2) (1/16:ℝ)
  have ep : 0<η := lt_min (half_pos (LateAuxiliaryRows.reservePos j)) (by norm_num)
  filter_upwards [prospective rh grh late row ω ω0,requestCaps late row,
    LateAuxiliaryMarkNormalization.original rh late,LateAuxiliaryRates.expPrice 13440000 0 η (by norm_num) (by norm_num) ep,
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_gt_atTop 0] with N raw caps mark eprice W1 H0
  intro n q p inst deg pp pc yq req large f o M u mass
  have qc := (caps q p inst.out.pos pp req).2.1
  have h := raw q p pp pc (Or.inr ⟨inst.out,yq⟩) req o
  obtain ⟨lo,up,g⟩ := mark n q deg yq qc large f
  have nn (Q : ℕ) (_hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (_ht : t∈labels q M Q) :
      0≤test q p Q t.1 t.2 o.ask := by unfold test;split <;> norm_num
  refine ⟨lo,up,(g (fun Q t=>test q p Q t.1 t.2 o.ask) nn).trans ?_⟩
  have wH : H N≤workScale N := by
    change H N≤(D N)^(1/3:ℝ)*H N
    exact le_mul_of_one_le_left H0.le W1
  have u1 : exp (-(reserve j/2)*H N)≤exp (-η*H N) :=
    exp_le_exp.mpr (by
      simpa only [neg_mul] using (neg_le_neg (mul_le_mul_of_nonneg_right
        (show η≤reserve j/2 from min_le_left _ _) H0.le)))
  have u2 : exp (-workScale N/16)≤exp (-η*H N) := by
    apply exp_le_exp.mpr
    have a := mul_le_mul_of_nonneg_right (min_le_right (reserve j/2) (1/16:ℝ)) H0.le
    linarith only [a,wH]
  have u3 : exp (-workScale N/4)≤exp (-η*H N) := by
    apply exp_le_exp.mpr
    have a := mul_le_mul_of_nonneg_right (min_le_right (reserve j/2) (1/16:ℝ)) H0.le
    linarith only [a,wH,H0]
  have cap := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤24)
  have k : 24*40000*(2*exp (-(reserve j/2)*H N)+8*exp (-workScale N/16)+4*exp (-workScale N/4))≤
      13440000*exp (-η*H N) := by linarith only [u1,u2,u3]
  have ee : 13440000*exp (-η*H N)≤(D N)^(-7*B N) := by simpa only [rpow_zero,mul_one] using eprice
  exact cap.trans (by rw [←mul_assoc];exact k.trans ee)

end LateAuxiliaryPhysicalCentre
#print axioms LateAuxiliaryPhysicalCentre.marked
