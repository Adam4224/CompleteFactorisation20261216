module

public import LateAuxiliaryRows
public import AuxiliaryTwentyReferences
public import AuxiliaryTaggedPoints

@[expose] public section

/-! Astra 6.2. A positive reserve on the actual tagged auxiliary reference
multiplied by the density at the physical divided and cropped endpoint. -/
noncomputable section
namespace LateAuxiliaryDensity
open Real Filter IntegerInputScales LateAuxiliarySchedule LateAuxiliaryMargins
open AuxiliaryPrintedScales FifthIncoming
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

set_option maxHeartbeats 5900000
set_option maxRecDepth 12000

def childD (j : ℕ) (r : Row) : ℝ := if r.child=base j then mainD else du j

theorem childEq (j : ℕ) (r : Row) (N : ℕ) :
    childAt j r N = alphabet (childD j r) r.child N := by
  by_cases h : r.child=base j <;> simp [childAt,childD,baseCut,h]

def requests (j : ℕ) (r : Row) (N q p : ℕ) : Prop :=
  if r.source then p≤parentAt j r N ∧ q≤childAt j r N
  else p=1 ∧ q≤parentAt j r N

def totalBudget (j : ℕ) (r : Row) (N : ℕ) : ℝ :=
  log (parentAt j r N:ℝ) + if r.source then log (childAt j r N:ℝ) else 0

def reference (j : ℕ) (r : Row) (N q p : ℕ) : ℝ :=
  AuxiliaryTaggedPopulation.reference q p (baseCut j N) (fieldHeight j N) (widthAt j r N)

theorem scalePos {j : ℕ} (late : 12≤j) (r : Row) :
    0<base j ∧ 0<du j ∧ 0<childD j r := by
  have bp : 0<base j := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
  have dp : 0<du j := by unfold du; positivity
  refine ⟨bp,dp,?_⟩
  unfold childD
  split
  · norm_num [mainD]
  · exact dp

theorem budgetScale {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    Tendsto (fun N => totalBudget j r N/H N) atTop (𝓝 (r.parent+sourceTag r)) := by
  have m := LateAuxiliaryRows.all late r mem
  have tp := (scalePos late r).1.trans_le m.childLower
  obtain ⟨p,_,t⟩ := rowScales late r (tp.trans m.drop) (tp.trans m.room) tp
  cases hs : r.source
  · simpa only [totalBudget,sourceTag,hs,Bool.false_eq_true,if_false,add_zero] using p
  · simpa only [totalBudget,sourceTag,hs,if_true,add_div] using p.add t

theorem requestCaps {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests j r N q p →
      log (p:ℝ)+log (q:ℝ)≤totalBudget j r N ∧
        q≤alphabet mainD 2048 N ∧ p≤alphabet mainD 2048 N := by
  obtain ⟨b0,d0,dc0⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r mem
  have tp := b0.trans_le m.childLower
  have pp := tp.trans m.drop
  have pHi : r.parent<2048 := m.parentUpper.trans_lt (by norm_num [sourceCut])
  have tHi : r.child<2048 := m.drop.trans pHi
  let δ := if r.source then mainD else du j
  have md : 0<mainD := by norm_num [mainD]
  have dpos : 0<δ := by change 0<(if r.source then mainD else du j);split <;> assumption
  filter_upwards [AuxiliaryTwentyReferences.compare dpos pp md (by norm_num) pHi,
    AuxiliaryTwentyReferences.compare dc0 tp md (by norm_num) tHi] with N hP hT
  have phigh : parentAt j r N≤alphabet mainD 2048 N := hP
  have thigh : childAt j r N≤alphabet mainD 2048 N := (childEq j r N) ▸ hT
  intro q p qp p0 req
  have ln (a b : ℕ) (ap : 0<a) (ab : a≤b) :
      log (a:ℝ)≤log (b:ℝ) := log_le_log (Nat.cast_pos.mpr ap) (Nat.cast_le.mpr ab)
  cases hs : r.source
  · obtain ⟨rfl,qcap⟩ := (show p=1 ∧ q≤parentAt j r N by simpa [requests,hs] using req)
    refine ⟨?_,qcap.trans phigh,Nat.pow_pos (by decide)⟩
    simpa [totalBudget,hs] using ln q _ qp qcap
  · obtain ⟨pcap,qcap⟩ := (show p≤parentAt j r N ∧ q≤childAt j r N by simpa [requests,hs] using req)
    refine ⟨?_,qcap.trans thigh,pcap.trans phigh⟩
    simpa [totalBudget,hs] using add_le_add (ln p _ p0 pcap) (ln q _ qp qcap)

theorem baseRoom {j : ℕ} (late : 12≤j) :
    1/du j/(3*base j)<base j := by
  let A := base j
  have aL : (95/100:ℝ)≤A := (baseRange late).1
  change 1/(3*A/2)/(3*A)<A
  rw [div_div]
  have hp : 0<3*A/2*(3*A) := by positivity
  apply (div_lt_iff₀ hp).mpr
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤95/100) aL 3
  nlinarith only [h]

theorem rational (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j)
    {r : Row} (mem : r∈table j) (eta : ℝ) (ep : 0<eta) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p →
      exp ((2*r.width-(r.parent+sourceTag r)-1/du j/(3*base j)-eta)*H N)≤reference j r N q p := by
  obtain ⟨b0,d0,_⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r mem
  have w0 := (b0.trans_le m.childLower).trans m.room
  have md : 0<mainD := by norm_num [mainD]
  filter_upwards [requestCaps late mem,
    AuxiliaryRationalReference.actual rh (du j) r.width mainD (base j) mainD 2048
      (r.parent+sourceTag r) eta d0 w0 md b0 md (by norm_num) ep (baseRoom late)
      (totalBudget j r) (budgetScale late mem)] with N caps lower
  intro q p pp cond req
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  obtain ⟨logs,_,pCap⟩ := caps q p qp pp req
  exact lower q p pp pCap cond logs

theorem combined (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j)
    {r : Row} (mem : r∈table j) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q p k Q a : ℕ,0<p → 0<k → k≤alphabet mainD 2048 N →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      Q∈fieldPrimes (fieldHeight j N) → a∈offsets (fieldHeight j N) → ∀s : ZMod q,
      ∀v∈AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q a s,
      ∀l : ℝ,
      let X := AuxiliaryPointDensity.radius (du j) N q Q a v/(k:ℝ)
      let y := childAt j r N
      X/(2*(y:ℝ)^C)≤l → l≤X → 0<⌊l⌋₊ ∧ exp (reserve j*H N)≤
        reference j r N q p*(SmoothRatios.Ψ y ⌊l⌋₊/(⌊l⌋₊:ℕ)) := by
  let eta := reserve j/4
  have etp : 0<eta := div_pos (LateAuxiliaryRows.reservePos j) (by norm_num)
  obtain ⟨b0,d0,dc0⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r mem
  have t0 := b0.trans_le m.childLower
  have w0 := t0.trans m.room
  have md : 0<mainD := by norm_num [mainD]
  filter_upwards [rational rh late mem eta etp,requestCaps late mem,timeTop.eventually_gt_atTop 0,
    AuxiliaryPointDensity.actual rh (du j) r.width (childD j r) r.child mainD 2048 C eta
      d0 w0 dc0 t0 md (by norm_num) C0 etp] with N raw caps hp endpoints
  intro q p k Q a pp kp kcap cond req hQ ha s v hv l X y low high
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have kq := caps q p qp pp req
  have point := AuxiliaryTaggedPoints.physical s pp hQ ha hv
  have yy : y=alphabet (childD j r) r.child N := childEq j r N
  rw [yy] at low
  obtain ⟨fp,alg⟩ := endpoints q k (fieldHeight j N*widthAt j r N) Q a qp kp kq.2.1 kcap
    hQ ha s v point l low high
  rw [←yy] at alg
  have rat := raw q p pp cond req
  have product := mul_le_mul rat alg (exp_pos _).le ((exp_pos _).le.trans rat)
  rw [←exp_add] at product
  refine ⟨fp,(exp_le_exp.mpr ?_).trans product⟩
  rw [←neg_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have rs := m.mean
  change 3*reserve j/2≤2*r.width-r.parent-sourceTag r-
    (rationalLoss j+(1/du j+du j*r.width)/(3*r.child)) at rs
  have eq : rationalLoss j=1/du j/(3*base j) := by unfold rationalLoss; rw [div_div];ring
  rw [eq] at rs
  dsimp only [eta]
  linarith only [rs]

end LateAuxiliaryDensity
#print axioms LateAuxiliaryDensity.requestCaps
#print axioms LateAuxiliaryDensity.rational
#print axioms LateAuxiliaryDensity.combined
