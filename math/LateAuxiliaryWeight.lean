module

public import LateAuxiliaryWindow
public import AuxiliaryEnvelopeAtPoint

@[expose] public section

/-! Astra 6.2. The actual weighted auxiliary component prices, with the
full complete-band test and the exact finite retained-height mask. -/
noncomputable section
namespace LateAuxiliaryWeight
open Filter Real Finset IntegerInputScales FifthIncoming
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryMargins LateAuxiliaryDensity
open LateAuxiliaryWindow OriginalUniformSignedScales PhysicalPointTest FixedContentBand
open OriginalMainCalibration (Mode)
open FifthOwnRationalPopulation (timeTop workTop workScale)
open scoped Topology Classical

set_option maxHeartbeats 7100000
set_option maxRecDepth 16000

def pointSite {j : ℕ} {r : Row} {N q p Q a : ℕ} (pp : 0<p)
    (hQ : Q∈fieldPrimes (fieldHeight j N)) (ha : a∈offsets (fieldHeight j N))
    (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q a s) :
    BoxSite j r N :=
  AuxiliaryEnvelopeAtPoint.site (FifthChildAlgebra.pointData s hQ ha
    (AuxiliaryTaggedPoints.physicalWithTag s pp hQ ha hv))

def actualDensity {j : ℕ} {r : Row} {N : ℕ} (q Q a : ℕ)
    (ask : Request (exponent j r N)) (v : ℕ×ℕ) :=
  ref ask ⌊AuxiliaryPointDensity.radius (du j) N q Q a v⌋₊ (FifthSourceUnit.step Q a v).natAbs

theorem floor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (mem : r∈table j) (C ω η : ℝ) (_C0 : 0≤C) (ω0 : 0<ω) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,0<q → q≤alphabet mainD 2048 N →
      ∀v : BoxSite j r N,∀l : ℝ,∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      radius q v/(2*(childAt j r N:ℝ)^C)≤l → l≤radius q v →
      0<⌊l⌋₊ ∧ exp (-((ratio j r/3+η)*H N))≤ref o.ask ⌊l⌋₊ v.h := by
  let α := ratio j r/3+η/2
  have he := half_pos ep
  have hs : α+η/2=ratio j r/3+η := by dsimp only [α];ring
  filter_upwards [atBox rh late mem C (η/2) he,scales late mem,
    OriginalMainCalibration.bandReference rh grh 8192 ω α (η/2) (by norm_num) ω0 he,
    AuxiliaryPointDensity.cap mainD 2048 (by norm_num [mainD]) (by norm_num),
    timeTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0] with N points bounds refcap cap Hp Wp
  intro q q0 qcap v l o low high
  obtain ⟨yl,yh,_,_,pcap,mN⟩ := bounds
  have top (p : ℕ) (pp : 0<p) (pc : p≤parentAt j r N) :=
    points q p q0 qcap pp (pc.trans pcap) v l low high
  have pos1 : 1≤parentAt j r N := Nat.pow_pos (by decide)
  obtain ⟨pos,_,_,_,ob⟩ := top 1 (by decide) pos1
  refine ⟨pos,?_⟩
  cases o with
  | ordinary =>
    change _≤FixedContentBand.dens _ _ _ 
    exact (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (by linarith only [ep] : ratio j r/3+η/2≤ratio j r/3+η) Hp.le))).trans ob
  | octave P w lo hi wt =>
    have y0 : 0≤levelY (exponent j r N) := (mul_nonneg (by norm_num : (0:ℝ)≤24/25) Hp.le).trans yl
    have Hlow : H N≤8192*levelY (exponent j r N) := by linarith only [yl,y0]
    have P0 : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
    have pCost := cap (2*P) P0 (hi.trans pcap)
    norm_num only [show (2048:ℝ)+1=2049 by norm_num] at pCost
    have hw : H N≤2*workScale N := by linarith only [yl,yh,Wp]
    have pc : log ((2*P:ℕ):ℝ)≤8192*workScale N := by
      exact pCost.trans ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2049)).trans
        (by nlinarith only [Wp]))
    have z := refcap (exponent j r N) ⌊l⌋₊ v.h P w lo wt v.pos (v.high.trans mN) Hlow pc (by
      intro p pj
      have pm := (mem_filter.mp (mem_filter.mp pj).1).1
      obtain ⟨PL,PU⟩ := mem_Ioc.mp pm
      exact (top p ((Nat.zero_le _).trans_lt PL) (PU.trans hi)).2.2.2.2)
    rw [hs] at z
    exact z

theorem combined (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j)
    (C ω : ℝ) (C0 : 0≤C) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p Q a : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p → Q∈fieldPrimes (fieldHeight j N) → a∈offsets (fieldHeight j N) →
      ∀s : ZMod q,
      ∀v∈AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q a s,
      ∀ (l : ℝ) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      let X := AuxiliaryPointDensity.radius (du j) N q Q a v
      X/(2*(childAt j r N:ℝ)^C)≤l → l≤X →
      0<⌊l⌋₊ ∧ exp (reserve j*H N)≤reference j r N q p * ref o.ask ⌊l⌋₊ (FifthSourceUnit.step Q a v).natAbs := by
  let η := reserve j/4
  have etp : 0<η := div_pos (LateAuxiliaryRows.reservePos j) (by norm_num)
  have m := LateAuxiliaryRows.all late r mem
  filter_upwards [floor rh grh late mem C ω η C0 ω0 etp,rational rh late mem η etp,
     requestCaps late mem,timeTop.eventually_gt_atTop 0] with N alg rat caps hp
  intro q p Q a pp cond req hQ ha s v hv l o X low high
  have qp : 0<q := cond.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  let u := pointSite (j:=j) (r:=r) pp hQ ha s hv
  obtain ⟨lp,z⟩ := alg q qp (caps q p qp pp req).2.1 u l o low high
  have rr := rat q p pp cond req
  have product := mul_le_mul rr z (exp_pos _).le ((exp_pos _).le.trans rr)
  rw [←exp_add] at product
  refine ⟨lp,(exp_le_exp.mpr ?_).trans product⟩
  rw [←neg_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have rs := m.mean
  have sEq : rationalLoss j=1/du j/(3*base j) := by unfold rationalLoss; rw [div_div];ring
  have rEq : ratio j r/3=(1/du j+du j*r.width)/(3*r.child) := by unfold ratio;ring
  unfold totalLoss at rs
  rw [sEq,←rEq] at rs
  dsimp only [η]
  linarith only [rs]

end LateAuxiliaryWeight
#print axioms LateAuxiliaryWeight.floor
#print axioms LateAuxiliaryWeight.combined
