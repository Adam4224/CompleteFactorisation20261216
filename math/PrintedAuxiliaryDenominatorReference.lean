module

public import AuxiliaryDenominatorActual
public import AuxiliaryCellCalibration

@[expose] public section

/-! Astra 6.2. The deterministic denominator-weighted reference for the
actual displayed auxiliary rows and all physical denominator primes. -/
noncomputable section
namespace PrintedAuxiliaryDenominatorReference

open Filter Finset Real IntegerInputScales FifthIncoming ActualFieldDegree
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryDividedAnchors
open AuxiliarySignedScales AuxiliaryTaggedPopulation
open AuxiliaryOuterReferences (Site)
open AuxiliaryPrintedEndpoint (outer)
open AuxiliaryDenominatorDensity (denominator edge)
open OriginalMainCalibration (Mode)
open AuxiliaryDenominatorBand (parentsSubset parentRate)
open PhysicalPointTest
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 18600

def weightedReference (R : Row) (N q p : ℕ) (ask : Request (exponent R N)) : ℝ :=
  ((tagNumerators q (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) p).card:ℝ)*
    (∑ b∈keptDen (alphabet d (value R.width) N) q p,denominator R N q b ask)/
      ((q.totient:ℝ)*(height d N:ℝ))

def boxSite (R : Row) (N b : ℕ) (Mp : 0<height d N)
    (lo : (alphabet d (value R.width) N:ℝ)/2≤b) (hi : b≤alphabet d (value R.width) N) :
    Site (height d N) (alphabet d (value R.width) N) :=
  ⟨height d N*alphabet d (value R.width) N,b,0,
    Nat.mul_pos Mp (Nat.pow_pos (by decide)),
    (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (1:ℝ)≤8)).trans_eq
      (Nat.cast_mul _ _).symm,le_rfl,lo,hi,le_rfl,zero_le_one⟩

theorem weakMask {e : ℕ} (o : Request e) (X h : ℕ) : ref o X h≤ref o X 1 := by
  rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion]
  exact sum_le_sum_of_subset_of_nonneg (parentsSubset o h) (fun p pm _ =>
    mul_nonneg (parentRate o 1 p pm)
      (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

theorem perDenominator (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Row} (row : R∈table) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
      requests R N q p → ∀b : ℕ,(alphabet d (value R.width) N:ℝ)/2≤b → b≤alphabet d (value R.width) N →
      ∀o : Mode (parentExp R N) (exponent R N) ω ω0,
      exp ((1/10^9:ℝ)*H N)≤AuxiliaryTwentyReferences.ref R N q p*denominator R N q b o.ask := by
  let ε : ℝ := 1/(4*10^9)
  have ep : 0<ε := by norm_num [ε]
  filter_upwards [AuxiliaryCellCalibration.bandFloor rh grh row 0 ω ε (by norm_num) ω0 ep,
    rational rh row ε ep,requestCaps row,timeTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0]
    with N floorPop rationalPop caps Hn Mp
  intro q p pp cond req b bL bU o
  let s := boxSite R N b Mp bL bU
  let X := edge R N q b
  have qp : 0<q := cond.elim (fun e=>e ▸ (by decide)) (fun z=>z.1.pos)
  have X0 : 0≤X := by dsimp only [X,edge,outer];positivity
  have bb := (floorPop q s.h s.b s.t X o qp (caps q p qp pp req).2.1
    s.pos s.low s.high s.left s.right s.t0 s.t1
    (by change X/(2*(childCap R N:ℝ)^(0:ℝ))≤X;rw [rpow_zero,mul_one];exact div_le_self X0 (by norm_num))
    (le_rfl : X≤X)).2
  have hh := weakMask o.ask ⌊X⌋₊ s.h
  have rational := rationalPop q p pp cond req
  have product := mul_le_mul rational (bb.trans hh) (exp_pos _).le ((exp_pos _).le.trans rational)
  rw [←exp_add] at product
  apply (exp_le_exp.mpr ?_).trans product
  rw [←neg_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ Hn.le
  have g := (realRow row).2.2.2.2.2.2
  have eq : ratio R/3=(1/d+d*value R.width)/(3*value R.child) := by dsimp only [ratio];ring
  rw [eq]
  let A := 2*value R.width-z R-1/d/(3*a)
  let B := (1/d+d*value R.width)/(3*value R.child)
  change (2/10^9:ℝ)<A-B at g
  change 1/10^9≤A-ε+ -(B+ε)
  have coarse : (1/10^9:ℝ)+2*ε≤2/10^9 := by norm_num [ε]
  exact ((le_sub_iff_add_le).mpr coarse).trans ((sub_le_sub_right g.le _).trans_eq (by ring))

theorem component (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Row} (row : R∈table) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
      requests R N q p → ∀o : Mode (parentExp R N) (exponent R N) ω ω0,
      exp ((1/10^9:ℝ)*H N)≤weightedReference R N q p o.ask := by
  filter_upwards [perDenominator rh grh row ω ω0,AuxiliaryActualBudget.trueReference rh row,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0] with N each pop Mpos
  intro q p pp cond req o
  let M := height d N
  let V := alphabet d (value R.width) N
  let U := tagNumerators q (alphabet mainD a N) M V p
  let B := keptDen V q p
  let c := fun b=>denominator R N q b o.ask
  let m := AuxiliaryTwentyReferences.ref R N q p
  let E := exp ((1/10^9:ℝ)*H N)
  have qp : 0<q := cond.elim (fun e=>e ▸ (by decide)) (fun t=>t.1.pos)
  have qpR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have MpR : 0<(M:ℝ) := Nat.cast_pos.mpr Mpos
  have mform : m=(U.card:ℝ)*(B.card:ℝ)/((q:ℝ)*(M:ℝ)) := rfl
  have mp : 0<m := (exp_pos _).trans_le (pop q p pp cond req)
  have Bp : 0<(B.card:ℝ) := by
    by_contra! no
    have e : (B.card:ℝ)=0 := le_antisymm no (Nat.cast_nonneg _)
    rw [mform,e,mul_zero,zero_div] at mp
    exact lt_irrefl 0 mp
  have msum : (B.card:ℝ)*E≤m*(∑b∈B,c b) := by
    calc
      (B.card:ℝ)*E = ∑ _b∈B,E := by simp
      _ ≤ ∑ b∈B,m*c b := by
        apply sum_le_sum
        intro b bm
        have vb : b∈childDenominators V := mem_of_mem_erase (mem_of_mem_erase bm)
        have low : (V:ℝ)/2≤b := by
          have t := (denominatorData vb).2.1
          apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
          exact_mod_cast (show V≤b*2 by omega)
        exact each q p pp cond req b low (denominatorLe vb) o
      _ = _ := (mul_sum _ _ _).symm
  have mid : E≤(U.card:ℝ)*(∑b∈B,c b)/((q:ℝ)*(M:ℝ)) := by
    apply (mul_le_mul_iff_right₀ Bp).mp
    calc
      (B.card:ℝ)*E≤m*(∑b∈B,c b) := msum
      _ = _ := by rw [mform];ring
  have tot0 : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have num0 : 0≤(U.card:ℝ)*(∑b∈B,c b) :=
    (mul_pos (exp_pos _) (mul_pos qpR MpR)).le.trans ((le_div_iff₀ (mul_pos qpR MpR)).mp mid)
  have dec : (q.totient:ℝ)*(M:ℝ)≤(q:ℝ)*(M:ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) MpR.le
  exact mid.trans (div_le_div_of_nonneg_left num0 (mul_pos tot0 MpR) dec)

end PrintedAuxiliaryDenominatorReference
#print axioms PrintedAuxiliaryDenominatorReference.component
