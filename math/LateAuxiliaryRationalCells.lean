module

public import LateAuxiliaryWeightedSieve
public import AuxiliaryRationalCells

@[expose] public section

/-! Astra 6.2. Actual RH population caps on both rational grid axes,
uniformly in the label of every generated late auxiliary row. -/
noncomputable section
namespace LateAuxiliaryRationalCells

open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open LateAuxiliarySchedule LateAuxiliaryDensity
open AuxiliaryPrintedScales AuxiliaryTaggedPopulation RationalGridEnergy
open scoped Topology Classical BigOperators

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem strictBase {s : ℕ} (late : 12≤s) : ∀ᶠ N : ℕ in atTop,∀q : ℕ,
    (q=1 ∨ q.Prime ∧ baseCut s N≤q) → (q=1 ∨ q.Prime ∧ baseCut s N<q) := by
  have A0 := (scalePos late (first s)).1
  filter_upwards [(AuxiliaryRationalReference.alphTop mainD (base s) (by norm_num [mainD]) A0).eventually_gt_atTop 2]
    with N large
  intro q cond
  rcases cond with rfl|⟨pr,le⟩
  · exact Or.inl rfl
  refine Or.inr ⟨pr,lt_of_le_of_ne le ?_⟩
  rintro rfl
  have dv : baseCut s N∣(2:ℕ) :=
    pr.dvd_of_dvd_pow (dvd_refl _ : baseCut s N∣2^bits mainD (base s) N)
  exact (not_le.mpr large) (Nat.le_of_dvd (by decide) dv)

theorem numerators (rh : RiemannHypothesis) {s : ℕ} (late : 12≤s) {r : Row} (row : r∈table s) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → p≤alphabet mainD 2048 N →
    (q=1 ∨ q.Prime ∧ baseCut s N≤q) → ∀i : ℕ,
    let M := LateAuxiliarySchedule.fieldHeight s N
    let V := widthAt s r N
    let y := baseCut s N
    ((cell (tagNumerators q y M V p) (numeratorBin (mesh N) M V p) i).card:ℝ)≤
      2048*(tagNumerators q y M V p).card/(mesh N:ℝ) := by
  obtain ⟨a0,d0,_⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r row
  have e0 := (a0.trans_le m.childLower).trans m.room
  let d := du s
  let A := base s
  let E := r.width
  let L := AuxiliaryRationalNumerators.lower d E 2049
  let U := AuxiliaryRationalNumerators.upper d E
  let ex := bits mainD A
  have md : 0<mainD := by norm_num [mainD]
  have scales := AuxiliaryRationalNumerators.scales d E 2049 d0 e0
  have y := alphabetScale mainD A md a0
  obtain ⟨threshold,whole⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  have axis := AuxiliaryUniformDensity.axesBoth (1/d) A (1/10) threshold (one_div_pos.mpr d0) a0
    (by norm_num) L U ex scales.1 scales.2 y
  have coef : (1:ℝ)/4096≤1/d/A/2 ∧ 1/d/A+1/10≤1 := by
    obtain ⟨lo,hi⟩ := baseRange late
    have dl : (57/40:ℝ)≤d := by change (57/40:ℝ)≤3*A/2;linarith only [lo]
    have dh : d≤3/2 := by change 3*A/2≤(3/2:ℝ);linarith only [hi]
    have P := mul_pos d0 a0
    have PL := mul_le_mul dl lo (by norm_num : (0:ℝ)≤95/100) d0.le
    have PU := mul_le_mul dh hi a0.le (by norm_num : (0:ℝ)≤3/2)
    have lower : (135375/100000:ℝ)≤d*A := by nlinarith only [PL]
    have upper : d*A≤3/2 := by simpa only [mul_one] using PU
    have dA : 1/d/A=1/(d*A) := by rw [div_div]
    rw [dA]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact (le_div_iff₀ P).mpr (by linarith only [upper])
    · have h : 1/(d*A)≤9/10 := (div_le_iff₀ P).mpr (by linarith only [lower])
      linarith only [h]
  filter_upwards [axis,AuxiliaryRationalNumerators.endpoint d E 2049 d0 e0,
    AuxiliaryPointDensity.cap mainD 2048 md (by norm_num),strictBase late,meshRanges,
    scaleTop.eventually_gt_atTop 0] with N ax window cap strict meshInfo xp
  intro q p pp pmax cond i M V y0
  let z := tops M V p
  have n := window p pp (by simpa only [show (2048:ℝ)+1=2049 by norm_num] using cap p pp pmax)
  obtain ⟨low,eb,u0,high,uY,Yu,id⟩ := ax (z:ℝ) (Nat.cast_pos.mpr n.1) n.2.1 n.2.2
  let u := AuxiliaryUniformDensity.index ex N (z:ℝ)
  have bound := mul_le_mul_of_nonneg_right coef.1 xp.le
  have ub := mul_le_mul_of_nonneg_right coef.2 xp.le
  change 1/d/A/2*rootScale N≤u at low
  have fit := meshInfo.2.2 u (by linarith only [bound,low]) (high.trans (ub.trans_eq (one_mul _)))
  rw [AuxiliaryRationalCells.sameNumerators (strict q cond)]
  exact whole u u0 _ _ _ _ _ eb meshInfo.1 pp n.1 uY Yu id fit.1 fit.2 i

theorem denominators (rh : RiemannHypothesis) {s : ℕ} (late : 12≤s) {r : Row} (row : r∈table s) :
    ∀ᶠ N : ℕ in atTop,∀q p k : ℕ,
    let V := widthAt s r N
    ((cell (keptDen V q p) (denominatorBin (mesh N) V) k).card:ℝ)≤
      128*(keptDen V q p).card/(mesh N:ℝ) := by
  let E := r.width
  obtain ⟨b0,d0,_⟩ := scalePos late r
  have m := LateAuxiliaryRows.all late r row
  have ep := (b0.trans_le m.childLower).trans m.room
  let d := du s
  have vtop := AuxiliaryRationalReference.alphTop d E d0 ep
  have nt : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp (nt.comp vtop))
  filter_upwards [vtop.eventually_ge_atTop 32,vtop.eventually primePriceSmall,vtop.eventually (den rh),
    (alphabetScale d E d0 ep).eventually (lt_mem_nhds (half_lt_self ep)),
    MainInternalRationalCells.meshLog (show 0<E/32 by positivity),meshRanges,
    timeTop.eventually_ge_atTop (32*log 32/E),timeTop.eventually_gt_atTop 0,
    grow.eventually_ge_atTop 64] with N v32 cost supply vlow meshL meshInfo room hp many
  intro q p k V
  let j := mesh N
  have j0 : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have jp : 0<(j:ℝ) := Nat.cast_pos.mpr j0
  have v1 : 1<(V:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have vp := zero_lt_one.trans v1
  have logCap : 32*(j:ℝ)≤(V:ℝ)^(1/4:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) jp) (rpow_pos_of_pos vp _)).mp
    rw [log_mul (by norm_num : (32:ℝ)≠0) jp.ne',log_rpow vp]
    have rm := (div_le_iff₀ ep).mp room
    have low := (lt_div_iff₀ hp).mp vlow
    change log (j:ℝ)≤E/32*H N at meshL
    change E/2*H N<log (V:ℝ) at low
    change 32*log 32≤H N*E at rm
    have log32 : log 32≤E*H N/32 := (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr (by
      rw [mul_comm E,mul_comm (log 32)]; exact rm)
    calc
      _ ≤ E*H N/32+E/32*H N := add_le_add log32 meshL
      _ ≤ (1/4:ℝ)*(E/2*H N) := by nlinarith only [mul_nonneg ep.le hp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left low.le (by norm_num)
  have jv : j≤V := Nat.cast_le.mp (show (j:ℝ)≤V by
    have x := logCap.trans ((rpow_le_rpow_of_exponent_le v1.le (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one _))
    linarith only [x,jp])
  have paid : primePrice V≤(V:ℝ)/(32*(j:ℝ)) := by
    apply cost.trans ((le_div_iff₀ (mul_pos (by norm_num) jp)).mpr ?_)
    have b := mul_le_mul_of_nonneg_left logCap (rpow_nonneg vp.le (3/4:ℝ))
    rw [←rpow_add vp] at b
    norm_num at b
    exact b
  have high := denominatorCell rh j0 jv v32 paid k
  have sub : cell (keptDen V q p) (denominatorBin j V) k⊆cell (dens V) (denominatorBin j V) k := by
    intro b hb
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hb).1),(mem_filter.mp hb).2⟩
  have lost (t : ℕ) (s : Finset ℕ) : s.card≤(s.erase t).card+1 := by
    by_cases h:t∈s
    · rw [card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega
  have h1 := lost q (dens V)
  have h2 := lost p ((dens V).erase q)
  have total : (dens V).card≤2*(keptDen V q p).card := by
    change 64≤exp (log (V:ℝ))/(log (V:ℝ))^1 at many
    rw [exp_log vp,pow_one] at many
    have m := (le_div_iff₀ (log_pos v1)).mp many
    have two : (2:ℝ)≤(V:ℝ)/(32*log (V:ℝ)) := (le_div_iff₀ (mul_pos (by norm_num) (log_pos v1))).mpr (by linarith only [m])
    have b : 2≤(keptDen V q p).card := by exact_mod_cast two.trans (supply q p)
    unfold keptDen at b ⊢
    omega
  have factor : 64*((dens V).card:ℝ)≤128*(keptDen V q p).card := by
    have z : ((dens V).card:ℝ)≤2*(keptDen V q p).card := by exact_mod_cast total
    linarith only [z]
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (high.trans (div_le_div_of_nonneg_right factor jp.le))


end LateAuxiliaryRationalCells
#print axioms LateAuxiliaryRationalCells.numerators
#print axioms LateAuxiliaryRationalCells.denominators
