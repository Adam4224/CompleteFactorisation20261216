module

public import AuxiliaryTaggedGrid
public import MainInternalRationalCells

@[expose] public section

/-! Astra 6.2. Both actual coordinate populations in every auxiliary
physical grid cell, including a prescribed tag and incoming modulus. -/
noncomputable section
namespace AuxiliaryRationalCells
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPopulation
open RationalGridEnergy
open scoped Topology Classical
set_option maxHeartbeats 1000000

theorem sameNumerators {q y M V p : ℕ} (cond : q=1 ∨ q.Prime ∧ y<q) :
    tagNumerators q y M V p=nums y M V p := by
  rcases cond with rfl|⟨pr,lt⟩
  · rfl
  ext k
  simp only [nums,tagNumerators,SmoothDenominatorMarginal.numerators,mem_filter,
    Nat.coprime_one_right,and_true]
  constructor
  · exact fun h=>⟨h.1,h.2.1,by simp⟩
  · rintro ⟨h,sm,_⟩
    refine ⟨h,sm,(pr.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro dv
    have c := Nat.mem_smoothNumbers'.mp sm q pr dv
    omega

theorem strictBase : ∀ᶠ N : ℕ in atTop,∀q : ℕ,
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → (q=1 ∨ q.Prime ∧ alphabet mainD a N<q) := by
  filter_upwards [(AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2] with N large
  intro q cond
  rcases cond with rfl|⟨pr,le⟩
  · exact Or.inl rfl
  refine Or.inr ⟨pr,lt_of_le_of_ne le ?_⟩
  rintro rfl
  have dv : alphabet mainD a N∣(2:ℕ) := pr.dvd_of_dvd_pow (dvd_refl _ : alphabet mainD a N∣2^bits mainD a N)
  exact (not_le.mpr large) (Nat.le_of_dvd (by decide) dv)

theorem numerators (rh : RiemannHypothesis) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → p≤alphabet mainD 2048 N →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → ∀i : ℕ,
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    ((cell (tagNumerators q y M V p) (numeratorBin (mesh N) M V p) i).card:ℝ)≤
      2048*(tagNumerators q y M V p).card/(mesh N:ℝ) := by
  have dp := constants.1
  have ea := (realRow row).1
  let E := value r.width
  let L := AuxiliaryRationalNumerators.lower d E 2049
  let U := AuxiliaryRationalNumerators.upper d E
  let ex := bits mainD a
  have scales := AuxiliaryRationalNumerators.scales d E 2049 dp ea
  have y := alphabetScale mainD a constants.2.2.1 constants.2.1
  obtain ⟨threshold,whole⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  have axis := AuxiliaryUniformDensity.axesBoth (1/d) a (1/10) threshold (one_div_pos.mpr dp) constants.2.1
    (by norm_num) L U ex scales.1 scales.2 y
  have coef : (1:ℝ)/4096≤1/d/a/2 ∧ 1/d/a+1/10≤1 := by
    norm_num [d,a,delta,baseLevel,units,OneNorm.Auxiliary.scale,OneNorm.Auxiliary.degreeScale,OneNorm.Auxiliary.base]
  filter_upwards [axis,AuxiliaryRationalNumerators.endpoint d E 2049 dp ea,
    AuxiliaryPointDensity.cap mainD 2048 constants.2.2.1 (by norm_num),strictBase,meshRanges,
    scaleTop.eventually_gt_atTop 0] with N ax window cap strict meshInfo xp
  intro q p pp pmax cond i M V y0
  let z := tops M V p
  have n := window p pp (by simpa only [show (2048:ℝ)+1=2049 by norm_num] using cap p pp pmax)
  obtain ⟨low,eb,u0,high,uY,Yu,id⟩ := ax (z:ℝ) (Nat.cast_pos.mpr n.1) n.2.1 n.2.2
  let u := AuxiliaryUniformDensity.index ex N (z:ℝ)
  have bound := mul_le_mul_of_nonneg_right coef.1 xp.le
  have ub := mul_le_mul_of_nonneg_right coef.2 xp.le
  change 1/d/a/2*rootScale N≤u at low
  have fit := meshInfo.2.2 u (by linarith only [bound,low]) (high.trans (ub.trans_eq (one_mul _)))
  rw [sameNumerators (strict q cond)]
  exact whole u u0 _ _ _ _ _ eb meshInfo.1 pp n.1 uY Yu id fit.1 fit.2 i

theorem denominators (rh : RiemannHypothesis) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p k : ℕ,
    let V := alphabet d (value r.width) N
    ((cell (keptDen V q p) (denominatorBin (mesh N) V) k).card:ℝ)≤
      128*(keptDen V q p).card/(mesh N:ℝ) := by
  let E := value r.width
  have ep := (realRow row).1
  have vtop := AuxiliaryRationalReference.alphTop d E constants.1 ep
  have nt : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp (nt.comp vtop))
  filter_upwards [vtop.eventually_ge_atTop 32,vtop.eventually primePriceSmall,vtop.eventually (den rh),
    (alphabetScale d E constants.1 ep).eventually (lt_mem_nhds (half_lt_self ep)),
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

end AuxiliaryRationalCells
#print axioms AuxiliaryRationalCells.numerators
#print axioms AuxiliaryRationalCells.denominators
