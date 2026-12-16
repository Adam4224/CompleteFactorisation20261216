module

public import LateInternalProjectionRates
public import MainInternalRationalCells

@[expose] public section

/-! Astra 6.2. Exact finite cells on the angular mesh in every printed internal box. -/
noncomputable section
namespace LateInternalProjectionCells
open Finset Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation MainInternalRational
open FifthChildRationalGrid RationalGridEnergy
open scoped Classical BigOperators Topology
open NativeLateMainSchedule LateInternalGeometry
open MainInternalRationalCells (meshLog)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

theorem interval {j₀ : ℕ} (late : 15≤j₀) :
    ∀ᶠ N : ℕ in atTop,∀e : ℕ,lower j₀ N≤e → e≤upper j₀ N →
      2^FifthWindowCase.baseBits N≤width j₀ N e ∧ width j₀ N e≤width j₀ N (topBits N) := by
  filter_upwards [reserveReady late] with N ready
  intro e lo hi
  exact ⟨(Nat.pow_le_pow_right (by decide : 0<2) (NativeLateMainIncoming.baseMonotone late N)).trans
      (Nat.pow_le_pow_right (by decide) (LateInternalRational.baseFits lo)),
    widthMonotone j₀ N (hi.trans ready.2.2.2.2.1)⟩

theorem numeratorCells {j₀ : ℕ} (late : 15≤j₀) (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    lower j₀ N≤e → e≤upper j₀ N → q.Prime → 2^lower j₀ N≤q →
    ∀i : ℕ, let v := width j₀ N e
    ((cell (childNumerators q (y N) (M N) v) (vkey (mesh N) (M N) v) i).card:ℝ)≤
    4096*(childNumerators q (y N) (M N) v).card/(mesh N:ℝ) := by
  obtain ⟨u0,data⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  filter_upwards [interval late,LateInternalRational.windows late,LateInternalRational.afterDeletion late rh,meshRanges,baseTop.eventually_ge_atTop 32,
    scaleTop.eventually_ge_atTop (max 1100 (1100*u0))] with N bounds win del meshH bot big
  intro e q lo hi qp qlo i v
  obtain ⟨vlow,vtop⟩ := bounds e lo hi
  have v32 : 32≤v := bot.trans vlow
  have w := win v v32 vtop
  let u := axis N v
  have up : 0<u := by linarith only [w.lower,(le_max_left _ _).trans big]
  have uL : u0≤u := by linarith only [w.lower,(le_max_right _ _).trans big]
  have LL : rootScale N≤4096*u := by linarith only [w.lower,up]
  have UL : u≤rootScale N := by linarith only [w.upper,up]
  obtain ⟨a,b⟩ := meshH.2.2 u LL UL
  have top : tops (M N) v 1=numeratorEnd (M N) v := by simp [tops,numeratorEnd]
  have volume : (tops (M N) v 1:ℝ)=exp (u*log (y N:ℝ)) := top.symm ▸ w.identity
  have c := data u uL (rationalBits N) (mesh N) (M N) v 1 w.bits meshH.1 (by decide)
    (top.symm ▸ w.positive) w.rangeLow w.rangeHigh volume a b i
  have sub : childNumerators q (y N) (M N) v⊆nums (y N) (M N) v 1 := by
    intro x hx
    simp only [nums,tagNumerators,mul_one,SmoothDenominatorMarginal.numerators,mem_filter,Nat.coprime_one_right,and_true]
    exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,Nat.coprime_one_right _⟩
  have subcell := filter_subset_filter (fun x => vkey (mesh N) (M N) v x=i) sub
  have half := (del v q v32 vtop qp ((Nat.pow_le_pow_right (by decide) (NativeLateMainIncoming.baseMonotone late N)).trans qlo)).1
  have h : (2048:ℝ)*(nums (y N) (M N) v 1).card≤4096*(childNumerators q (y N) (M N) v).card := by linarith only [half]
  exact (Nat.cast_le.mpr (card_le_card subcell)).trans (c.trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)))

theorem denominatorCells {j₀ : ℕ} (late : 15≤j₀) (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    lower j₀ N≤e → e≤upper j₀ N → q.Prime → ∀k : ℕ, let v := width j₀ N e
    ((cell (childDenominatorsAt q v) (bkey (mesh N) v) k).card:ℝ)≤128*(childDenominatorsAt q v).card/(mesh N:ℝ) := by
  obtain ⟨s,price⟩ := eventually_atTop.mp primePriceSmall
  filter_upwards [interval late,meshLog (by norm_num : (0:ℝ)<1/1000),meshRanges,MainInternalRational.terminalLog,
    baseTop.eventually_ge_atTop (max 32 s),timeTop.eventually_ge_atTop 10000,MainInternalRational.denominators rh,
    LateInternalRational.logWidth late] with N bounds meshL meshH base bot Hbig supply width
  intro e q lo hi qp k v
  obtain ⟨vlow,vtop⟩ := bounds e lo hi
  have v32 : 32≤v := ((le_max_left _ _).trans bot).trans vlow
  have vp : 0<(v:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have v1 : 1<(v:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have j0 : 0<mesh N := (by decide : 0<2).trans_le meshH.1
  have jp : 0<(mesh N:ℝ) := Nat.cast_pos.mpr j0
  have lower := base.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2) : 0<2^FifthWindowCase.baseBits N)) (Nat.cast_le.mpr vlow))
  have margin : 32*(mesh N:ℝ)≤(v:ℝ)^(1/4:ℝ) := (log_le_log_iff (mul_pos (by norm_num) jp) (rpow_pos_of_pos vp _)).mp (by
    rw [log_mul (by norm_num) jp.ne',log_rpow vp]
    linarith only [meshL,lower,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)])
  have full := margin.trans ((rpow_le_rpow_of_exponent_le v1.le (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one (v:ℝ)))
  have jv : mesh N≤v := Nat.cast_le.mp (by linarith only [full,jp] : (mesh N:ℝ)≤v)
  have p := price v (((le_max_right _ _).trans bot).trans vlow)
  have paid : primePrice v≤(v:ℝ)/(32*mesh N) := p.trans ((le_div_iff₀ (mul_pos (by norm_num) jp)).mpr (by
    have b := mul_le_mul_of_nonneg_left margin (rpow_nonneg vp.le (3/4:ℝ))
    rw [←rpow_add vp] at b
    norm_num at b
    exact b))
  have den := denominatorCell rh j0 jv v32 paid k
  have s := supply v q vlow qp
  have lv : 0<log (v:ℝ) := log_pos v1
  have large : 2≤(dens v).card := by
    have expV : exp ((3/1000:ℝ)*H N)≤(v:ℝ) := (le_log_iff_exp_le vp).mp (by linarith only [lower,Hbig])
    have t := (width v v32 vtop).trans expV
    have g : (2:ℝ)≤(v:ℝ)/(16*log (v:ℝ)) := (le_div_iff₀ (mul_pos (by norm_num) lv)).mpr (by linarith only [t,lv])
    have z := g.trans s
    rw [FifthActiveRational.denominatorErase qp] at z
    exact_mod_cast z.trans (Nat.cast_le.mpr (card_le_card (erase_subset q (dens v))))
  have half := FifthActiveRational.denominatorHalf qp large
  have sub : cell (childDenominatorsAt q v) (bkey (mesh N) v) k⊆cell (dens v) (bkey (mesh N) v) k := by
    intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩
  have h : (64:ℝ)*(dens v).card≤128*(childDenominatorsAt q v).card := by linarith only [half]
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (den.trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)))

end LateInternalProjectionCells
#print axioms LateInternalProjectionCells.numeratorCells
#print axioms LateInternalProjectionCells.denominatorCells
