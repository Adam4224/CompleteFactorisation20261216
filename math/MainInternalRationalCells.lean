module

public import MainInternalRationalLaw

@[expose] public section

/-! Astra 6.2. Exact finite cells on the angular mesh in every printed internal box. -/
noncomputable section
namespace MainInternalRationalCells
open Finset Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation MainInternalRational
open FifthChildRationalGrid RationalGridEnergy
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

theorem meshLog {c : ℝ} (cp : 0<c) : ∀ᶠ N : ℕ in atTop, log (mesh N:ℝ)≤c*H N := by
  filter_upwards [geometry,ShortDescent.logarithmBudget 4 (by norm_num) 2 (by norm_num : (0:ℝ)<1/30),
    lamTop.eventually_ge_atTop (2/c)] with N g l h
  let d := D N
  let x := rootScale N
  let b := d^(1/6:ℝ)
  have d1 : 1≤d := g.1
  have dp := zero_lt_one.trans_le d1
  have x1 : 1≤x := Real.one_le_rpow d1 (by norm_num)
  have xp := zero_lt_one.trans_le x1
  have q := pow_le_pow_left₀ (zero_le_one.trans g.2.1) g.2.2.1 2
  have t : (lam N)^2≤d^(1/30:ℝ) := by nlinarith only [q,l]
  have z : meshExponent N≤x := by
    have step := mul_le_mul_of_nonneg_left t (rpow_nonneg dp.le (1/6:ℝ))
    change meshExponent N≤b*d^(1/30:ℝ) at step
    have eq : b*d^(1/30:ℝ)=d^(1/5:ℝ) := by dsimp only [b];rw [←rpow_add dp];norm_num
    exact step.trans (eq.le.trans (rpow_le_rpow_of_exponent_le d1 (by norm_num : (1/5:ℝ)≤1/3)))
  have s0 : 0≤meshExponent N := by unfold meshExponent;positivity
  have one : log 2≤1 := by have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith only [a]
  have upper : log (mesh N:ℝ)≤meshExponent N+log 2 := (RoundedScoreCutoffs.ceilLog s0).2.2
  have gg : log (mesh N:ℝ)≤2*x := by linarith only [z,one,upper,x1]
  have lc := (div_le_iff₀ cp).mp h
  have pay := mul_le_mul_of_nonneg_left lc xp.le
  change log (mesh N:ℝ)≤c*(x*lam N)
  nlinarith only [gg,pay]

theorem numeratorCells (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    baseBits N≤e → e≤firstBits N → q.Prime → 2^baseBits N≤q →
    ∀i : ℕ, let v := internalWidth N e
    ((cell (childNumerators q (y N) (M N) v) (vkey (mesh N) (M N) v) i).card:ℝ)≤
    4096*(childNumerators q (y N) (M N) v).card/(mesh N:ℝ) := by
  obtain ⟨u0,data⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  filter_upwards [windows,MainInternalRational.afterDeletion rh,meshRanges,baseTop.eventually_ge_atTop 32,
    scaleTop.eventually_ge_atTop (max 1100 (1100*u0))] with N win del meshH bot big
  intro e q lo hi qp qlo i v
  obtain ⟨vlow,vtop⟩ := widthRange lo hi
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
  have half := (del v q v32 vtop qp qlo).1
  have h : (2048:ℝ)*(nums (y N) (M N) v 1).card≤4096*(childNumerators q (y N) (M N) v).card := by linarith only [half]
  exact (Nat.cast_le.mpr (card_le_card subcell)).trans (c.trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)))

theorem denominatorCells (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    baseBits N≤e → e≤firstBits N → q.Prime → ∀k : ℕ, let v := internalWidth N e
    ((cell (childDenominatorsAt q v) (bkey (mesh N) v) k).card:ℝ)≤128*(childDenominatorsAt q v).card/(mesh N:ℝ) := by
  obtain ⟨s,price⟩ := eventually_atTop.mp primePriceSmall
  filter_upwards [meshLog (by norm_num : (0:ℝ)<1/1000),meshRanges,MainInternalRational.terminalLog,
    baseTop.eventually_ge_atTop (max 32 s),timeTop.eventually_ge_atTop 10000,MainInternalRational.denominators rh,
    MainInternalRational.logWidth] with N meshL meshH base bot Hbig supply width
  intro e q lo hi qp k v
  obtain ⟨vlow,vtop⟩ := widthRange lo hi
  have v32 : 32≤v := ((le_max_left _ _).trans bot).trans vlow
  have vp : 0<(v:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have v1 : 1<(v:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have j0 : 0<mesh N := (by decide : 0<2).trans_le meshH.1
  have jp : 0<(mesh N:ℝ) := Nat.cast_pos.mpr j0
  have lower := base.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2) : 0<2^baseBits N)) (Nat.cast_le.mpr vlow))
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

end MainInternalRationalCells
#print axioms MainInternalRationalCells.numeratorCells
#print axioms MainInternalRationalCells.denominatorCells
