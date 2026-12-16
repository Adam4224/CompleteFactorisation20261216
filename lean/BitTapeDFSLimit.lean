module

public import BitTapeDFSUniform

@[expose] public section

/-! A polynomial factor in bit length absorbs traversal and
serialization. The printed denominator and leading coefficient are
unchanged by the physical recursion. -/
noncomputable section
namespace BitTape.DFS
open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open scoped ENNReal
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {B : Node} {N : ℕ} {c : ℝ}

private theorem absorb {s x : ℝ} (hs : 0 ≤ s) (ge : 1≤x) :
    2*s*(x+2*(12*(s+1)))+2*(2*s+s*(2*s+1)+7) ≤ 100*(s+1)^2*x := by
  have h := sub_nonneg.mpr ge
  nlinarith only [ge,hs,sq_nonneg s,mul_nonneg hs h,mul_nonneg (sq_nonneg s) h]

theorem mean_le {x : ℝ} (h : NodeBound B N (ENNReal.ofReal x))
    (large : 1<N) (ge : 1≤x) (p : ℕ) :
    mean B p N ≤ 100*((N.size:ℝ)+1)^2*x := by
  have f : limit N (ENNReal.ofReal x)≠∞ := by unfold limit bill;finiteness
  have a := ENNReal.toReal_mono f (expected h large p)
  unfold limit bill at a
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (zero_le_one.trans ge)] at a
  simp only [fee,finalOverhead,ENNReal.toReal_natCast] at a
  push_cast at a
  exact a.trans (absorb (Nat.cast_nonneg _) ge)

theorem eventual (all : Total B) (growth : Growth B c) (nn : 0≤c) (p : ℕ)
    {δ : ℝ} (pos : 0<δ) :
    ∀ᶠ N : ℕ in atTop,mean B p N ≤ exp ((c+δ)*H N) := by
  filter_upwards [uniform all growth nn (half_pos pos),
    LateInternalOverhead.polynomial _ 100 (half_pos pos) (by norm_num) 2,
    timeTop.eventually_ge_atTop 0,eventually_gt_atTop (1:ℕ)] with N h a t large
  have ge := one_le_exp (show 0 ≤ (c+δ/2)*H N by positivity)
  apply (mean_le h large ge p).trans
  apply (mul_le_mul_of_nonneg_right a (zero_le_one.trans ge)).trans
  rw [←exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem limsup_H (all : Total B) (growth : Growth B c) (nn : 0≤c) (p : ℕ) :
    limsup (fun N : ℕ => log (mean B p N)/H N) atTop ≤ c := by
  have co : atTop.IsCoboundedUnder (·≤·) (fun N : ℕ => log (mean B p N)/H N) := by
    apply isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ) (x:=(0:ℝ))
    filter_upwards [timeTop.eventually_ge_atTop 0,eventually_gt_atTop (1:ℕ)] with N t large
    exact div_nonneg (log_nonneg (all.complete large p).2.2.1) t
  apply le_of_forall_pos_le_add
  intro δ pos
  apply Filter.limsup_le_of_le co
  filter_upwards [eventual all growth nn p pos,timeTop.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℕ)] with N bound t large
  have a := log_le_log (zero_lt_one.trans_le (all.complete large p).2.2.1) bound
  rw [log_exp] at a
  exact (div_le_iff₀ t).mpr a

theorem limsup_printed (all : Total B) (growth : Growth B c) (nn : 0≤c) (p : ℕ) :
    limsup (fun N : ℕ =>
      log (mean B p N) / ((log (N:ℝ))^(1/3:ℝ)*(log (log (N:ℝ)))^(2/3:ℝ))) atTop ≤ c :=
  BitZDenominator.printed (f:=fun N => log (mean B p N)) (limsup_H all growth nn p)

end BitTape.DFS
#print axioms BitTape.DFS.limsup_printed
