module

public import FifthChildAlgebra
public import FifthChildRootLaw
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! Astra 6.2. The routing cutoff and the live small-prime range at the
actual first fifth-window descent. -/
noncomputable section
namespace FifthChildSchedule
open Filter Real IntegerInputScales FifthWindowCase FifthChildAlgebra
open scoped Topology Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def algebraicBase (N : ℕ) := 2^baseBits N

theorem liveRange : ∀ᶠ N : ℕ in atTop,
    2*algebraicBase N<cutoff N ∧ FifthOwnRationalPopulation.rationalCutoff N<cutoff N ∧
      2*cutoff N<childV N ∧ 2*childV N≤childY N ∧ childV N≤3*ShortScorePhysicalWidth.fieldM N/4 := by
  have timeRange := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [actualRanges,FifthOwnRationalPopulation.mainRanges,FifthChildRationalPopulation.childExponent,
    timeRange,geometry,grows.eventually_ge_atTop 100000, eventually_gt_atTop (0:ℕ)] with N range main child tRange geo spread np
  let a := slopeScale N
  let T := (timeBits N:ℝ)*log 2
  let B := (baseBits N:ℝ)*log 2
  let E := firstLog N
  let F := secondLog N
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l2u : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have HB : 100000*H N≤W N := mul_le_mul_of_nonneg_right (show (100000:ℝ)≤a from spread) (zero_le_one.trans H1)
  have hP := zero_lt_one.trans_le H1
  have tp : 0<timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
    (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have T0 : 0≤T := mul_nonneg (Nat.cast_nonneg _) l2.le
  have TU : T≤H N := by
    have a : T/H N<1 := by simpa only [T,timeBits,Nat.cast_mul,mainDegree] using tRange
    simpa only [one_mul] using ((div_lt_iff₀ hP).mp a).le
  have BU : B≤3*H N := by
    have a := mul_le_mul_of_nonneg_right (ShortDescent.baseRange N tp).2 l2.le
    have b : B≤3*T := by dsimp only [B,T] at *; nlinarith only [a]
    linarith only [b,TU]
  have E0 : 0≤E := by have b := range.firstLow;change W N/16≤E at b;linarith only [b,HB,H1]
  let u := ((5001/10000:ℝ)*firstBits N+(5099/10000:ℝ)*baseBits N+
    FifthWindowCase.interior*timeBits N)/(61/50)
  have u0 : 0≤u := by
    dsimp only [u]
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      (mul_nonneg (by norm_num [FifthWindowCase.interior]) (Nat.cast_nonneg _))) (by norm_num)
  have shift : u*log 2=((5001/10000:ℝ)*E+(5099/10000:ℝ)*B+FifthWindowCase.interior*T)/(61/50) := by
    dsimp only [u,E,firstLog,B,T];ring
  have upper : (⌈u⌉₊:ℝ)*log 2≤u*log 2+log 2 := by
    have p := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one u0).le l2.le
    linarith only [p,add_mul u 1 (log 2),one_mul (log 2)]
  have I3 : FifthWindowCase.interior≤3 := by norm_num [FifthWindowCase.interior]
  have Icost := mul_le_mul_of_nonneg_right I3 T0
  have Fupper : F≤(21/50:ℝ)*E+6*H N := by
    have eq : F=max B ((⌈u⌉₊:ℝ)*log 2) := by
      dsimp only [F,secondLog,secondBits,ShortDescent.proposed,B,u]
      rw [Nat.cast_max,max_mul_of_nonneg _ _ l2.le]
    rw [eq]
    apply max_le
    · linarith only [E0,BU,H1]
    · linarith only [upper,shift,Icost,TU,BU,l2u,E0,H1]
  have vp : 0<(childV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have cp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ap : 0<(algebraicBase N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rp : 0<(FifthOwnRationalPopulation.rationalCutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have y1 : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have e1 : log (childY N:ℝ)=E := by simp [E,firstLog,childY,log_pow]
  have e2 : log (cutoff N:ℝ)=F := cutoffLog N
  have ab : log (algebraicBase N:ℝ)=B := by simp [algebraicBase,B,log_pow]
  have width := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (widthMargin (firstBits N) (baseBits N)) :
      ((5001*firstBits N:ℕ):ℝ)≤(10000*boxBits (firstBits N) (baseBits N):ℕ)) l2.le
  push_cast at width
  have widthLower : (5001/10000:ℝ)*E≤log (childV N:ℝ) := by
    rw [show log (childV N:ℝ)=(boxBits (firstBits N) (baseBits N):ℝ)*log 2 by simp [childV,log_pow]]
    dsimp only [E,firstLog]
    nlinarith only [width]
  have EF := range.firstLow
  change W N/16≤E at EF
  have F0 := range.nextLow
  change W N/64≤F at F0
  have lessBase : log (2*(algebraicBase N:ℝ))<log (cutoff N:ℝ) := by
    rw [log_mul (by norm_num) ap.ne',ab,e2]
    linarith only [BU,F0,HB,H1,l2u]
  have lessRational : log (FifthOwnRationalPopulation.rationalCutoff N:ℝ)<log (cutoff N:ℝ) := by
    have cap := main.2.2.2.2.2.2.2
    change log (FifthOwnRationalPopulation.rationalCutoff N:ℝ)≤1100*H N at cap
    rw [e2]
    linarith only [cap,F0,HB,H1]
  have lessWidth : log (2*(cutoff N:ℝ))<log (childV N:ℝ) := by
    rw [log_mul (by norm_num) cp.ne',e2]
    linarith only [widthLower,Fupper,EF,HB,H1,l2u]
  have widthChild : log (2*(childV N:ℝ))≤log (childY N:ℝ) := by
    rw [log_mul (by norm_num) vp.ne',e1]
    have upper := child.2.2.2
    rw [e1] at upper
    linarith only [upper,EF,HB,H1,l2u]
  have Mlog : W N≤log (ShortScorePhysicalWidth.fieldM N:ℝ) := main.2.2.2.2.1
  have Mp : 0<(ShortScorePhysicalWidth.fieldM N:ℝ) := by
    have w : 0<W N := by linarith only [HB,H1]
    by_contra! h
    have z := le_antisymm h (Nat.cast_nonneg _)
    rw [z,log_zero] at Mlog
    exact (not_le.mpr w) Mlog
  have fieldSize : 2*childV N≤ShortScorePhysicalWidth.fieldM N := by
    have cap := log_le_log vp (Nat.cast_le.mpr range.widthHigh)
    have parent : log (parentV N:ℝ)≤(9/20:ℝ)*W N := main.2.2.2.1
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply (log_le_log_iff (mul_pos (by norm_num) vp) Mp).mp
    rw [log_mul (by norm_num) vp.ne']
    linarith only [cap,parent,Mlog,HB,H1,l2u]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast (log_lt_log_iff (mul_pos (by norm_num) ap) cp).mp lessBase
  · exact_mod_cast (log_lt_log_iff rp cp).mp lessRational
  · exact_mod_cast (log_lt_log_iff (mul_pos (by norm_num) cp) vp).mp lessWidth
  · exact_mod_cast (log_le_log_iff (mul_pos (by norm_num) vp) y1).mp widthChild
  · omega

/-- The old denominator-strip hypothesis misses a genuinely active prime. -/
theorem activeBelowWidth : ∀ᶠ N : ℕ in atTop,∃q : ℕ,q.Prime ∧
    algebraicBase N<q ∧ cutoff N<q ∧ q<childV N ∧ q≤childY N := by
  filter_upwards [liveRange] with N h
  obtain ⟨p,prime,lower,upper⟩ := Nat.bertrand (cutoff N) (Nat.pow_pos (by decide : 0<2)).ne'
  have left : algebraicBase N<cutoff N := (Nat.le_mul_of_pos_left _ (by decide)).trans_lt h.1
  have right := upper.trans_lt h.2.2.1
  have top := (Nat.le_mul_of_pos_left (childV N) (by decide)).trans h.2.2.2.1
  exact ⟨p,prime,left.trans lower,lower,right,right.le.trans top⟩

/-- The pass-through keeps the numerical requirement and the same
admissible next-level label, evaluated on the very same coefficient draw. -/
def good (N q : ℕ) {F : Type*} (numerical : ℕ→F→Prop)
    (active next : ZMod q→F→Prop) (s : ZMod q) (f : F) : Prop :=
  numerical q f ∧ if q≤cutoff N then next s f else active s f

theorem passThrough {N q : ℕ} {F : Type*} (hq : q≤cutoff N) (numerical : ℕ→F→Prop)
    (active next : ZMod q→F→Prop) (s : ZMod q) (f : F) :
    good N q numerical active next s f ↔ numerical q f ∧ next s f := by
  simp only [good,if_pos hq]

theorem passThroughRoot {N q : ℕ} {F : Type*} (hq : q≤cutoff N) (numerical : ℕ→F→Prop)
    (active next root : ZMod q→F→Prop) (s : ZMod q) (f : F) :
    (root s f ∧ ¬good N q numerical active next s f) ↔ (root s f ∧ ¬(numerical q f ∧ next s f)) := by
  rw [passThrough hq]

theorem passThroughMass {N q n Q r : ℕ} (hq : q≤cutoff N)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (numerical : ℕ→(Fin (n+2)→ℤ)→Prop)
    (active next : ZMod q→(Fin (n+2)→ℤ)→Prop) :
    FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => if ¬good N q numerical active next s a then 1 else 0)=
    FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => if ¬(numerical q a ∧ next s a) then 1 else 0) := by
  apply congrArg (FifthChildRootLaw.conditionalMean N n Q r q f s)
  funext a
  rw [passThrough hq]
  by_cases h : ¬(numerical q a ∧ next s a)
  · simp only [if_pos h]
  · simp only [if_neg h]

end FifthChildSchedule
