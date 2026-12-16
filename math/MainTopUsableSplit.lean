module

public import UsableSplitSourceBand

@[expose] public section

/-! Astra 6.2. Actual complete source octaves and the private discriminant. -/
noncomputable section
namespace MainTopUsableSplit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization MainRoutedSchedule FifthIncomingAllPrimes FifthOwnRationalPopulation
open MainRoutedRational (lowEdge)
open MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open FifthCleanOctaves (onField fieldMono)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

theorem minEdge {N s : ℕ} {j : Fin 5} (geom : BandBounds N j s) : 2^baseBits N≤lowEdge s := by
  apply le_trans _ geom.routeLow.le
  unfold childCeiling
  apply Nat.pow_le_pow_right (by decide)
  exact le_max_left _ _

theorem moduli : ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s →
    log ((4*(3*N):ℕ):ℝ)≤(lowEdge s:ℝ)^(1/10:ℝ) := by
  filter_upwards [actualBands,baseLog,geometry,Dtop.eventually_ge_atTop 16,
    Dtop.eventually (TiltedLimits.logBudget 100 (by norm_num : (0:ℝ)<1/3)),
    eventually_gt_atTop (0:ℕ)] with N g lower geo big logs N0
  intro j s band
  let d:=D N
  let P:=lowEdge s
  have dp : 0<d := zero_lt_one.trans_le geo.1
  have npos : 0<(N:ℝ) := Nat.cast_pos.mpr N0
  have pp : 0<(P:ℝ) := by dsimp [P,lowEdge];positivity
  have lp := log_le_log (by positivity : 0<((2^baseBits N:ℕ):ℝ)) (Nat.cast_le.mpr (minEdge (g j s band)))
  have mult := le_mul_of_one_le_right (rpow_nonneg dp.le (1/3:ℝ)) geo.2.1
  change d^(1/3:ℝ)≤H N at mult
  have expbound := exp_le_exp.mpr (show log d*(3:ℝ)≤log (P:ℝ)*(1/10) by linarith only [lp,lower,logs,mult,log_nonneg geo.1])
  rw [←rpow_def_of_pos dp,←rpow_def_of_pos pp] at expbound
  have pow3 : d^(3:ℝ)=d^3 := by norm_cast
  rw [pow3] at expbound
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have sq := mul_le_mul_of_nonneg_left geo.2.2.2.2 dp.le
  have c : log (12:ℝ)≤12 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  have scaled := mul_nonneg (show 0≤d-2 by linarith only [big]) (show 0≤d^2-12 by nlinarith only [big,sq_nonneg (d-16)])
  have last : log (12:ℝ)+log (N:ℝ)≤d^3 := by nlinarith only [scaled,c,logN,sq,big,sq_nonneg (d-16)]
  rw [show 4*(3*N)=12*N by omega,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) npos.ne']
  exact last.trans expbound

theorem allBands (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → Odd N →
    ∀bad : ℕ→Prop,(((sourcePrimes (lowEdge s)).filter bad).card:ℝ)≤((sourcePrimes (lowEdge s)).card:ℝ)/4 →
    (lowEdge s:ℝ)/(16*log (2*(lowEdge s:ℝ)))≤(UsableSplitSourceBand.usable (3*N) (lowEdge s) bad).card := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (UsableSplitSourceBand.positiveSupply rh grh)
  filter_upwards [moduli,actualBands,FifthNumericalDebit.bitsTop.eventually_ge_atTop a,eventually_gt_atTop (0:ℕ)] with N moduli bounds large np
  intro j s band odd bad few
  have ap : a≤lowEdge s := (large.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := _)))).trans (minEdge (bounds j s band))
  letI : NeZero (3*N) := ⟨(Nat.mul_pos (by decide) np).ne'⟩
  exact ha _ ap (3*N) ((by decide : Odd 3).mul odd) (moduli j s band) bad few

def shortfall (bad : Mask) (N n Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  ∃(j : Fin 5) (s : ℕ),route j=0 ∧ Bands N j s ∧
    ((UsableSplitSourceBand.usable (3*N) (lowEdge s) (fun p=>MainTopRecursiveClean.fails bad N n p Q r f xs)).card:ℝ)<
      (lowEdge s:ℝ)/(16*log (2*(lowEdge s:ℝ)))

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,(deg : n+2=mainDegree N) → Odd N →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A := asInternal deg monic irr fd base
      let bad := failedTree A N.size.size (firstBits N)
      onField (originalSampler N large sp) N n (fun Q r xs=>if shortfall bad N n Q r base.form xs then 1 else 0)≤1/16 := by
  filter_upwards [allBands rh grh,MainTopRecursiveSupply.simultaneous rh grh,MainRoutedTopNormalization.bandTags] with N prime field tags
  intro n deg odd rough F monic irr fd base large sp A bad
  apply le_trans _ (field n deg rough F monic irr fd base large sp)
  apply fieldMono
  intro Q _ r _ xs
  change (if shortfall bad N n Q r base.form xs then (1:ℝ) else 0) ≤
    if MainTopRecursiveSupply.scarce bad N n Q r base.form xs then 1 else 0
  by_cases z : shortfall bad N n Q r base.form xs
  · obtain ⟨j,s,route0,band,tooFew⟩ := z
    let P := lowEdge s
    have pp : 0<((sourcePrimes P).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (tags j s band).1)
    have scarce : MainTopRecursiveSupply.scarce bad N n Q r base.form xs := by
      refine ⟨j,s,route0,band,?_⟩
      by_contra! enough
      unfold MainTopRecursiveClean.fraction at enough
      have cap := (div_le_iff₀ pp).mp enough
      exact (not_lt_of_ge (prime j s band odd _ (by linarith only [cap]))) tooFew
    simp only [if_pos scarce];split <;> norm_num
  · simp only [if_neg z];split <;> norm_num

end MainTopUsableSplit
#print axioms MainTopUsableSplit.simultaneous
