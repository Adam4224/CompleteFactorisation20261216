module

public import MainInternalQuotaDensity
public import MainInternalSearchRanks
public import MainOrdinaryRealizedMean

@[expose] public section

/-! Astra 6.2. The exact ordinary reference sum over every physical internal main box. -/
noncomputable section
namespace MainInternalAlgebraicOdds
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

open MainInternalPointReference (density)
open OriginalMainRootedResidual OriginalMainLocalCount

theorem point (rh : RiemannHypothesis) (η : ℝ) (ep : 0<η) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,∀θ : ℝ,
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,
    ∀v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    exp (-((83/100:ℝ)*θ/3+η)*H N)≤density N e q Q r θ v := by
  filter_upwards [retained rh 0 le_rfl,MainInternalQuotaDensity.density rh η ep,MainInternalQuotaEndpoint.outer,cutBounds,FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N prices dens upper cuts bits late np
  intro e q θ lo hi θp θhi ne qp qhi Q hQ r hr s v hv
  let V := internalWidth N e
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  have d : FifthChildAlgebra.PointData q (y N) (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
  have bp := (Nat.zero_le v.1).trans_lt d.below
  have br : 0<(v.2:ℝ) := Nat.cast_pos.mpr bp
  have bV := denominatorLe d.denominator
  have b2 : V≤2*v.2 := by
    have l := (denominatorData d.denominator).2.1
    exact (mul_comm v.2 2) ▸ (Nat.lt_mul_of_div_lt l (by decide)).le
  have strip : (V:ℝ)/2≤v.2 := (div_le_iff₀ (by norm_num)).mpr (by
    have a : (V:ℝ)≤2*v.2 := by exact_mod_cast b2
    linarith only [a])
  have hp : 0<h := Int.natAbs_pos.mpr (FifthChildAlgebra.stepPositive d).ne'
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) br.le
  have t1 : t≤1 := (div_le_one br).mpr (Nat.cast_le.mpr d.below.le)
  let X := ShortScorePhysicalWidth.outer N q h v.2 t
  have xp : 0<X := (FifthHighEndpoint.outerLog np qp hp bp (t:=t)).1
  have val := prices e q h v.2 θ t X lo hi θp θhi ne qp qhi hp (FifthChildAlgebra.stepBound d) strip bV t0 t1
    (by simp only [rpow_zero,mul_one];linarith only [xp]) le_rfl
  let Y := logCut N e θ
  let E := MainInternalPhysicalEndpoint.next N e θ
  let z := ⌊X⌋₊
  let u := log (z:ℝ)/Y
  have zz : 0<z := (by decide : 0<13).trans_le val.1
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr zz
  obtain ⟨yl,yh,_⟩ := cuts e θ θp ne hi
  have yp : 0<Y := by change (24/25:ℝ)*H N≤Y at yl;linarith only [yl,late]
  have min := val.2.1
  change FifthOwnRationalPopulation.rootScale N/10≤u at min
  have cal := upper e q h v.2 θ t hi θp ne qp hp (FifthChildAlgebra.stepBound d) bp bV t0 t1
  have limit : u≤(mainDegree N:ℝ)*θ := (div_le_iff₀ yp).mpr
    ((log_le_log zp (Nat.floor_le xp.le)).trans (cal.trans_eq (by ring)))
  have id : (z:ℝ)=exp (u*Y) := by dsimp only [u];rw [div_mul_cancel₀ _ yp.ne',exp_log zp]
  exact dens E z u (bits.trans (le_max_left _ _)) zz (by linarith only [min]) val.2.2.1 yl yh id θ θp.le
    (by linarith only [θhi]) limit

theorem mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀A : BaseFamily N n,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    ((childBox q (y N) (M N) (internalWidth N e) Q r s).card:ℝ)*exp (-((83/100:ℝ)*θ/3+η)*H N)≤
      MainParentChildExchange.parentMean (e:=e) θ A Q r s := by
  let α:=MainOrdinaryRealizedMean.alpha
  have αp : 0<α := MainOrdinaryRealizedMean.positive
  filter_upwards [point rh (η/2) (half_pos ep),MainOrdinaryRealizedMean.original rh grh,
      printedStep,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (-2*log α/η)] with N pts real step late
  intro n e q degree lo hi pr ql qh rough θ A Q hQ r hr s adm
  let R := childBox q (y N) (M N) (internalWidth N e) Q r s
  have geometry := step e lo hi
  have one (v : ℕ×ℕ) (hv : v∈R) : exp (-((83/100:ℝ)*θ/3+η/2)*H N)≤density N e q Q r θ v := by
    with_reducible exact pts e q θ lo hi geometry.1 geometry.2.1 geometry.2.2.1 pr.pos qh Q hQ r hr s v hv
  have lower := sum_le_sum (s:=R) one
  simp only [sum_const,nsmul_eq_mul] at lower
  have native := real n e q degree lo hi pr ql qh rough A Q hQ r hr s adm
  have factor : exp (-(η/2)*H N)≤α := by
    apply (le_log_iff_exp_le αp).mp
    have z := (div_le_iff₀ ep).mp late
    nlinarith only [z]
  have pay := mul_le_mul_of_nonneg_right factor (exp_pos (-((83/100:ℝ)*θ/3+η/2)*H N)).le
  rw [←exp_add,show -(η/2)*H N+-((83/100:ℝ)*θ/3+η/2)*H N=-((83/100:ℝ)*θ/3+η)*H N by ring] at pay
  have w := mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg R.card : (0:ℝ)≤R.card)
  have scaled := mul_le_mul_of_nonneg_left lower αp.le
  change (R.card:ℝ)*_≤_
  exact (w.trans ((mul_left_comm _ _ _).le.trans scaled)).trans native

end MainInternalAlgebraicOdds
#print axioms MainInternalAlgebraicOdds.mean
