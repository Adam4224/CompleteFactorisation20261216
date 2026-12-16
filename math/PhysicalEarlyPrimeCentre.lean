module

public import PhysicalEarlyReferenceEnergy
public import PhysicalEarlyScalarSpan
public import PhysicalFieldReferenceError
public import PhysicalSourceRationalCentre
public import MainEarlyOriginalGlobal
import all FifthOwnFieldCount

@[expose] public section

/-! Astra 6.2. Original-law square error from a single deterministic normalization at each of the first three tagged sources. -/
noncomputable section
namespace PhysicalEarlyPrimeCentre
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainRoutedSchedule
open OriginalMainLocalCount FifthOwnRationalPopulation
open private originalAdd originalConst from FifthOwnFieldCount
open scoped Classical Topology BigOperators
set_option maxHeartbeats 7200000
set_option maxRecDepth 16000

def debit (N : ℕ) : ℝ :=
  let θ:=(D N)^(-(1/4:ℝ))
  let C:=MainRoutedOwnCenter.cap N
  let η:=MainRoutedOwnTail.price N
  4*θ^2+4*(C+1)*η+7*η

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (h : ℝ) (hp : 0<h) (hu : h≤1) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (j : Fin 5) (p : ℕ),n+2=mainDegree N → j.val<3 → Tagged N j p →
    MainPrivateGenusLimit.Rough N → ∀ A : BaseFamily N n,
    let M:=fieldHeight N
    let σ:=ShortScorePhysicalWidth.sigma N
    let m:=reference (rationalCutoff N) M (sourceWidth N j) p
    let c:=MainRoutedEarlyNormalization.density N j 1
    let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs).card:ℝ)
    let b:=PhysicalSourceRationalCentre.scale M
    0<m*c ∧ originalMean M (fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>(Z Q r xs/(m*c)-b Q)^2))≤
      10*(12*debit N+3*h^2)+3*exp (-workScale N/12000)+6*exp (-H N) := by
  filter_upwards [PhysicalSourceRationalCentre.original rh 1 zero_lt_one,PhysicalEarlyReferenceEnergy.onGood rh grh,
    PhysicalEarlyScalarSpan.scalarAt rh (1+h) (by linarith only [hp]),MainSourceRareRational.original rh 4,
    MainRoutedEarlyNormalization.densityRatio rh,FifthOwnSeparated.coefficientPrices,
    timeTop.eventually_ge_atTop 1,geometry]
    with N rat raw scalar rare dens coeff hp1 geo
  intro n j p dn early tag rough A M σ m c Z b
  let C:=fun Q r=>((MainRoutedRaw.rationalPoints N j p Q r).card:ℝ)
  let S:=fun Q r=>∑v∈MainRoutedRaw.rationalPoints N j p Q r,MainRoutedOwnNative.density N j Q r v
  let Bf:=bad (ShortDescent.angleBins N) (rationalCutoff N) M (sourceWidth N j) p
  let g:=debit N
  let P:=OriginalFiniteCoefficientLaw.vectors σ N.size coeff.2.2.1 ((by decide : 0<64).trans_le coeff.1) (n+2)
  let F:=fun Q r=>P.mean (fun xs=>(Z Q r xs/(m*c)-b Q)^2)
  have refs:=rat j p tag
  have base:=rare j p tag
  have mp : 0<m:=refs.1
  obtain ⟨s,band,_⟩:=tag.2
  have floor:= (dens j s 1 early band (by decide) (Nat.pow_pos (by decide))).1
  have cp : 0<c := (exp_pos _).trans_le floor
  have gp : 0≤g:=by
    dsimp only [g,debit,MainRoutedOwnCenter.cap,MainRoutedOwnTail.price]
    have dz : 0≤D N:=zero_le_one.trans geo.1
    positivity
  let a:=(12*g+3*h^2)/m^2
  let k:=2/(m*c)^2
  have an : 0≤a:=by dsimp only [a];positivity
  have kn : 0≤k:=by dsimp only [k];positivity
  have atSite (Q) (hQ : Q∈fieldPrimes M) (r) (hr : r∈offsets M) :
      F Q r≤a*(C Q r)^2+3*(C Q r/m-b Q)^2+
        (k*(if Bf Q r then (C Q r)^2 else 0)+4*(if Bf Q r then 1 else 0)):=by
    have edge:=refs.2.1 Q hQ
    have zeta : 0≤a*(C Q r)^2+3*(C Q r/m-b Q)^2:=add_nonneg (mul_nonneg an (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
    by_cases badQR : Bf Q r
    · rw [if_pos badQR,if_pos badQR,mul_one]
      have range (xs) : 0≤Z Q r xs ∧ Z Q r xs≤C Q r:=⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card
        (MainRoutedRaw.ordinarySubset _ _ _ _ _ _ _ xs))⟩
      have hit:=PhysicalFieldReferenceError.bad P (Z Q r) (C Q r) c m (b Q) cp mp (zero_le_one.trans edge.1) edge.2 range
      change F Q r≤k*(C Q r)^2+4 at hit
      linarith only [zeta,hit]
    rw [if_neg badQR,if_neg badQR,mul_zero,mul_zero,add_zero,add_zero]
    have d:=scalar j p Q r early tag hQ hr
    have localBound:= (raw n j p Q r dn early tag rough hQ hr badQR (A Q hQ r hr)).2
    have zz : P.mean (fun xs=>(Z Q r xs-S Q r)^2)≤g*(S Q r)^2:=by
      rw [OriginalFiniteCoefficientLaw.original]
      dsimp only [Z]
      rw [fieldForm_at A hQ hr]
      exact localBound
    exact PhysicalFieldReferenceError.good P (Z Q r) (S Q r) (C Q r) c m (b Q) h g
      (Nat.cast_nonneg _) cp mp hp.le hu gp d.1 d.2 zz
  have joined:=originalMono M F _ atSite
  rw [originalAdd,originalAdd,originalAdd,originalScale,originalScale,originalScale,originalScale] at joined
  have whole:=mul_le_mul_of_nonneg_left base.2.2.2 an
  have rational:=mul_le_mul_of_nonneg_left refs.2.2.1 (by norm_num : (0:ℝ)≤3)
  have expBad:=mul_le_mul_of_nonneg_left base.2.2.1 kn
  have prBad:=mul_le_mul_of_nonneg_left base.2.1 (by norm_num : (0:ℝ)≤4)
  have mEq : a*(10*m^2)=10*(12*g+3*h^2):=by dsimp only [a];field_simp [mp.ne'] <;> ring
  rw [mEq] at whole
  have expPay : k*(exp (-(4*H N))*m^2)≤2*exp (-H N):=by
    have sq:=pow_le_pow_left₀ (exp_pos _).le floor 2
    have e: exp (-(4*H N))≤exp (-H N)*c^2:=by
      apply (le_trans _ (mul_le_mul_of_nonneg_left sq (exp_pos _).le))
      rw [←exp_nat_mul,←exp_add,exp_le_exp]
      push_cast;linarith only [hp1]
    have aa:exp (-(4*H N))/c^2≤exp (-H N):=(div_le_iff₀ (sq_pos_of_pos cp)).mpr e
    have id : k*(exp (-(4*H N))*m^2)=2*(exp (-(4*H N))/c^2):=by
      dsimp only [k];field_simp [cp.ne',mp.ne'] <;> ring
    rw [id];exact mul_le_mul_of_nonneg_left aa (by norm_num)
  have weak : exp (-(4*H N))≤exp (-H N):=exp_le_exp.mpr (by linarith only [hp1])
  have extra:=expBad.trans expPay
  have pr:=prBad.trans (mul_le_mul_of_nonneg_left weak (by norm_num))
  have final:=joined.trans (add_le_add (add_le_add whole rational) (add_le_add extra pr))
  have equal (Q r) : DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>(Z Q r xs/(m*c)-b Q)^2)=F Q r:=(OriginalFiniteCoefficientLaw.original _ _ _ _ _ _).symm
  simp_rw [equal]
  refine ⟨mul_pos mp cp,final.trans_eq ?_⟩
  dsimp only [g];ring

end PhysicalEarlyPrimeCentre
#print axioms PhysicalEarlyPrimeCentre.original
