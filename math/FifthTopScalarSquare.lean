module

public import FifthTopProxyTypical
public import FifthOwnGlobalMoment
public import OriginalFiniteCoefficientLaw
import all FifthOwnGlobalMoment
import all FifthOwnProxyLaw

@[expose] public section

/-! Astra 6.2. The relative proxy square on the original common
top-window coefficient tape, including its exhausted addresses. -/
noncomputable section
namespace FifthTopScalarSquare

open Filter Finset Real FiniteExpectation OriginalFiniteCoefficientLaw
open FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthOwnFieldCount FifthSourcePairCase
open IntegerInputScales FifthOwnSeparated
open private scales compareCut from FifthOwnProxyLaw
open private polynomialPrice from FifthOwnGlobalMoment
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3600000

theorem square {Ω ι : Type*} (P : Law Ω) (S : Finset ι)
    (d : ι→ℝ) (U B : ι→Ω→ℝ) (η K δ : ℝ)
    (d0 : ∀v∈S,0≤d v)
    (bn : ∀v∈S,∀x,0≤B v x ∧ B v x≤1)
    (rare : ∀v∈S,P.mean (B v)≤δ)
    (control : ∀v∈S,∀x,|U v x-d v|≤η*d v+K*d v*B v x) :
    let ref := ∑v∈S,d v
    P.mean (fun x=>((∑v∈S,U v x)-ref)^2)≤(2*η^2+2*K^2*δ)*ref^2 := by
  intro ref
  let bad := fun x=>∑v∈S,d v*B v x
  have rf : 0≤ref := sum_nonneg d0
  have b0 (x) : 0≤bad x:=sum_nonneg (fun v hv=>mul_nonneg (d0 v hv) (bn v hv x).1)
  have b1 (x) : bad x≤ref:=sum_le_sum (fun v hv=>mul_le_of_le_one_right (d0 v hv) (bn v hv x).2)
  have mb : P.mean bad≤δ*ref := by
    simp only [bad,Law.mean_sum,Law.mean_scale,ref,mul_sum]
    exact sum_le_sum (fun v hv=>(mul_le_mul_of_nonneg_left (rare v hv) (d0 v hv)).trans_eq (by ring))
  have point (x) : |(∑v∈S,U v x)-ref|≤η*ref+K*bad x := by
    dsimp only [ref,bad]
    rw [←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v hv
    simpa only [mul_assoc] using control v hv x
  have polys (x) : ((∑v∈S,U v x)-ref)^2≤2*(η*ref)^2+(2*K^2*ref)*bad x := by
    have first := pow_le_pow_left₀ (abs_nonneg _) (point x) 2
    rw [sq_abs] at first
    have a := sq_nonneg (η*ref-K*bad x)
    have m := mul_le_mul_of_nonneg_left (b1 x) (b0 x)
    have mb := mul_le_mul_of_nonneg_left m (sq_nonneg K)
    nlinarith only [first,a,mb, b0 x,rf]
  have h := P.mono (fun x _=>polys x)
  rw [P.mean_add,P.mean_const,P.mean_scale] at h
  apply h.trans
  calc _ ≤ 2*(η*ref)^2+(2*K^2*ref)*(δ*ref) :=
          add_le_add_right (mul_le_mul_of_nonneg_left mb (by positivity)) _
       _ = _ := by ring

theorem ownTypical (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (n Q r P p y : ℕ),n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      ∀ (f : FieldIncidences.Form (n+2)) v,v∈ownPoints y M V p Q r →
      ∀a,¬pointBad N n Q r f v a →
        |pointProxy N n Q r 1 f v a-density N n Q r v|≤ε*density N n Q r v := by
  filter_upwards [FifthTopProxyTypical.point rh 1 ε zero_lt_one ep,scales 1 zero_lt_one] with N typical costs
  intro n Q r P p y degree M V hQ hr hp f v hv a good
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  let X := ownRadius N n Q r v
  let z := FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) v
  with_reducible
    have pool := @ownMem y M V P p Q r hp v hv
    obtain ⟨_,ab,_,_,vd,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr v pool
    have cap := (@pointSteps 1 y M V P Q r 0 v pool).2.2
    have pos := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v pool
  have bp : 0<v.2 := (Nat.zero_le _).trans_lt ab
  have br : 0<(v.2:ℝ) := Nat.cast_pos.mpr bp
  have b1 : v.2≤V := denominatorLe vd
  have b2 : (V:ℝ)/2≤v.2 := by
    have lo := (denominatorData vd).2.1
    have b2 : (V:ℝ)≤2*(v.2:ℝ) := by exact_mod_cast (show V≤2*v.2 by omega)
    linarith only [b2]
  have h0 : 0<h := Int.natAbs_pos.mpr pos.ne'
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) br.le
  have t1 : t≤1 := (div_le_one br).mpr (Nat.cast_le.mpr ab.le)
  have qCap : 1≤2*childY N*(parentV N)^2 := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have width : ShortScorePhysicalWidth.outer N 1 h v.2 t=X := by
    dsimp only [X,ShortScorePhysicalWidth.outer,ownRadius]
    rw [←degree]
    simp only [h,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr pos : 0<(FifthSourceUnit.step Q r v:ℝ)),
      Nat.cast_one,div_one,show n+2-1=n+1 by omega,t,FifthRadialDensity.outerWidth]
    ring
  have X0 : 0≤X := by rw [←width];unfold ShortScorePhysicalWidth.outer;positivity
  have rad := compareCut X0 costs.2.2.2.2.2.1
  have bnd := typical 1 h v.2 t (by decide) qCap h0 b2 b1 t0 t1 cap
  rw [width] at bnd
  change ¬(_ ∨ _ ∨ _) at good
  push_neg at good
  obtain ⟨score,low,up⟩:=good
  have az : (z.natAbs:ℝ)=|(z:ℝ)| := by simp only [Nat.cast_natAbs,Int.cast_abs]
  exact bnd z.natAbs score (rad.trans_lt (az.symm ▸ low)) (az.symm ▸ low) (az.symm ▸ up)

private theorem rangeError {u d L η : ℝ} (d0 : 0≤d) (L0 : 0≤L) (e0 : 0≤η)
    (u0 : 0≤u) (u1 : u≤L*d) : |u-d|≤η*d+(L+1)*d := by
  have e := mul_nonneg e0 d0
  have p := mul_nonneg L0 d0
  rw [abs_le]
  constructor <;> nlinarith only [d0,u0,u1,e,p]

private theorem completedControl {k : ℕ} (u : (Fin k→ℤ)→ℝ) (bad : (Fin k→ℤ)→Prop)
    (d L η : ℝ) (d0 : 0≤d) (L0 : 0≤L) (η0 : 0≤η)
    (bound : ∀a,0≤u a ∧ u a≤L*d) (near : ∀a,¬bad a → |u a-d|≤η*d)
    (xs : List (Option ℤ)) :
    let a := PhysicalFiniteSampler.decode k xs
    let B := if xs=VectorCoefficientLaw.listed a then (if bad a then (1:ℝ) else 0) else 1
    |DyadicSearchLaw.completed u xs-d|≤η*d+(L+1)*d*B := by
  intro a B
  by_cases ok : xs=VectorCoefficientLaw.listed a
  · have h : DyadicSearchLaw.completed u xs=u a := if_pos ok
    rw [h,show B=(if bad a then (1:ℝ) else 0) from if_pos ok]
    by_cases t : bad a
    · simpa only [if_pos t,mul_one] using rangeError d0 L0 η0 (bound a).1 (bound a).2
    · simpa only [if_neg t,mul_zero,add_zero] using near a t
  · have h : DyadicSearchLaw.completed u xs=0 := if_neg ok
    rw [h,show B=1 from if_neg ok,mul_one]
    exact rangeError d0 L0 η0 le_rfl (mul_nonneg L0 d0)


theorem ownL2 (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (n Q r P p y : ℕ) (c e : ℕ→ℤ), n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N →
      (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      let S := ownPoints y M V p Q r
      let m := referenceMass N n Q r S
      DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (fun xs=>(DyadicSearchLaw.completed (FifthOwnFieldCount.proxy N n Q r 1 f S) xs-m)^2)≤ε*m^2 := by
  let η := min 1 (ε/8)
  have η0 : 0<η := lt_min (by norm_num) (by positivity)
  have η1 : η≤1 := min_le_left _ _
  have ηε : η≤ε/8 := min_le_right _ _
  let rd := fun N=>ShortDescent.rate N
  have rate : Tendsto rd atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  have expRate : Tendsto (fun N=>exp (-(68*rd N))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<68) rate))
  filter_upwards [ownTypical rh η η0,ownScalar rh 1 zero_lt_one,FifthOwnSeparated.coefficientPrices,
    polynomialPrice,IntegerInputScales.geometry, expRate.eventually (gt_mem_nhds (by positivity : (0:ℝ)<ε/4))]
    with N typical control sizes prices geom small
  intro n Q r P p y c e degree M V hQ hr hp anchor digits bits f S m
  let L := proxyCap N 1
  let δ := exp (-(70*rd N))
  let σ := ShortScorePhysicalWidth.sigma N
  let jp : 0<N.size := (by decide : 0<64).trans_le sizes.1
  let sp : 0<σ := sizes.2.2.1
  let C := vectors σ N.size sp jp (n+2)
  let d := density N n Q r
  let E := pointBad N n Q r f
  let U := fun v => DyadicSearchLaw.completed (pointProxy N n Q r 1 f v)
  let B := fun v (xs : List (Option ℤ))=>
    if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
      then (if E v (PhysicalFiniteSampler.decode (n+2) xs) then (1:ℝ) else 0) else 1
  have L0 : 0≤L := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have scalar (v : ℕ×ℕ) (hv : v∈S) : 0<d v ∧
      (∀a : Fin (n+2)→ℤ,0≤pointProxy N n Q r 1 f v a ∧ pointProxy N n Q r 1 f v a≤L*d v) ∧
      probabilityWithExhaustion σ N.size (n+2) (E v)≤δ := by
    with_reducible exact ⟨(control n Q r P p y c e degree hQ hr hp anchor digits bits v hv).1,
      (control n Q r P p y c e degree hQ hr hp anchor digits bits v hv).2.1,
      (control n Q r P p y c e degree hQ hr hp anchor digits bits v hv).2.2.2⟩
  have prox (v : ℕ×ℕ) (hv : v∈S) (a : Fin (n+2)→ℤ) (ha : ¬E v a) :
      |pointProxy N n Q r 1 f v a-d v|≤η*d v := by
    with_reducible exact typical n Q r P p y degree hQ hr hp f v hv a ha
  have d0 : ∀v∈S,0≤d v := fun v hv=>(scalar v hv).1.le
  have bn : ∀v∈S,∀xs,0≤B v xs ∧ B v xs≤1 := by
    intro v _ xs
    dsimp only [B]
    split <;> first | (split <;> norm_num) | norm_num
  have rare : ∀v∈S,C.mean (B v)≤δ := by
    intro v hv
    rw [OriginalFiniteCoefficientLaw.original]
    exact (scalar v hv).2.2
  have pt : ∀v∈S,∀xs,|U v xs-d v|≤η*d v+(L+1)*d v*B v xs := by
    intro v hv xs
    with_reducible
      exact completedControl (pointProxy N n Q r 1 f v) (E v) (d v) L η
        (d0 v hv) L0 η0.le (scalar v hv).2.1 (prox v hv) xs
  have sums (xs : List (Option ℤ)) :
      (∑v∈S,U v xs)=DyadicSearchLaw.completed (FifthOwnFieldCount.proxy N n Q r 1 f S) xs := by
    by_cases hit : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
    · simp only [U,DyadicSearchLaw.completed,if_pos hit,FifthOwnFieldCount.proxy]
    · simp only [U,DyadicSearchLaw.completed,if_neg hit,sum_const_zero]
  have b := square C S d U B η (L+1) δ d0 bn rare pt
  change _ ≤ (2*η^2+2*(L+1)^2*δ)*m^2 at b
  simp_rw [sums] at b
  rw [OriginalFiniteCoefficientLaw.original] at b
  have kk : (L+1)^2*δ≤exp (-(68*rd N)) := by
    have cap : L+1≤exp (rd N) := prices.2
    have rr := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [L0] : 0≤L+1) cap 2)
      (exp_pos (-(70*rd N))).le
    refine rr.trans_eq ?_
    rw [sq,←exp_add,←exp_add]
    congr 1
    ring
  have aa : η^2≤η := by rw [sq]; exact mul_le_of_le_one_left η0.le η1
  have fee : 2*η^2+2*(L+1)^2*δ≤ε := by
    change exp (-(68*rd N))<ε/4 at small
    linarith only [kk,aa,ηε,small,ep]
  exact b.trans (mul_le_mul_of_nonneg_right fee (sq_nonneg _))

end FifthTopScalarSquare
#print axioms FifthTopScalarSquare.square
#print axioms FifthTopScalarSquare.ownTypical
#print axioms FifthTopScalarSquare.ownL2
