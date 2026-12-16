module

public import FifthChildSignedPair
public import FifthOwnProxyLaw

@[expose] public section

/-! Astra 6.2. The partner-independent scalar proxy at the actual first child. -/
noncomputable section
namespace FifthChildProxy
open Filter Real Finset FifthWindowCase FifthChildAlgebra FifthChildSignedPair
open IntegerInputScales PhysicalGeometricCells
open scoped BigOperators Topology Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 1750000

def proxy (N h : ℕ) (X C : ℝ) (m : ℕ) :=
  ordinary N m-residual N h X C m

private theorem clip {p d : ℝ} (dp : 0<d) (near : |p/d-1|≤1/256) :
    min p (2*d)=p := by
  have u : p/d≤2 := by linarith only [(abs_le.mp near).2]
  exact min_eq_left ((div_le_iff₀ dp).mp u)

private theorem combine {a b : ℝ} (ha : |a-1|≤1/256) (hb : |b-1|≤1/256) :
    |a*b-1|≤1/64 := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  have ap : 0≤a := by linarith only [al]
  have bp : 0≤b := by linarith only [bl]
  have lower := mul_le_mul (show (255:ℝ)/256≤a by linarith only [al])
    (show (255:ℝ)/256≤b by linarith only [bl]) (by norm_num) ap
  have upper := mul_le_mul (show a≤(257:ℝ)/256 by linarith only [au])
    (show b≤(257:ℝ)/256 by linarith only [bu]) bp (by norm_num)
  exact abs_le.mpr ⟨by linarith only [lower],by linarith only [upper]⟩

/-- Clipping is inactive on retained scores. The reference is the
integer density at this point's outer radius. -/
theorem fitted (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (h k : ℕ) (X : ℝ) (w : SignedCellTransport.Window k)
      (f : RadialCell N h X C w) (m : ℕ),
    0≤X → m∈block X (mesh N C) f.i →
    let d := FifthChildRadial.ρ N ⌊X⌋₊
    0≤proxy N h X C m ∧ proxy N h X C m≤2*(D N)^(64*(C+2)+1)*d ∧
    (m.gcd (DeterminantExceptions.modulus (ShortScoreDenominator.z N) h)≤ShortScoreDenominator.U N 2048 →
      FifthRadialDensity.gap ⌊X⌋₊ f.toFit.x≤100*ShortScoreDenominator.R N+4 →
      |proxy N h X C m/d-1|≤1/64) := by
  filter_upwards [retainedCell C 1 Cp.le zero_lt_one,
    childAllScores rh 2048 1 (1/256) (by norm_num) zero_lt_one (by norm_num),
    FifthChildRadial.fittedDensity rh C 4 (1/256) Cp.le (by norm_num) (by norm_num),
    FifthChildSignedPair.densityAtAnchor rh C Cp.le,FifthChildSignedPair.meshPositive C Cp]
    with N cells scores density atAnchor mp
  intro h k X w f m X0 inside d
  obtain ⟨xp,_lp,hn,lo,hi,sl,su,_,_,_,_,_prd,wid⟩ := cells _ _ _ _ _ _ _
    f.qp f.hp f.kp f.qY f.strip f.box f.slope0 f.slope1 f.height f.det f.lo f.hi f.stepMin f.stepMax
  rw [←f.len] at sl su wid
  have anchor := atAnchor h k X w f
  obtain ⟨_,typical⟩ := density _ _ _ _ _ _ _ f.qp f.hp f.kp f.qY f.strip f.box f.det
    f.slope0 f.slope1 f.height f.lo f.hi f.stepMin f.stepMax
  rw [f.radius] at typical
  let Q := DeterminantExceptions.modulus (ShortScoreDenominator.z N) h
  let s := m.gcd Q
  let v := FifthPhaseDiscrepancy.clippedOrdinary N 2048 (cutoff N) f.toFit.x w.len h f.toFit.d m
  have eq : proxy N h X C m=v := by
    unfold proxy
    rw [onBlock X0 mp f.active inside]
    dsimp only [blockResidual]
    rw [←f.lower,←f.length]
    change ordinary N m-(ordinary N m-v)=v
    ring
  rw [eq]
  have vn : 0≤v := PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ anchor.1 _
  have vu : v≤2*f.toFit.d := min_le_right _ _
  refine ⟨vn,?_,?_⟩
  · linarith only [vu,mul_le_mul_of_nonneg_left anchor.2.2 (by norm_num : (0:ℝ)≤2)]
  intro retained gap
  let p := ContentProjection.mean (ContentProjection.cell f.toFit.x w.len h)
    (fun n => n.gcd Q) (ScalarPopulations.ordinary (cutoff N)) s
  have est := scores f.toFit.x w.len h s xp f.hp hn lo hi wid sl su (Nat.gcd_dvd_right _ _) retained
  change |p/f.toFit.d-1|≤1/256 at est
  have dp : 0<f.toFit.d := div_pos (SmoothRatios.positive (by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  have value : v=p := by
    change min (if s≤ShortScoreDenominator.U N 2048 then p else 0) (2*f.toFit.d)=p
    rw [if_pos retained,clip dp est]
  have b := typical gap
  change |f.toFit.d/d-1|≤1/256 at b
  rw [value,show p/d=(p/f.toFit.d)*(f.toFit.d/d) by field_simp]
  exact combine est b


private theorem logGap {N i m : ℕ} {X r : ℝ} (Xp : 0≤X) (rp : 0<r) (r1 : r≤1)
    (xp : 0<node X r (i+1)) (hit : m∈block X r i)
    (typical : X / exp (100*ShortScoreDenominator.R N)<m) :
    FifthRadialDensity.gap ⌊X⌋₊ (node X r (i+1))≤100*ShortScoreDenominator.R N+4 := by
  let x := node X r (i+1)
  have xr : (1:ℝ)≤x := by exact_mod_cast xp
  have xp' : (0:ℝ)<x := zero_lt_one.trans_le xr
  have l0 : 0≤level X r (i+1) := div_nonneg Xp (pow_nonneg (by linarith only [rp]) _)
  have floor := Nat.lt_floor_add_one (level X r (i+1))
  change level X r (i+1)<(x:ℝ)+1 at floor
  have mUpper : (m:ℝ)≤level X r i :=
    (Nat.cast_le.mpr (mem_Ioc.mp hit).2).trans
      (Nat.floor_le (div_nonneg Xp (pow_nonneg (by linarith only [rp]) _)))
  rw [edge rp i] at mUpper
  have m4 : (m:ℝ)≤4*x := by
    have h := mul_le_mul_of_nonneg_right (show 1+r≤2 by linarith only [r1]) l0
    linarith only [mUpper,floor,h,xr]
  have e := exp_pos (100*ShortScoreDenominator.R N)
  have h := (div_lt_iff₀ e).mp typical
  have rat : (⌊X⌋₊:ℝ)/x≤4*exp (100*ShortScoreDenominator.R N) := by
    apply (div_le_iff₀ xp').mpr
    nlinarith only [h,Nat.floor_le Xp,mul_le_mul_of_nonneg_right m4 e.le]
  have xle : x≤⌊X⌋₊ := (mem_Ioc.mp hit).1.le.trans <|
    (mem_Ioc.mp hit).2.trans (by
      have z := Nat.floor_mono (down Xp rp (Nat.zero_le i))
      simpa only [node,level,pow_zero,div_one] using z)
  have Xp' : 0<((⌊X⌋₊:ℕ):ℝ) := xp'.trans_le (Nat.cast_le.mpr xle)
  have bound := log_le_log (div_pos Xp' xp') rat
  rw [log_mul (by norm_num) e.ne',log_exp] at bound
  change log (_/_)≤_
  linarith only [bound,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

/-- Pointwise bounds on the observable for every integer evaluation,
with the small radius and the score cut stated on the evaluation itself. -/
theorem point (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (q h b : ℕ) (t : ℝ),0<q → q≤childY N → 0<h → (childV N:ℝ)/2≤b → b≤childV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let d := FifthChildRadial.ρ N ⌊X⌋₊
    ∀m : ℕ,0≤proxy N h X C m ∧ proxy N h X C m≤2*(D N)^(64*(C+2)+1)*d ∧
      (m.gcd (DeterminantExceptions.modulus (ShortScoreDenominator.z N) h)≤ShortScoreDenominator.U N 2048 →
       X/(cutoff N:ℝ)^C<m → X/exp (100*ShortScoreDenominator.R N)<m → (m:ℝ)≤X →
       |proxy N h X C m/d-1|≤1/64) := by
  filter_upwards [fitted rh C Cp,FifthChildSignedPair.meshCell C Cp,FifthChildSignedPair.allWidths C Cp,
    FifthChildAlgebra.meshRoom C Cp,retainedCell C 1 Cp.le zero_lt_one,
    IntegerInputScales.geometry,FifthChildRationalPopulation.childExponent] with N law cell widths room cells geo ex
  intro q h b t qp qY hp strip box t0 t1 height X d m
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have y1 : 1≤cutoff N := Nat.one_le_pow _ _ (by decide)
  have vy : 0<(childV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yy : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vh : log (childY N:ℝ)/2≤log (childV N:ℝ) := ex.2.2.1
  have bound : childY N≤(childV N)^2 := (Nat.cast_le (α:=ℝ)).mp (by
    rw [Nat.cast_pow]
    apply (log_le_log_iff yy (pow_pos vy _)).mp
    rw [log_pow]
    push_cast
    linarith only [vh])
  have det : q*1≤2*(childV N)^2 := by
    rw [Nat.mul_one]
    exact (qY.trans bound).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨_,low,high⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<mesh N C := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le low
  have r1 : mesh N C≤1 := high.trans room.2.1
  let active := ∃i<bins N C,m∈block X (mesh N C) i
  by_cases ok : active
  · obtain ⟨i,ii,inside⟩ := ok
    have wide := widths q h b 1 t qp hp (by decide) qY strip box det t0 t1 height i ii
    let w : SignedCellTransport.Window 1 := ⟨fun _ => 0,h*1,by omega,node X (mesh N C) (i+1)+1,
      length X (mesh N C) i,wide,1,by decide,0,1,by norm_num⟩
    obtain ⟨f⟩ := cell q h b 1 t qp hp (by decide) qY strip box det t0 t1 height i ii w rfl rfl rfl
    have idx : f.i=i := by
      have e := f.lower
      have eq := f.start
      change node X (mesh N C) (i+1)+1=f.toFit.x+1 at eq
      have nodeEq : node X (mesh N C) (f.i+1)=node X (mesh N C) (i+1) :=
        e.symm.trans (Nat.add_right_cancel eq).symm
      by_contra ne
      have widthsAt (k : ℕ) (hk : k<bins N C) :=
        widths q h b 1 t qp hp (by decide) qY strip box det t0 t1 height k hk
      have strict (a b' : ℕ) (ab : a<b') (bnd : b'<bins N C) :
          node X (mesh N C) (b'+1)<node X (mesh N C) (a+1) := by
        have Z := widthsAt b' bnd
        change 2*(h*1)≤node X (mesh N C) b'-node X (mesh N C) (b'+1) at Z
        have mono : node X (mesh N C) b'≤node X (mesh N C) (a+1) :=
          Nat.floor_mono (down X0 rp ab)
        omega
      rcases lt_or_gt_of_ne ne with H|H
      · exact (strict _ _ H ii).ne nodeEq.symm
      · exact (strict _ _ H f.active).ne nodeEq
    have use := law h 1 X w f m X0 (idx.symm ▸ inside)
    refine ⟨use.1,use.2.1,?_⟩
    intro score _typicalBase typical _outer
    apply use.2.2 score
    rw [f.lower,idx]
    have xp := (cells _ _ _ _ _ _ _ f.qp f.hp f.kp f.qY f.strip f.box f.slope0 f.slope1 f.height f.det
      f.lo f.hi f.stepMin f.stepMax).1
    change 0<f.toFit.x at xp
    rw [f.lower,idx] at xp
    exact logGap X0 rp r1 xp inside typical
  · have v0 : proxy N h X C m=0 := by
      unfold proxy FifthChildSignedPair.residual
      rw [dif_neg ok,sub_self]
    rw [v0]
    have dn : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨le_rfl,mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) dn,?_⟩
    intro _score typical _typicalSmall outer
    apply False.elim (ok ?_)
    apply (covers X0 rp _ _).mpr
    have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt y1)
    have bottom := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).1
    constructor
    · apply (Nat.floor_lt (div_nonneg X0 (pow_nonneg (by linarith only [rp]) _ ) : 0≤level X (mesh N C) (bins N C))).mpr
      change level X (mesh N C) (bins N C)<(m:ℝ)
      exact lt_of_eq_of_lt bottom typical
    · simp only [node,level,pow_zero,div_one]
      exact (Nat.le_floor outer)

open ShortScoreDenominator GaussianFibres GaussianSlice

private theorem scales (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    2000≤(N.size:ℝ) ∧ 20≤R N ∧ R N≤(N.size:ℝ) ∧
    32*(N.size:ℝ)^11≤exp (R N) ∧
    R N≤ShortDescent.meshCost N ∧
    100*R N≤C*log (cutoff N:ℝ) ∧ tail (N.size:ℝ)≤exp (-(80*R N)) := by
  have rate := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,ShortDescent.bitPrice,actualRanges,
    grow.eventually_ge_atTop (6400/C),rate.eventually_ge_atTop 20,
    InputDegreeScale.logTop.eventually_ge_atTop 2000,eventually_gt_atTop (0:ℕ)]
    with N geo bit range big r20 large np
  let j := (N.size:ℝ)
  have jp : 0<j := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have dp := zero_lt_one.trans_le geo.1
  have lp := zero_lt_one.trans_le geo.2.1
  have cap := log_le_log (Nat.cast_pos.mpr np : (0:ℝ)<N)
    (show (N:ℝ)≤2^N.size by exact_mod_cast (Nat.lt_size_self N).le)
  rw [log_pow] at cap
  have lj : log (N:ℝ)≤j := cap.trans
    (mul_le_of_le_one_right jp.le (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
  have j2 := large.trans lj
  have j1 : 1≤j := by linarith only [j2]
  have rD := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1)
  rw [rpow_one] at rD
  have dN := le_mul_of_one_le_right dp.le geo.2.1
  have identity : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ lp.ne'
  rw [identity] at dN
  have rj : R N≤j := rD.trans (dN.trans lj)
  have p := pow_le_pow_right₀ j1 (by decide : 11≤22)
  have mild : 32*j^11≤exp (R N) := by
    change 16000000*j^22≤exp (R N) at bit
    nlinarith only [bit,p,pow_nonneg jp.le 11]
  have degree : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have lg : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [degree])
  have thick := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (rpow_nonneg dp.le (1/6:ℝ))) (sq_nonneg (lam N))
  have mesh : R N≤ShortDescent.meshCost N := by
    change R N≤1000*R N+_+_
    change 20≤R N at r20
    linarith only [r20,lg,thick]
  have ry := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1/3)
  have h := le_mul_of_one_le_right (rpow_nonneg dp.le (1/3:ℝ)) geo.2.1
  change _≤H N at h
  have h0 : 0≤H N := (rpow_nonneg dp.le _).trans h
  change 6400/C≤slopeScale N at big
  have magn := mul_le_mul_of_nonneg_right ((div_le_iff₀ Cp).mp big) h0
  have base := mul_le_mul_of_nonneg_right range.nextLow Cp.le
  have al : log (cutoff N:ℝ)=secondLog N := cutoffLog N
  have radial : 100*R N≤C*log (cutoff N:ℝ) := by
    rw [al]
    change slopeScale N*H N/64*C≤secondLog N*C at base
    have ratio : R N≤H N := ry.trans h
    nlinarith only [base,magn,ratio]
  have square := mul_le_mul_of_nonneg_right j2 jp.le
  have pi := le_mul_of_one_le_left (sq_nonneg j) (by linarith only [Real.pi_gt_three] : 1≤Real.pi)
  have tails : tail j≤exp (-(80*R N)) := exp_le_exp.mpr (by nlinarith only [pi,square,rj,jp])
  exact ⟨j2,r20,rj,mild,mesh,radial,tails⟩

def threshold (N : ℕ) (X : ℝ) := X/exp (100*R N)

private theorem compareCut {N : ℕ} {C X : ℝ} (X0 : 0≤X)
    (cut : 100*R N≤C*log (cutoff N:ℝ)) : X/(cutoff N:ℝ)^C≤threshold N X := by
  have yp : 0<(cutoff N:ℝ) := by unfold cutoff; push_cast; positivity
  apply div_le_div_of_nonneg_left X0 (exp_pos _)
  rw [rpow_def_of_pos yp,mul_comm (log (cutoff N:ℝ))]
  exact exp_le_exp.mpr cut

/-- Compute the scalar Rankin and endpoint errors at the capital radius.
The period is the actual unit period at a single source observation. -/
theorem scalarPrice (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b : ℕ) (t T : ℝ),0<q → q≤childY N → 0<h → (childV N:ℝ)/2≤b → b≤childV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N → 0<T →
    let X := ShortScorePhysicalWidth.outer N q h b t
    X=FifthRadialDensity.outerWidth N T →
    let τ := ScaleUnitSieve.tau (z N)
    0<U N 2048 ∧ 0<τ ∧ τ<1 ∧ thetaError (T/h)≤1/2 ∧
    X/(cutoff N:ℝ)^C≤threshold N X ∧
    4*((U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ)+2*((U N 2048:ℝ)*z N)*((h:ℝ)/T))+
      2*((h:ℝ)/T+2*threshold N X/T)+8*tail (N.size:ℝ)≤exp (-(75*R N)) := by
  filter_upwards [scales C Cp,geometry,
    retainedCell C 1 Cp.le zero_lt_one,
    FifthScoreTail.prices 2048 1 (by norm_num) zero_lt_one,
    FifthScoreTail.actual 2048 1 (by norm_num) zero_lt_one,
    ShortScoreDenominator.prices 2048 1 (by norm_num) zero_lt_one,FifthChildRationalPopulation.childExponent] with N costs geo fits prices raw laws ex
  intro q h b t T qp qY hp strip box t0 t1 height Tp X scaleId τ
  obtain ⟨jl,r20,_rj,bits,rmesh,radial,tailBound⟩ := costs
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have jp : (0:ℝ)<N.size := by linarith only [jl]
  have Xp : 0<X := by rw [scaleId]; exact mul_pos (mul_pos (by norm_num) (pow_pos jp _)) Tp
  have yp : 1≤(cutoff N:ℝ) := by exact_mod_cast (show 1≤cutoff N by unfold cutoff;exact Nat.one_le_pow _ _ (by decide))
  have vy : 0<(childV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yy : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vh : log (childY N:ℝ)/2≤log (childV N:ℝ) := ex.2.2.1
  have bound : childY N≤(childV N)^2 := (Nat.cast_le (α:=ℝ)).mp (by
    rw [Nat.cast_pow]
    apply (log_le_log_iff yy (pow_pos vy _)).mp
    rw [log_pow]
    push_cast
    linarith only [vh])
  have det : q*1≤2*(childV N)^2 := by
    rw [Nat.mul_one]
    exact (qY.trans bound).trans (Nat.le_mul_of_pos_left _ (by decide))
  let η := exp (-(ShortDescent.meshCost N))
  let len := ShortScorePhysicalWidth.integerLength X η
  have posη : 0<η := exp_pos _
  have top : X/(2*(cutoff N:ℝ)^C)≤X :=
    div_le_self Xp.le (by linarith only [one_le_rpow yp Cp.le])
  obtain ⟨_,lp,_,_,_,_,ru,_,_,_,_,_,wb⟩ := fits q h b 1 t X η qp hp (by decide) qY strip box
    t0 t1 height det top le_rfl (show η/3≤η by linarith only [posη]) le_rfl
  have x0 : (0:ℝ)<⌊X⌋₊ := by exact_mod_cast (fits q h b 1 t X η qp hp (by decide) qY strip box
    t0 t1 height det top le_rfl (show η/3≤η by linarith only [posη]) le_rfl).1
  have sub : (len:ℝ)≤T := by
    have lenU := (div_le_iff₀ x0).mp ru
    have FF := mul_le_mul_of_nonneg_left (Nat.floor_le Xp.le) (show 0≤2*η by linarith only [posη])
    have rE : η≤1/exp (R N) := by simpa only [one_div,←exp_neg] using exp_le_exp.mpr (neg_le_neg rmesh)
    have bitCap := (le_div_iff₀ (exp_pos (R N))).mp rE
    have prod := mul_le_mul_of_nonneg_left bits posη.le
    change X=8*(N.size:ℝ)^11*T at scaleId
    change (len:ℝ)≤2*η*(⌊X⌋₊:ℝ) at lenU
    have insert : 2*η*(⌊X⌋₊:ℝ)≤2*η*X := FF
    have price : 16*η*(N.size:ℝ)^11≤1 := by nlinarith only [prod,bitCap,mul_nonneg posη.le (pow_nonneg jp.le 11)]
    have follow := lenU.trans insert
    rw [scaleId] at follow
    nlinarith only [follow,mul_le_mul_of_nonneg_right price Tp.le]
  obtain ⟨_zp,Up,τp,_zr,plain,_,_⟩ := prices h len hp lp wb
  have shape := laws h len hp lp wb
  have all := (raw h len hp lp wb).2.2
  let e := exp (-(80*R N))
  have en := (exp_pos (-(80*R N))).le
  have lrp := (Nat.cast_pos.mpr lp : (0:ℝ)<len)
  have flat := (div_le_div_of_nonneg_left hr.le lrp sub).trans plain
  have tiny : e≤1/2 := by
    dsimp [e];rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Real.add_one_le_exp (80*R N),r20]
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have cost := exp_le_exp.mpr (show -(2*2048*H N+80*R N)≤ -(80*R N) by linarith only [H0])
  have u0 : 0≤(U N 2048:ℝ)^(-τ) := rpow_nonneg (Nat.cast_nonneg _) _
  have eu := mul_le_mul_of_nonneg_left (SmoothEuler.tilted (z N) τp shape.2.1 shape.2.2.1) u0
  have edge := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le lrp sub)
    (mul_nonneg (Nat.cast_nonneg (U N 2048): (0:ℝ)≤U N 2048) (Nat.cast_nonneg (z N)))
  change 2*((U N 2048:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant 1)+(U N 2048:ℝ)*z N*((h:ℝ)/len))≤_ at all
  have rate : 0≤(U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ) :=
    mul_nonneg u0 (SmoothEuler.eulerPos _ (by linarith only [shape.2.1] : -1+τ<0)).le
  change (U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ)≤(U N 2048:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant 1) at eu
  have pair := all.trans cost
  have margin : 32*e≤exp (-(75*R N)) := by
    have gain : (32:ℝ)≤exp (5*R N) := by linarith only [Real.add_one_le_exp (5*R N),r20]
    exact (mul_le_mul_of_nonneg_right gain en).trans_eq (by rw [←exp_add];congr 1;ring)
  have cut : 2*threshold N X/T≤e := by
    change X=8*(N.size:ℝ)^11*T at scaleId
    unfold threshold
    rw [scaleId]
    have bt : 16*(N.size:ℝ)^11≤exp (20*R N) := by
      have g := exp_le_exp.mpr (show R N≤20*R N by linarith only [r20])
      nlinarith only [bits.trans g,pow_nonneg jp.le 11]
    have ee : exp (20*R N)=e*exp (100*R N) := by dsimp [e];rw [←exp_add];congr 1;ring
    rw [ee] at bt
    calc
      _ = (16*(N.size:ℝ)^11)/exp (100*R N) := by field_simp <;> ring
      _ ≤ e := (div_le_iff₀ (exp_pos _)).mpr bt
  have two : 2≤T/h := (le_div_iff₀ hr).mpr (by
    have z := (div_le_iff₀ Tp).mp (flat.trans tiny)
    linarith only [z])
  refine ⟨Up,τp,lt_of_le_of_lt shape.2.1 (by norm_num),
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) two).trans GaussianContent.flatTwo,
    compareCut Xp.le radial,?_⟩
  change _≤e at pair flat tailBound
  apply le_trans _ margin
  nlinarith only [pair,edge,eu,flat,cut,tailBound,rate,en]

def exceptional (N h : ℕ) (X : ℝ) (m : ℤ) : ℝ :=
  PhysicalScalarException.test h (z N) (U N 2048) (threshold N X) X m

/-- On the original ideal law conditioned at a genuine root, the
exceptional score/height probability has the shortened exponential rate.
The scaling of both the centre and the Gaussian width is by that root. -/
theorem scalarIdeal (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q n a b : ℕ) (rt : ScalarConditioned.Root), 0<q → q≤childY N → rt.q=(q:ℤ) →
    n+2=mainDegree N → n+2≤N.size → a.Coprime b → a≤b → 0<b →
    (childV N:ℝ)/2≤b → b≤childV N → rt.h.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ShortScorePhysicalWidth.outer N q rt.h.natAbs b ((a:ℝ)/b)
    |(rt.F:ℝ)/(rt.q:ℝ)|≤X/2 →
    |FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N))
        (ScalarCoefficientPlane.target n (a:ℤ) (b:ℤ)) rt.allowed
        (fun k => exceptional N rt.h.natAbs X (rt.divide k))|≤2*exp (-(75*R N)) := by
  filter_upwards [scales C Cp,scalarPrice C Cp,actualRanges] with N costs price ranges
  intro q n a b rt qp qY rq deg dsmall prim ab bp bLow bV hV X center
  let j := N.size
  let σ := ShortScorePhysicalWidth.sigma N
  have sr := FifthOwnProxyLaw.sigmaBound (bV.trans ranges.widthHigh) costs.1
  have jr : 2000≤(j:ℝ) := costs.1
  have j1 : (1:ℝ)≤j := by linarith only [jr]
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<j by linarith only [jr])
  have b0 : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have s0 : 0<σ := by
    dsimp only [σ,ShortScorePhysicalWidth.sigma]
    apply Nat.mul_pos
    · apply Nat.pow_pos; unfold parentV; exact Nat.pow_pos (by decide : 0<2)
    · exact Nat.pow_pos jpos
  have ss : (1:ℝ)≤σ := by exact_mod_cast s0
  let t := (a:ℝ)/b
  let h := rt.h.natAbs
  let S := (σ:ℝ)*((b:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) t‖)
  let T := PhysicalScalarException.width rt S
  have hpos := Int.natAbs_pos.mpr rt.hn
  have widthEq : T=S*(h:ℝ)/q := by
    dsimp only [T,PhysicalScalarException.width]
    rw [rq,Int.cast_natCast]
    simp only [h,Nat.cast_natAbs,Int.cast_abs]
  have Tpos : 0<T := by
    rw [widthEq]
    exact div_pos (mul_pos (mul_pos (zero_lt_one.trans_le ss)
      (mul_pos (pow_pos b0 _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))) (Nat.cast_pos.mpr hpos)) q0
  have Xeq : X=FifthRadialDensity.outerWidth N T := by
    rw [widthEq]
    dsimp only [X,ShortScorePhysicalWidth.outer,S,t,σ,FifthRadialDensity.outerWidth]
    rw [←deg]
    simp only [show n+2-1=n+1 by omega,h]
    ring
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) b0.le
  have t1 : t≤1 := (div_le_one b0).mpr (Nat.cast_le.mpr ab)
  obtain ⟨Up,τp,τ1,flat,_radial,numeric⟩ := price q h b t T qp qY hpos bLow bV t0 t1 hV Tpos Xeq
  have sBound := FifthOwnProxyLaw.kernelFactor jr dsmall (Nat.cast_nonneg a) (Nat.cast_le.mpr ab) b0 sr
  obtain ⟨u,v,bez⟩ := prim.isCoprime
  have cover : |(rt.F:ℝ)/rt.q|+(j:ℝ)*T≤X := by
    have J := le_self_pow₀ j1 (by decide : (11:ℕ)≠0)
    have pos := pow_nonneg (zero_le_one.trans j1) 11
    have scale := mul_le_mul_of_nonneg_right (show (j:ℝ)≤4*(j:ℝ)^11 by linarith only [J,pos]) Tpos.le
    rw [Xeq] at center ⊢
    dsimp only [FifthRadialDensity.outerWidth] at center ⊢
    linarith only [center,scale]
  have Xpos : 0≤X := by rw [Xeq]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) Tpos.le
  have x0 : 0≤threshold N X := div_nonneg Xpos (exp_pos _).le
  have mass := PhysicalScalarException.badMass rt n a b u v (Int.natCast_pos.mpr bp) bez ss (z N) (U N 2048) Up
    j (threshold N X) X (ScaleUnitSieve.tau (z N)) (Nat.cast_nonneg _) x0 τp τ1 sBound.1 flat cover
  simp only [Int.cast_natCast] at mass
  apply mass.trans
  exact (mul_le_mul_of_nonneg_left numeric (by
    apply div_nonneg (pow_nonneg (by linarith only [thetaErrorNonneg (show 0<(σ:ℝ)/sqrt ((a:ℝ)^2+(b:ℝ)^2) by
      exact div_pos (zero_lt_one.trans_le ss) (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos b0))))]) _)
      (pow_pos (sub_pos.mpr sBound.1) _).le)).trans
    (mul_le_mul_of_nonneg_right sBound.2 (exp_pos _).le)

private theorem evalRowBound (n : ℕ) (np : 0<n) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    ‖EvaluationPlane.row n t‖≤n := by
  have point (i : Fin n) : ‖EvaluationPlane.row n t i‖^2≤(1:ℝ) := by
    rw [EvaluationPlane.row_apply,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t0 _)]
    exact pow_le_one₀ (n := 2) (pow_nonneg t0 _) (pow_le_one₀ (n := _) t0 t1)
  have s : (∑ i : Fin n,‖EvaluationPlane.row n t i‖^2)≤(n:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  rw [PiLp.norm_eq_of_L2]
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  exact (sqrt_le_sqrt s).trans ((sqrt_le_left (zero_le_one.trans n1)).mpr
    (le_self_pow₀ n1 (by decide : (2:ℕ)≠0)))

/-- The lowest real outer endpoint permitted by the fifth-source box. -/
def boxReferenceReal (N q : ℕ) : ℝ :=
  (N.size:ℝ)^11*(ShortScorePhysicalWidth.sigma N:ℝ)*(ShortScorePhysicalWidth.fieldM N:ℝ)*
    (childV N:ℝ)/q*((childV N:ℝ)/2)^(mainDegree N-1)

def boxReference (N q : ℕ) : ℕ := ⌊boxReferenceReal N q⌋₊

/-- The gap is logarithmic in the change of the `(d-1)`-st power of the
denominator. It is linear in the degree, uniformly in the prime and the angle. -/
theorem boxRadiusGap {N q h b : ℕ} {t : ℝ}
    (size : 2≤N.size) (Vmono : childV N≤parentV N) (Mp : 0<ShortScorePhysicalWidth.fieldM N) (V2 : 2≤childV N)
    (qp : 0<q) (qV : q≤(childV N)^2) (t0 : 0≤t) (t1 : t≤1)
    (hlo : (ShortScorePhysicalWidth.fieldM N:ℝ)*(childV N:ℝ)/8≤h)
    (hhi : h≤ShortScorePhysicalWidth.fieldM N*childV N)
    (blo : (childV N:ℝ)/2≤b) (bhi : b≤childV N) :
    let X := ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊
    0<boxReference N q ∧ boxReference N q≤X ∧
      FifthRadialDensity.gap X (boxReference N q)≤8*(mainDegree N:ℝ) := by
  intro X
  let R := (N.size:ℝ)
  let V := (childV N:ℝ)
  let M := (ShortScorePhysicalWidth.fieldM N:ℝ)
  let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
  let d := mainDegree N
  let p := d-1
  let H₀ := M*V/8
  let B := 8*R^11*σ/(q:ℝ)
  let U := boxReferenceReal N q
  let x := boxReference N q
  let A := ShortScorePhysicalWidth.outer N q h b t
  let F := ‖EvaluationPlane.row d t‖
  have d3 : 3≤d := (ActualFieldDegree.rounding (ActualFieldDegree.target (83/100) N)).2.1
  have dp : 0<d := (by decide : 0<3).trans_le d3
  have d1 : (1:ℝ)≤d := by exact_mod_cast dp
  have qp' : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have V2' : 2≤V := by dsimp only [V];exact_mod_cast V2
  have Vp : 0<V := (by norm_num : (0:ℝ)<2).trans_le V2'
  have M1 : 1≤M := Nat.one_le_cast.mpr Mp
  have R2 : 2≤R := by dsimp only [R];exact_mod_cast size
  have sigmaOver : 2≤σ/q := (le_div_iff₀ qp').mpr (by
    have qσ : (q:ℝ)≤(parentV N:ℝ)^2 := by
      exact_mod_cast qV.trans (Nat.pow_le_pow_left Vmono 2)
    have jPow : 2≤R^10 := R2.trans (le_self_pow₀ (by linarith only [R2] : 1≤R) (by decide : 10≠0))
    have upper := mul_le_mul qσ jPow (by norm_num : (0:ℝ)≤2) (pow_nonneg (Nat.cast_nonneg (parentV N)) 2)
    dsimp only [σ,ShortScorePhysicalWidth.sigma,R]
    push_cast
    linarith only [upper])
  have σ2 : 0≤σ := Nat.cast_nonneg _
  have B0 : 0≤B := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_two.trans R2) _)) σ2) qp'.le
  have H0 : 0≤H₀ := div_nonneg (mul_nonneg (zero_le_one.trans M1) Vp.le) (by norm_num)
  have Vh : 1≤V/2 := by linarith only [V2']
  have bup : (b:ℝ)≤V := Nat.cast_le.mpr bhi
  have hup : (h:ℝ)≤8*H₀ := by
    have a : (h:ℝ)≤M*V := by dsimp only [M,V];exact_mod_cast hhi
    dsimp only [H₀];linarith only [a]
  have F1 : 1≤F := by
    let i : Fin d := ⟨0,dp⟩
    simpa only [i,EvaluationPlane.row_apply,pow_zero,abs_one] using
      EvaluationPlane.coordinateBound (EvaluationPlane.row d t) i
  have Fd : F≤d := evalRowBound d dp t0 t1
  have Uf : U=B*H₀*(V/2)^p := by dsimp only [U,boxReferenceReal,B,H₀,V,R,σ,M,p,d]; ring
  have Af : A=B*(h:ℝ)*(b:ℝ)^p*F := by
    dsimp only [A,ShortScorePhysicalWidth.outer,B,R,σ,p,d,F]
    ring
  have U2 : 2≤U := by
    have R1 : 1≤R := (by norm_num : (1:ℝ)≤2).trans R2
    have cb : 1≤R^11*M*V*(V/2)^p :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (n := _) R1) M1) (by linarith only [V2']))
        (one_le_pow₀ (n := _) Vh)
    have eq : U=(σ/q)*(R^11*M*V*(V/2)^p) := by dsimp only [U,boxReferenceReal,R,σ,M,V,p,d];ring
    rw [eq]
    exact sigmaOver.trans (le_mul_of_one_le_right (zero_le_two.trans sigmaOver) cb)
  have lo : U≤A := by
    rw [Uf,Af]
    have a := mul_le_mul_of_nonneg_left hlo B0
    have c := pow_le_pow_left₀ (zero_le_one.trans Vh) blo p
    have prod := mul_le_mul a c (pow_nonneg (zero_le_one.trans Vh) _) (mul_nonneg B0 (Nat.cast_nonneg _))
    exact prod.trans (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg B0 (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) F1)
  have hi : A≤(8*2^p*(d:ℝ))*U := by
    have u := mul_le_mul (mul_le_mul_of_nonneg_left hup B0)
      (pow_le_pow_left₀ (Nat.cast_nonneg b) bup p) (pow_nonneg (Nat.cast_nonneg b) _)
      (mul_nonneg B0 (mul_nonneg (by norm_num) H0))
    have ur := mul_le_mul u Fd (zero_le_one.trans F1)
      (mul_nonneg (mul_nonneg B0 (mul_nonneg (by norm_num) H0)) (pow_nonneg Vp.le _))
    rw [Af,Uf]
    refine ur.trans_eq ?_
    rw [show V^p=2^p*(V/2)^p by rw [←mul_pow];congr 1;ring]
    ring
  have xl : x≤X := Nat.floor_mono lo
  have xReal : U/2≤(x:ℝ) := by
    have f := Nat.lt_floor_add_one U
    change U<(x:ℝ)+1 at f
    linarith only [f,U2]
  have xp : 0<x := Nat.cast_pos.mp ((half_pos ((by norm_num : (0:ℝ)<2).trans_le U2)).trans_le xReal)
  have Xp : 0<X := xp.trans_le xl
  have Xl : (X:ℝ)≤A := Nat.floor_le ((zero_le_two.trans U2).trans lo)
  have f : (X:ℝ)/x≤16*2^p*(d:ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr xp)).mpr (by
    have u : 16*2^p*(d:ℝ)*(U/2)≤16*2^p*(d:ℝ)*(x:ℝ) := mul_le_mul_of_nonneg_left xReal
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) (pow_nonneg (by norm_num : (0:ℝ)≤2) p)) (Nat.cast_nonneg d))
    exact (Xl.trans hi).trans (by convert u using 1;ring))
  have lg := log_le_log (div_pos (Nat.cast_pos.mpr Xp) (Nat.cast_pos.mpr xp)) f
  have q2 : (0:ℝ)<(2:ℝ)^p := pow_pos (by norm_num) _
  rw [log_mul (mul_ne_zero (by norm_num) q2.ne') (Nat.cast_ne_zero.mpr dp.ne'),
    log_mul (by norm_num) q2.ne',log_pow,show (16:ℝ)=2^4 by norm_num,log_pow] at lg
  have two : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pp : (p:ℝ)≤d := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hp2 := (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg p)).trans (by simpa only [mul_one] using pp)
  have last := log_le_sub_one_of_pos (Nat.cast_pos.mpr dp : (0:ℝ)<d)
  have l4 : 4*log 2≤4 := by linarith only [two]
  norm_num only [Nat.cast_ofNat] at lg
  refine ⟨xp,xl,?_⟩
  change log ((X:ℝ)/x)≤8*(d:ℝ)
  linarith only [lg,l4,hp2,last,d1]

def boxDensity (N q : ℕ) : ℝ := FifthChildRadial.ρ N (boxReference N q)

/-- A single reference density serves every point in the actual fifth-source
box, at fixed `N,q`. The two-sided multiplier tends uniformly to one. -/
theorem boxDensityNear (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (q h b k : ℕ) (t : ℝ),
    0<ShortScorePhysicalWidth.fieldM N → 2≤childV N → 0<q → q≤(childV N)^2 → q≤childY N → 0<h → 0<k →
    (childV N:ℝ)/2≤b → b≤childV N → q*k≤2*(childV N)^2 → 0≤t → t≤1 →
    (ShortScorePhysicalWidth.fieldM N:ℝ)*(childV N:ℝ)/8≤h → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊
    0<boxDensity N q ∧ exp (-ε)*boxDensity N q≤FifthChildRadial.ρ N X ∧
      FifthChildRadial.ρ N X≤exp ε*boxDensity N q := by
  have degreeEnd := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [retainedEndpoint 0 le_rfl,FifthChildRadial.saddleLogNearScale rh ε ep,degreeEnd,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2,IntegerInputScales.geometry,actualRanges,densityFloor rh] with N margins transfer degree size geo schedule densityLower
  intro q h b k t Mp V2 qp qV qY hp _kp blo bhi _det t0 t1 hlo hhi X
  have sp : 0<ShortDescent.scale N := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  change (mainDegree N:ℝ)/ShortDescent.scale N<1 at degree
  have dcap : (mainDegree N:ℝ)≤ShortDescent.scale N := ((div_lt_one sp).mp degree).le
  obtain ⟨rp,xx,xgap⟩ := boxRadiusGap size schedule.widthHigh Mp V2 qp qV t0 t1 hlo hhi blo bhi
  let L := ShortScorePhysicalWidth.outer N q h b t
  have L0 : 0≤L := by
    dsimp only [L,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have lowerFit : L/(2*(cutoff N:ℝ)^(0:ℝ))≤L := by rw [rpow_zero,mul_one];exact div_le_self L0 (by norm_num)
  obtain ⟨_,_,_,xBig,low,high⟩ := margins q h b t L qp hp qY blo bhi t0 t1 hhi lowerFit le_rfl
  have density := densityLower X ((by decide : 0<13).trans_le xBig) low high
  have ratio := transfer X (boxReference N q) rp xx low high (xgap.trans (mul_le_mul_of_nonneg_left dcap (by norm_num)))
  have pos : 0<boxDensity N q :=
    div_pos (SmoothRatios.positive (by exact_mod_cast rp : (1:ℝ)≤boxReference N q)) (Nat.cast_pos.mpr rp)
  have dp : 0<FifthChildRadial.ρ N X := (exp_pos _).trans_le density
  change |log (boxDensity N q/FifthChildRadial.ρ N X)|≤ε at ratio
  obtain ⟨lo,hi⟩ := abs_le.mp ratio
  have A := (le_log_iff_exp_le (div_pos pos dp)).mp lo
  have B := (log_le_iff_le_exp (div_pos pos dp)).mp hi
  have B' := (div_le_iff₀ dp).mp B
  have C := (mul_le_mul_of_nonneg_left B' (exp_pos (-ε)).le)
  rw [←mul_assoc,←exp_add,show -ε+ε=0 by ring,exp_zero,one_mul] at C
  have A' := (le_div_iff₀ dp).mp A
  have E := mul_le_mul_of_nonneg_left A' (exp_pos ε).le
  rw [←mul_assoc,←exp_add,show ε+(-ε)=0 by ring,exp_zero,one_mul] at E
  exact ⟨pos,C,E⟩

theorem radialCut (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,∀ X : ℝ,
    0≤X → X/(cutoff N:ℝ)^C≤threshold N X := by
  filter_upwards [scales C Cp] with N ready
  exact fun _ hx => compareCut hx ready.2.2.2.2.2.1

theorem finiteScalarPrice (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    2*exp (-(75*R N))+exp (-((N.size:ℝ)^9))≤exp (-(70*R N)) := by
  filter_upwards [scales C Cp] with N ready
  obtain ⟨jbig,R20,Rj,_⟩ := ready
  let j := (N.size:ℝ)
  have j1 : 1≤j := by linarith only [jbig]
  have up := pow_le_pow_right₀ j1 (by decide : 2≤9)
  have d : 75*R N≤j^9 := by
    change 2000≤j at jbig
    have b := mul_le_mul_of_nonneg_right jbig (zero_le_one.trans j1)
    nlinarith only [up,b,Rj,j1]
  have err := exp_le_exp.mpr (neg_le_neg d)
  have three : 3≤exp (5*R N) := by linarith only [add_one_le_exp (5*R N),R20]
  have term := mul_le_mul_of_nonneg_right three (exp_pos (-(75*R N))).le
  rw [←exp_add,show 5*R N+ -(75*R N)= -(70*R N) by ring] at term
  linarith only [term,err]

end FifthChildProxy
