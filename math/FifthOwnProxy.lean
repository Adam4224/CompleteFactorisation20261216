module

public import FifthRetainedPair

@[expose] public section

/-! Astra 6.2. The contribution removed from the actual fifth-source
smoothness indicator on its scalar coordinate. -/
noncomputable section
namespace FifthOwnProxy
open Filter Real Finset ShortDescent FifthWindowCase FifthRetainedPair
open IntegerInputScales PhysicalGeometricCells
open scoped BigOperators Topology Classical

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
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    0≤proxy N h X C m ∧ proxy N h X C m≤2*(D N)^(64*(C+2)+1)*d ∧
    (m.gcd (DeterminantExceptions.modulus (ShortScoreDenominator.z N) h)≤ShortScoreDenominator.U N 2048 →
      FifthRadialDensity.gap ⌊X⌋₊ f.toFit.x≤100*ShortScoreDenominator.R N+4 →
      |proxy N h X C m/d-1|≤1/64) := by
  filter_upwards [ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one,
    ShortDescent.fifthAllScores rh 2048 1 (1/256) (by norm_num) zero_lt_one (by norm_num),
    FifthRadialDensity.fittedDensity rh C 4 (1/256) Cp.le (by norm_num) (by norm_num),
    FifthRetainedPair.densityAtAnchor rh C Cp.le,FifthRetainedPair.meshPositive C Cp]
    with N cells scores density atAnchor mp
  intro h k X w f m X0 inside d
  obtain ⟨xp,_lp,lo,hi,sl,su,hn,_prd,wid⟩ := cells _ _ _ _ _ _ _
    f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height f.lo f.hi f.stepMin f.stepMax
  rw [←f.len] at sl su wid
  have anchor := atAnchor h k X w f
  obtain ⟨_,typical⟩ := density _ _ _ _ _ _ _ f.qp f.hp f.kp f.strip f.box f.det
    f.slope0 f.slope1 f.height f.lo f.hi f.stepMin f.stepMax
  rw [f.radius] at typical
  let Q := DeterminantExceptions.modulus (ShortScoreDenominator.z N) h
  let s := m.gcd Q
  let v := FifthPhaseDiscrepancy.clippedOrdinary N 2048 (childY N) f.toFit.x w.len h f.toFit.d m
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
    (fun n => n.gcd Q) (ScalarPopulations.ordinary (childY N)) s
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
    ∀ᶠ N : ℕ in atTop,∀ (h b : ℕ) (t : ℝ),0<h → (parentV N:ℝ)/2≤b → b≤parentV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N 1 h b t
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    ∀m : ℕ,0≤proxy N h X C m ∧ proxy N h X C m≤2*(D N)^(64*(C+2)+1)*d ∧
      (m.gcd (DeterminantExceptions.modulus (ShortScoreDenominator.z N) h)≤ShortScoreDenominator.U N 2048 →
       X/(childY N:ℝ)^C<m → X/exp (100*ShortScoreDenominator.R N)<m → (m:ℝ)≤X →
       |proxy N h X C m/d-1|≤1/64) := by
  filter_upwards [fitted rh C Cp,FifthRetainedPair.meshCell C Cp,FifthRetainedPair.allWidths C Cp,
    FifthFittedRectangle.meshRoom C Cp,ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one,
    IntegerInputScales.geometry] with N law cell widths room cells geo
  intro h b t hp strip box t0 t1 height X d m
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have y1 : 1≤childY N := by unfold childY; exact Nat.one_le_pow _ _ (by decide)
  have V1 : 1≤parentV N := by unfold parentV; exact Nat.one_le_pow _ _ (by decide)
  have square : 1≤(parentV N)^2 := Nat.one_le_pow _ _ V1
  have det : 1*1≤2*childY N*(parentV N)^2 := by nlinarith only [Nat.mul_le_mul y1 square]
  obtain ⟨_,low,high⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<mesh N C := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le low
  have r1 : mesh N C≤1 := high.trans room.2.1
  let active := ∃i<bins N C,m∈block X (mesh N C) i
  by_cases ok : active
  · obtain ⟨i,ii,inside⟩ := ok
    have wide := widths 1 h b 1 t (by decide) hp (by decide) strip box det t0 t1 height i ii
    let w : SignedCellTransport.Window 1 := ⟨fun _ => 0,h*1,by omega,node X (mesh N C) (i+1)+1,
      length X (mesh N C) i,wide,1,by decide,0,1,by norm_num⟩
    obtain ⟨f⟩ := cell 1 h b 1 t (by decide) hp (by decide) strip box det t0 t1 height i ii w rfl rfl rfl
    have idx : f.i=i := by
      have e := f.lower
      have eq := f.start
      change node X (mesh N C) (i+1)+1=f.toFit.x+1 at eq
      have nodeEq : node X (mesh N C) (f.i+1)=node X (mesh N C) (i+1) :=
        e.symm.trans (Nat.add_right_cancel eq).symm
      by_contra ne
      have widthsAt (k : ℕ) (hk : k<bins N C) :=
        widths 1 h b 1 t (by decide) hp (by decide) strip box det t0 t1 height k hk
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
    have xp := (cells _ _ _ _ _ _ _ f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height
      f.lo f.hi f.stepMin f.stepMax).1
    change 0<f.toFit.x at xp
    rw [f.lower,idx] at xp
    exact logGap X0 rp r1 xp inside typical
  · have v0 : proxy N h X C m=0 := by
      unfold proxy FifthRetainedPair.residual
      rw [dif_neg ok,sub_self]
    rw [v0]
    have dn : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨le_rfl,mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) dn,?_⟩
    intro _score typical _typicalSmall outer
    apply False.elim (ok ?_)
    apply (covers X0 rp _ _).mpr
    have yp : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt y1)
    have bottom := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).1
    constructor
    · apply (Nat.floor_lt (div_nonneg X0 (pow_nonneg (by linarith only [rp]) _ ) : 0≤level X (mesh N C) (bins N C))).mpr
      change level X (mesh N C) (bins N C)<(m:ℝ)
      exact lt_of_eq_of_lt bottom typical
    · simp only [node,level,pow_zero,div_one]
      exact (Nat.le_floor outer)

end FifthOwnProxy
#print axioms FifthOwnProxy.fitted
#print axioms FifthOwnProxy.point
