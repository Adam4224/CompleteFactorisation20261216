module

public import MainRoutedTopProxy
public import FifthOwnProxyLaw
import all FifthOwnProxy

@[expose] public section

/-! Astra 6.2. The actual top-window clipped proxy is relatively
asymptotic to its own outer-radius density on every retained score
and typical radial cell. Neither the score cut nor the mesh is changed. -/
noncomputable section
namespace FifthTopProxyTypical

open Filter Real Finset FifthWindowCase FifthRetainedPair FifthOwnProxy
open IntegerInputScales PhysicalGeometricCells FifthFittedRectangle
open scoped BigOperators Topology Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 3100000

private theorem combine {a b ε : ℝ} (e0 : 0≤ε) (e1 : ε≤1)
    (ha : |a-1|≤ε) (hb : |b-1|≤ε) : |a*b-1|≤3*ε := by
  have b2 : |b|≤2 := by
    have B:=abs_add_le (b-1) 1
    rw [sub_add_cancel,abs_one] at B
    linarith only [B,hb,e1]
  rw [show a*b-1=(a-1)*b+(b-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have z := mul_le_mul ha b2 (abs_nonneg _) e0
  linarith only [z,hb]

theorem fitted (rh : RiemannHypothesis) (C ε : ℝ) (Cp : 0<C) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (h k : ℕ) (X : ℝ) (w : SignedCellTransport.Window k)
      (f : RadialCell N h X C w) (m : ℕ),
    0≤X → m∈block X (mesh N C) f.i →
    m.gcd (DeterminantExceptions.modulus (ShortScoreDenominator.z N) h)≤ShortScoreDenominator.U N 2048 →
    FifthRadialDensity.gap ⌊X⌋₊ f.toFit.x≤100*ShortScoreDenominator.R N+4 →
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    |proxy N h X C m-d|≤ε*d := by
  let η:=min (ε/4) (1/256)
  have ηp : 0<η := lt_min (by positivity) (by norm_num)
  have η4 : η≤ε/4 := min_le_left _ _
  have η1 : η≤1 := (min_le_right _ _).trans (by norm_num)
  filter_upwards [ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one,
    ShortDescent.fifthAllScores rh 2048 1 η (by norm_num) zero_lt_one ηp,
    FifthRadialDensity.fittedDensity rh C 4 η Cp.le (by norm_num) ηp,
    FifthRetainedPair.meshPositive C Cp]
    with N cells scores density mp
  intro h k X w f m X0 inside retained gap d
  obtain ⟨xp,_lp,lo,hi,sl,su,hn,_prd,wid⟩ := cells _ _ _ _ _ _ _
    f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height f.lo f.hi f.stepMin f.stepMax
  rw [←f.len] at sl su wid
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
  let p := ContentProjection.mean (ContentProjection.cell f.toFit.x w.len h)
    (fun n => n.gcd Q) (ScalarPopulations.ordinary (childY N)) s
  have est := scores f.toFit.x w.len h s xp f.hp hn lo hi wid sl su (Nat.gcd_dvd_right _ _) retained
  change |p/f.toFit.d-1|≤η at est
  have dp : 0<f.toFit.d := div_pos (SmoothRatios.positive (by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  have val : v=p := by
    change min (if s≤ShortScoreDenominator.U N 2048 then p else 0) (2*f.toFit.d)=p
    have clip : p≤2*f.toFit.d := (div_le_iff₀ dp).mp (by linarith only [(abs_le.mp est).2,η1])
    rw [if_pos retained,min_eq_left clip]
  have b := typical gap
  change |f.toFit.d/d-1|≤η at b
  have bigX : 0<⌊X⌋₊ := by
    have low := (mem_Ioc.mp inside).1.le
    change 0<f.toFit.x at xp
    rw [f.lower] at xp
    have up := (mem_Ioc.mp inside).2.trans (by
      have z := Nat.floor_mono (down X0 mp (Nat.zero_le f.i))
      simpa only [node,level,pow_zero,div_one] using z)
    exact xp.trans_le (low.trans up)
  have positive : 0<d := div_pos (SmoothRatios.positive (by exact_mod_cast bigX)) (Nat.cast_pos.mpr bigX)
  have br := combine ηp.le η1 est b
  rw [show p/f.toFit.d*(f.toFit.d/d)-1=(p-d)/d by field_simp [dp.ne',positive.ne'],
    abs_div,abs_of_pos positive] at br
  rw [val]
  exact ((div_le_iff₀ positive).mp br).trans (mul_le_mul_of_nonneg_right (by linarith only [η4,ep]) positive.le)

open private logGap from FifthOwnProxy

theorem point (rh : RiemannHypothesis) (C ε : ℝ) (Cp : 0<C) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (q h b : ℕ) (t : ℝ),0<q → q≤2*childY N*(parentV N)^2 →
    0<h → (parentV N:ℝ)/2≤b → b≤parentV N → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    ∀m : ℕ,
      m.gcd (DeterminantExceptions.modulus (ShortScoreDenominator.z N) h)≤ShortScoreDenominator.U N 2048 →
      X/(childY N:ℝ)^C<m → X/exp (100*ShortScoreDenominator.R N)<m → (m:ℝ)≤X →
      |proxy N h X C m-d|≤ε*d := by
  filter_upwards [fitted rh C ε Cp ep,meshFit C Cp,FifthRetainedPair.allWidths C Cp,
    meshRoom C Cp,ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one]
    with N law make widths room cells
  intro q h b t qp qMax hp strip box t0 t1 height X d m score base small large
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    positivity
  have yp : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  obtain ⟨_,low,high⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<mesh N C := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le low
  have r1 : mesh N C≤1 := high.trans room.2.1
  have active : ∃i<bins N C,m∈block X (mesh N C) i := by
    apply (covers X0 rp _ _).mpr
    have bottom := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).1
    constructor
    · apply (Nat.floor_lt (div_nonneg X0 (pow_nonneg (by linarith only [rp]) _ ) : 0≤level X (mesh N C) (bins N C))).mpr
      change level X (mesh N C) (bins N C)<(m:ℝ)
      exact lt_of_eq_of_lt bottom base
    · simp only [node,level,pow_zero,div_one]
      exact (Nat.le_floor large)
  obtain ⟨i,ii,inside⟩ := active
  have det : q*1≤2*childY N*(parentV N)^2 := by simpa only [mul_one] using qMax
  have wide:=widths q h b 1 t qp hp Nat.one_pos strip box det t0 t1 height i ii
  let w : SignedCellTransport.Window 1 := ⟨fun _=>0,h*1,by omega,node X (mesh N C) (i+1)+1,
    length X (mesh N C) i,wide,1,by decide,0,1,by norm_num⟩
  obtain ⟨f,lo,fq,fb,ft⟩:=make q h b 1 t qp hp Nat.one_pos strip box det t0 t1 height i ii w rfl rfl rfl
  let cell : RadialCell N h X C w := ⟨f,i,ii,lo,rfl,by rw [fq,fb,ft]⟩
  have lf : f.x=node X (mesh N C) (i+1) := lo
  have xp := (cells _ _ _ _ _ _ _ f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height
    f.lo f.hi f.stepMin f.stepMax).1
  change 0<f.x at xp
  rw [lf] at xp
  have gap := logGap X0 rp r1 xp inside small
  exact law h 1 X w cell m X0 inside score (lf.symm ▸ gap)

end FifthTopProxyTypical
#print axioms FifthTopProxyTypical.point
