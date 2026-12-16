module

public import FifthFittedRectangle
public import FifthRadialDensity
public import PhysicalPairResidual
public import GaussianErrorPrices

@[expose] public section

/-! Astra 6.2. A partner-independent scalar residual on the original
radius partition and its expectation on the root-conditioned coefficient law. -/
noncomputable section
namespace FifthRetainedPair
universe u
open Filter Real Finset IntegerInputScales FifthWindowCase FifthFittedRectangle
open SignedCellTransport CoefficientCellLaw BinaryCoefficientLaw PhysicalCoefficientGrid CoefficientPhaseLattice CoefficientRectangles
open scoped Topology BigOperators Classical

def eta (N : ℕ) := exp (-(ShortDescent.meshCost N))
def depth (N : ℕ) (C : ℝ) := C*log (childY N:ℝ)
def mesh (N : ℕ) (C : ℝ) := ShortScorePhysicalWidth.relativeStep (depth N C) (eta N)
def bins (N : ℕ) (C : ℝ) := ShortScorePhysicalWidth.steps (depth N C) (eta N)

def ordinary (N : ℕ) := ScalarPopulations.ordinary (childY N)
def blockResidual (N h : ℕ) (X C : ℝ) (i m : ℕ) :=
  let x := PhysicalGeometricCells.node X (mesh N C) (i+1)
  let len := PhysicalGeometricCells.length X (mesh N C) i
  let d := FifthRadialDensity.ρ N x
  ordinary N m-FifthPhaseDiscrepancy.clippedOrdinary N 2048 (childY N) x len h d m

/-- This function of one integer has no argument for the second point,
the divided determinant, its tags or the signs of either observation. -/
def residual (N h : ℕ) (X C : ℝ) (m : ℕ) :=
  if hit : ∃i<bins N C,m∈PhysicalGeometricCells.block X (mesh N C) i
  then blockResidual N h X C (Classical.choose hit) m else ordinary N m

theorem onBlock {N h i m : ℕ} {C X : ℝ} (X0 : 0≤X) (rp : 0<mesh N C)
    (ii : i<bins N C) (hit : m∈PhysicalGeometricCells.block X (mesh N C) i) :
    residual N h X C m=blockResidual N h X C i m := by
  have e : ∃j<bins N C,m∈PhysicalGeometricCells.block X (mesh N C) j := ⟨i,ii,hit⟩
  rw [residual,dif_pos e]
  have same : Classical.choose e=i := by
    by_contra ne
    exact Finset.disjoint_left.mp (PhysicalGeometricCells.disjoint X0 rp ne) (Classical.choose_spec e).2 hit
  rw [same]

theorem rangeUnit (N h : ℕ) (X C : ℝ) (m : ℕ) : |residual N h X C m|≤1 := by
  let o := PhysicalSignedPhase.Test.ordinary (y:=childY N)
  have f := o.unit m
  change 0≤ordinary N m ∧ ordinary N m≤1 at f
  unfold residual
  split
  · rename_i hit
    let i := Classical.choose hit
    let x := PhysicalGeometricCells.node X (mesh N C) (i+1)
    let len := PhysicalGeometricCells.length X (mesh N C) i
    let d := FifthRadialDensity.ρ N x
    have dn : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    let z := ShortScoreDenominator.z N
    let s := m.gcd (DeterminantExceptions.modulus z h)
    let U := ShortScoreDenominator.U N 2048
    let v := PhysicalSignedPhase.proxy o x len h z U d s
    have lo : 0≤v := PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ dn _
    have hi : v≤1 := by
      apply (min_le_left _ _).trans;split
      · exact PhysicalPhaseBudget.cap _ o.read zero_le_one (fun j => (o.unit j).2)
      · exact zero_le_one
    change |ordinary N m-v|≤1
    rw [abs_le]
    constructor <;> linarith only [f.1,f.2,lo,hi]
  · exact (abs_of_nonneg f.1).le.trans f.2

structure RadialCell (N h : ℕ) (X C : ℝ) {k : ℕ} (w : Window k) extends Fit N C w h where
  i : ℕ
  active : i<bins N C
  lower : toFit.x=PhysicalGeometricCells.node X (mesh N C) (i+1)
  length : w.len=PhysicalGeometricCells.length X (mesh N C) i
  radius : ShortScorePhysicalWidth.outer N toFit.q h toFit.b toFit.t=X

theorem cellAgreement {N h k : ℕ} {X C : ℝ} {w : Window k} (f : RadialCell N h X C w)
    (X0 : 0≤X) (rp : 0<mesh N C) {m : ℕ} (hm : m∈PhysicalPairResidual.interval w) :
    residual N h X C m=f.toFit.residual m := by
  have start := f.start
  change w.start=f.toFit.x+1 at start
  rw [f.lower] at start
  have edges := mem_Ico.mp hm
  rw [start,f.length] at edges
  have down := Nat.floor_mono (PhysicalGeometricCells.down X0 rp (Nat.le_succ f.i))
  change PhysicalGeometricCells.node X (mesh N C) (f.i+1)≤PhysicalGeometricCells.node X (mesh N C) f.i at down
  have inside : m∈PhysicalGeometricCells.block X (mesh N C) f.i := by
    change _∈Ioc _ _
    apply mem_Ioc.mpr
    dsimp only [PhysicalGeometricCells.length] at edges
    omega
  rw [onBlock X0 rp f.active inside]
  dsimp only [blockResidual,Fit.residual]
  rw [←f.lower,←f.length]
  rfl

theorem densityAtAnchor (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (h k : ℕ) (X : ℝ) (w : Window k) (f : RadialCell N h X C w),
    0≤f.toFit.d ∧ 0<FifthRadialDensity.ρ N ⌊X⌋₊ ∧
    f.toFit.d≤(D N)^(64*(C+2)+1)*FifthRadialDensity.ρ N ⌊X⌋₊ := by
  filter_upwards [FifthRadialDensity.fittedDensity rh C 0 1 C0 le_rfl zero_lt_one,
    ShortScorePhysicalWidth.fittedCells C 1 C0 zero_lt_one] with N ratio cells
  intro h k X w f
  have z := (ratio _ _ _ _ _ _ _ f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height
    f.lo f.hi f.stepMin f.stepMax).1
  rw [f.radius] at z
  have xp := (cells _ _ _ _ _ _ _ f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height
    f.lo f.hi f.stepMin f.stepMax).1
  have xle := Nat.floor_mono (f.hi.trans_eq f.radius)
  have posX := xp.trans_le xle
  have pos : 0<FifthRadialDensity.ρ N ⌊X⌋₊ := by
    apply div_pos _ (Nat.cast_pos.mpr posX)
    exact SmoothRatios.positive (by exact_mod_cast posX)
  have dn : 0≤f.toFit.d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨dn,pos,(div_le_iff₀ pos).mp z⟩

theorem anchorPrice (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    let D0 := (D N)^(64*(C+2)+1)
    74*D0^2*exp (-(79*ShortDescent.rate N))≤exp (-(78*ShortDescent.rate N)) := by
  let b := 64*(C+2)+1
  let k := 100+2*b
  have bp : 0<b := by dsimp only [b];linarith only [C0]
  have kp : 0<k := by dsimp only [k];linarith only [bp]
  filter_upwards [ShortDescent.logarithmBudget k kp.le 1 (by norm_num : (0:ℝ)<13/100),
    geometry,Ltop.eventually_ge_atTop 1] with N pay geo ll
  intro D0
  have dp := zero_lt_one.trans_le geo.1
  have ld : log (D N)≤L N := log_le_log dp (by change D N≤2*D N;linarith only [dp])
  have top := mul_le_mul_of_nonneg_left ld bp.le
  have power : 0<(D N)^b := rpow_pos_of_pos dp _
  have cap : 74*((D N)^b)^2≤exp (ShortDescent.rate N) := by
    apply (log_le_iff_le_exp (mul_pos (by norm_num : (0:ℝ)<74) (sq_pos_of_pos power))).mp
    rw [log_mul (by norm_num) (pow_ne_zero _ power.ne'),log_pow,log_rpow dp]
    push_cast
    rw [pow_one] at pay
    change (100+2*b)*L N≤ShortDescent.rate N at pay
    nlinarith only [top,pay,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<74)]
  exact (mul_le_mul_of_nonneg_right cap (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)

theorem meshPositive (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,0<mesh N C := by
  filter_upwards [FifthFittedRectangle.meshRoom C Cp] with N room
  exact (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le
    (ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2).2.1

set_option maxHeartbeats 2000000 in
/-- For any disjoint union of the actual reflected mesh rectangles, the
global, partner-independent residual obeys the original conditioned
coefficient expectation bound. The two explicit additional terms are
the omitted physical probability and the Gaussian kernel distortion. -/
theorem underOriginalGaussian (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (ι : Type u) (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), g.width≤parentV N →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    |(g.a:ℝ)/g.b|≤11/12 → |(g.A:ℝ)/g.B|≤11/12 →
    1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| →
    ∀ (X Y : ℝ), 0<X → 0<Y →
    ∀ (S : Finset ι) (I : ι → leftInterval g n r a) (J : ι → rightInterval g n r a)
    (lc : ∀i,RadialCell N a.h.natAbs X C (leftWindow g n r a (I i)))
    (rc : ∀i,RadialCell N a.h'.natAbs Y C (rightWindow g n r a (J i))),
    (∀i∈S,X=8*(N.size:ℝ)^11*(leftWindow g n r a (I i)).width ∧ |(leftWindow g n r a (I i)).center|≤X ∧
      Y=8*(N.size:ℝ)^11*(rightWindow g n r a (J i)).width ∧ |(rightWindow g n r a (J i)).center|≤Y) →
    let G := fun i => PhysicalCellCover.ground g n r a (I i) (J i)
    (S:Set ι).PairwiseDisjoint G →
    let w := PhysicalCoefficientGrid.weight g n r a
    let F := tests g n r a (residual N a.h.natAbs X C) (residual N a.h'.natAbs Y C)
    let outside := (∑'p : {p // p∉S.biUnion G},w p.val)/(∑'p,w p)
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g) (allowed g n r) F|
      ≤ FifthRadialDensity.ρ N ⌊X⌋₊*FifthRadialDensity.ρ N ⌊Y⌋₊*exp (-(78*ShortDescent.rate N))
        +outside+((1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1) := by
  filter_upwards [FifthFittedRectangle.gaussian rh grh C Cp.le,densityAtAnchor rh C Cp.le,
    anchorPrice C Cp.le,meshPositive C Cp,geometry] with N box density price mes geo
  intro ι g n r a form width unit₁ unit₂ slope₁ slope₂ gap X Y Xp Yp S I J lc rc sizes G dis w F outside
  let f := residual N a.h.natAbs X C
  let v := residual N a.h'.natAbs Y C
  let b := (D N)^(64*(C+2)+1)
  let dx := FifthRadialDensity.ρ N ⌊X⌋₊
  let dy := FifthRadialDensity.ρ N ⌊Y⌋₊
  have dx0 : 0≤dx := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have dy0 : 0≤dy := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have b0 : 0≤b := rpow_nonneg (zero_le_one.trans geo.1) _
  have bound (p : ℚ×ℚ) : |F p|≤1 := by
    change |f _*v _|≤1
    rw [abs_mul]
    exact (mul_le_mul (rangeUnit _ _ _ _ _) (rangeUnit _ _ _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply PhysicalCoefficientLaw.assembled g n r a S G dis F bound (by change 0≤dx*dy*_;positivity)
  · intro i ii
    let l := leftWindow g n r a (I i)
    let y := rightWindow g n r a (J i)
    let L := (lc i).toFit
    let V := (rc i).toFit
    let kp := Int.natAbs_pos.mpr (kNonzero g n r)
    obtain ⟨xe,xc,ye,yc⟩ := sizes i ii
    have cx := density _ _ X l (lc i)
    have cy := density _ _ Y y (rc i)
    have cell := box g n r a form width unit₁ unit₂ slope₁ slope₂ gap (I i) (J i) L V
      ((lc i).radius.trans xe) (xc.trans_eq (lc i).radius.symm) ((rc i).radius.trans ye) (yc.trans_eq (rc i).radius.symm)
    have prod := mul_le_mul cx.2.2 cy.2.2 cy.1 (mul_nonneg b0 dx0)
    have price₁ := mul_le_mul_of_nonneg_left prod (show 0≤74*exp (-(79*ShortDescent.rate N)) by positivity)
    have price₂ := mul_le_mul_of_nonneg_right price (mul_nonneg dx0 dy0)
    have localPrice : 74*L.d*V.d*exp (-(79*ShortDescent.rate N))≤dx*dy*exp (-(78*ShortDescent.rate N)) := by
      change L.d*V.d≤(b*dx)*(b*dy) at prod
      change 74*b^2*exp (-(79*ShortDescent.rate N))*(dx*dy)≤_ at price₂
      change 74*exp (-(79*ShortDescent.rate N))*(L.d*V.d)≤74*exp (-(79*ShortDescent.rate N))*((b*dx)*(b*dy)) at price₁
      linarith only [price₁,price₂]
    have mass : 0<∑p∈G i,w p := by
      apply sum_pos (fun _ _ => exp_pos _) ((GaussianCells.cellInhabited r.k.natAbs kp (l.side kp) (y.side kp)).image _)
    change |(∑ p∈G i,w p*tests g n r a L.residual V.residual (point g n r p))/(∑p∈G i,w p)|≤_ at cell
    rw [abs_div,abs_of_pos mass] at cell
    have localBound := (div_le_iff₀ mass).mp (cell.trans localPrice)
    have eq : ∀p∈G i,F (point g n r p)=tests g n r a L.residual V.residual (point g n r p) := by
      intro p hp
      have edges := PhysicalPairResidual.inIntervals kp l y hp
      have one := (matched g n r a (I i) (J i) f v p).2
      have two := (matched g n r a (I i) (J i) L.residual V.residual p).2
      change tests g n r a f v _=_
      rw [←one,←two]
      change f _*v _=L.residual _*V.residual _
      rw [show f _=L.residual _ from cellAgreement (lc i) Xp.le mes edges.1,
        show v _=V.residual _ from cellAgreement (rc i) Yp.le mes edges.2]
    have total := sum_congr (s₁:=G i) rfl (fun p hp => congrArg (fun z : ℝ => w p*z) (eq p hp))
    change |(∑p∈G i,w p*F (point g n r p))|≤_
    rw [total]
    exact localBound
  · exact le_of_eq (div_mul_cancel₀ _ (PhysicalCoefficientLaw.facts g n r a).2.ne').symm

/-- The true lift distortion and far Gaussian tail are negligible
even after dividing by both lower fifth-source reference densities. -/
theorem gaussianDebtsNarrow : ∀ᶠ N : ℕ in atTop,∀(g : Geometry) (n : ℕ),
    n+2=mainDegree N → g.width≤(parentV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    let debt := FifthRadialDensity.stripDebt N+H N
    64*GaussianSlice.tail (N.size:ℝ)≤exp (-debt)/2 ∧
      (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-debt)/16 := by
  have deg := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [geometry,deg,InputDegreeScale.logTop.eventually_ge_atTop 60000,
    eventually_gt_atTop (0:ℕ)] with N geo deg big np
  intro g n degree wid sd debt
  let t := (N.size:ℝ)
  let V := (parentV N:ℝ)
  let s := t^10/sqrt 6
  have tp : 0<t := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have dp := zero_lt_one.trans_le geo.1
  have lp := zero_lt_one.trans_le geo.2.1
  have cap := log_le_log (Nat.cast_pos.mpr np : (0:ℝ)<N) (show (N:ℝ)≤2^N.size by exact_mod_cast (Nat.lt_size_self N).le)
  rw [log_pow] at cap
  have lg2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ln : log (N:ℝ)≤t := by
    change log (N:ℝ)≤t*log 2 at cap
    exact cap.trans (le_of_sub_nonpos (by nlinarith only [mul_le_mul_of_nonneg_left lg2 tp.le]))
  have large : 60000≤t := big.trans ln
  have t1 : 1≤t := by linarith only [large]
  have id : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ lp.ne'
  have setD := le_mul_of_one_le_right dp.le geo.2.1
  rw [id] at setD
  have scaleD := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ)≤1)
  have rateD := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1)
  rw [rpow_one] at scaleD rateD
  have Hcap := mul_le_mul_of_nonneg_right scaleD lp.le
  change H N≤_ at Hcap
  rw [id] at Hcap
  have sp := rpow_pos_of_pos dp (1/3:ℝ)
  change (mainDegree N:ℝ)/(D N)^(1/3:ℝ)<1 at deg
  have dc := (div_lt_one sp).mp deg
  have nl : (n:ℝ)≤mainDegree N := by exact_mod_cast (show n≤mainDegree N by omega)
  have nT := nl.trans (dc.le.trans (scaleD.trans (setD.trans ln)))
  have cost : debt≤4200*t := by
    change 4096*H N+80*(D N)^(13/100:ℝ)+H N≤_
    linarith only [Hcap,rateD,setD,ln,tp]
  have dn : 0≤debt := by
    have x := mul_nonneg sp.le lp.le
    have y := rpow_nonneg dp.le (13/100:ℝ)
    change 0≤4096*H N+80*(D N)^(13/100:ℝ)+H N
    change 0≤H N at x
    linarith only [x,y]
  have sq6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have sq6U : sqrt (6:ℝ)≤3 := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have t2 := mul_le_mul_of_nonneg_left large tp.le
  have tpow := pow_le_pow_right₀ t1 (by norm_num : 2≤10)
  have sw : t≤s := (le_div_iff₀ sq6).mpr (by nlinarith only [t2,tpow,mul_le_mul_of_nonneg_left sq6U tp.le,tp])
  have pi1 := (by norm_num : (1:ℝ)≤3).trans Real.pi_gt_three.le
  have size := pow_le_pow_left₀ tp.le sw 2
  have thetaR := le_mul_of_one_le_left (sq_nonneg s) pi1
  have pi2 := le_mul_of_one_le_left (sq_nonneg t) pi1
  have nreal : 0≤(n:ℝ) := Nat.cast_nonneg _
  have lm := log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<1024) (add_pos_of_nonneg_of_pos nreal zero_lt_one))
  have log128 : Real.log (128:ℝ)≤127 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)]
  have sqt : 60000*t≤t^2 := by nlinarith only [t2]
  have far : debt+Real.log (128:ℝ)≤Real.pi*t^2/2 := by
    calc
      _ ≤ 4200*t+127 := add_le_add cost log128
      _ ≤ 60000*t/2 := by linarith only [large]
      _ ≤ t^2/2 := div_le_div_of_nonneg_right sqt (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right pi2 (by norm_num)
  have paid : debt+log (1024*((n:ℝ)+1))≤Real.pi*s^2 := by
    nlinarith only [cost,lm,nT,size,thetaR,t2,large]
  have Vp : 0<V := by simp only [V,parentV,Nat.cast_pow,Nat.cast_ofNat];positivity
  have sigma : s≤g.σ/(sqrt 6*g.width^2) := by
    have smaller := pow_le_pow_left₀ g.wp.le wid 2
    have exactScale : (V^2*t^10)/(sqrt 6*V^2)=s := by
      dsimp only [s]
      field_simp [Vp.ne',sq6.ne'] <;> ring
    rw [←exactScale,sd,ShortScorePhysicalWidth.sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg tp.le _))
      (mul_pos sq6 (sq_pos_of_pos g.wp)) (mul_le_mul_of_nonneg_left smaller sq6.le)
  have paid' := paid.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tp.trans_le sw).le sigma 2) Real.pi_pos.le)
  have lifted := GaussianErrorPrices.tilted n _ debt ((tp.trans_le sw).trans_le sigma) dn paid'
  have tail : GaussianSlice.tail t≤exp (-debt)/128 := by
    rw [←exp_log (by norm_num : (0:ℝ)<128),←exp_sub]
    exact exp_le_exp.mpr (by linarith only [far])
  constructor
  · linarith only [tail]
  · unfold BinaryCoefficientLaw.err
    exact lifted

theorem gaussianDebts : ∀ᶠ N : ℕ in atTop,∀(g : Geometry) (n : ℕ),
    n+2=mainDegree N → g.width=(parentV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    let debt := FifthRadialDensity.stripDebt N+H N
    64*GaussianSlice.tail (N.size:ℝ)≤exp (-debt)/2 ∧
      (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-debt)/16 := by
  filter_upwards [gaussianDebtsNarrow] with N bound
  exact fun g n hn hv hs => bound g n hn hv.le hs

/-- The widths required by the integer interval constructor hold for
every radial bin with the actual coefficient periods. -/
theorem allWidths (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ), 0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b → b≤parentV N →
    q*k≤2*childY N*(parentV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    ∀i<bins N C,2*(h*k)≤PhysicalGeometricCells.length X (mesh N C) i := by
  filter_upwards [FifthFittedRectangle.meshRoom C Cp,ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one,geometry]
    with N room cost geo
  intro q h b k t qp hp kp strip box det t0 t1 height X i ii
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have yp : 0<(childY N:ℝ) := by simp only [childY,Nat.cast_pow,Nat.cast_ofNat];positivity
  obtain ⟨_,small,big⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<mesh N C := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le small
  let l := PhysicalGeometricCells.level X (mesh N C) (i+1)
  have low := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).2 i ii
  have upper := PhysicalGeometricCells.down X0 rp (Nat.zero_le (i+1))
  have up : l≤X := by simpa only [l,PhysicalGeometricCells.level,pow_zero,div_one] using upper
  have lo : X/(2*(childY N:ℝ)^C)≤l := (div_le_div_of_nonneg_left X0 (rpow_pos_of_pos yp C)
    (le_mul_of_one_le_left (rpow_nonneg yp.le C) (by norm_num : (1:ℝ)≤2))).trans low
  have id : PhysicalGeometricCells.length X (mesh N C) i=ShortScorePhysicalWidth.integerLength l (mesh N C) := by
    dsimp only [PhysicalGeometricCells.length,PhysicalGeometricCells.node,ShortScorePhysicalWidth.integerLength,l]
    rw [PhysicalGeometricCells.edge (X:=X) rp i,mul_comm (1+mesh N C)]
  obtain ⟨_,lp,_,_,_,_,_,width,_⟩ := cost q h b k t l _ qp hp kp strip box det t0 t1
    (ShortScorePhysicalWidth.fieldStrip N h height) lo up small big
  rw [id]
  let len := ShortScorePhysicalWidth.integerLength l (mesh N C)
  have m : 0<((h*k:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have W1 : 1≤ShortScoreDenominator.W N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have r : log 2≤log ((len:ℝ)/(h*k:ℕ)) := by
    change 1*ShortScoreDenominator.W N≤log ((len:ℝ)/(h*k:ℕ)) at width
    linarith only [width,W1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have result := (le_div_iff₀ m).mp ((log_le_log_iff (by norm_num : (0:ℝ)<2)
      (div_pos (Nat.cast_pos.mpr lp) m)).mp r)
  exact_mod_cast result

/-- Deterministically realizing the partner-independent residual on a
requested signed window of the actual equal-log mesh. -/
theorem meshCell (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ), 0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b → b≤parentV N →
    q*k≤2*childY N*(parentV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    ∀i<bins N C,∀w : Window k,w.start=PhysicalGeometricCells.node X (mesh N C) (i+1)+1 →
      w.len=PhysicalGeometricCells.length X (mesh N C) i → w.period=h*k → Nonempty (RadialCell N h X C w) := by
  filter_upwards [FifthFittedRectangle.meshFit C Cp] with N fit
  intro q h b k t qp hp kp strip box det t0 t1 height X i ii w start length period
  obtain ⟨f,atX,fq,fb,ft⟩ := fit q h b k t qp hp kp strip box det t0 t1 height i ii w start length period
  exact ⟨⟨f,i,ii,atX,length,by rw [fq,fb,ft]⟩⟩

end FifthRetainedPair
#print axioms FifthRetainedPair.onBlock
#print axioms FifthRetainedPair.cellAgreement
#print axioms FifthRetainedPair.densityAtAnchor
#print axioms FifthRetainedPair.underOriginalGaussian
#print axioms FifthRetainedPair.gaussianDebts
