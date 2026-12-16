module

public import FifthChildRadial

@[expose] public section

/-! Astra 6.2. The signed ordinary pair on the actual untagged child Gaussian law. -/
noncomputable section
namespace FifthChildSignedPair
universe u
open Filter Real Finset IntegerInputScales FifthWindowCase FifthChildAlgebra
open SignedCellTransport CoefficientCellLaw BinaryCoefficientLaw PhysicalCoefficientGrid CoefficientPhaseLattice CoefficientRectangles
open scoped Topology BigOperators Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

def eta (N : ℕ) := exp (-(ShortDescent.meshCost N))
def depth (N : ℕ) (C : ℝ) := C*log (cutoff N:ℝ)
def mesh (N : ℕ) (C : ℝ) := ShortScorePhysicalWidth.relativeStep (depth N C) (eta N)
def bins (N : ℕ) (C : ℝ) := ShortScorePhysicalWidth.steps (depth N C) (eta N)

def ordinary (N : ℕ) := ScalarPopulations.ordinary (cutoff N)
def blockResidual (N h : ℕ) (X C : ℝ) (i m : ℕ) :=
  let x := PhysicalGeometricCells.node X (mesh N C) (i+1)
  let len := PhysicalGeometricCells.length X (mesh N C) i
  let d := FifthChildRadial.ρ N x
  ordinary N m-FifthPhaseDiscrepancy.clippedOrdinary N 2048 (cutoff N) x len h d m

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
  let o := PhysicalSignedPhase.Test.ordinary (y:=cutoff N)
  have f := o.unit m
  change 0≤ordinary N m ∧ ordinary N m≤1 at f
  unfold residual
  split
  · rename_i hit
    let i := Classical.choose hit
    let x := PhysicalGeometricCells.node X (mesh N C) (i+1)
    let len := PhysicalGeometricCells.length X (mesh N C) i
    let d := FifthChildRadial.ρ N x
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
    0≤f.toFit.d ∧ 0<FifthChildRadial.ρ N ⌊X⌋₊ ∧
    f.toFit.d≤(D N)^(64*(C+2)+1)*FifthChildRadial.ρ N ⌊X⌋₊ := by
  filter_upwards [FifthChildRadial.fittedDensity rh C 0 1 C0 le_rfl zero_lt_one,
    retainedCell C 1 C0 zero_lt_one] with N ratio cells
  intro h k X w f
  have z := (ratio _ _ _ _ _ _ _ f.qp f.hp f.kp f.qY f.strip f.box f.det f.slope0 f.slope1 f.height
    f.lo f.hi f.stepMin f.stepMax).1
  rw [f.radius] at z
  have xp := (cells _ _ _ _ _ _ _ f.qp f.hp f.kp f.qY f.strip f.box f.slope0 f.slope1 f.height f.det
    f.lo f.hi f.stepMin f.stepMax).1
  have xle := Nat.floor_mono (f.hi.trans_eq f.radius)
  have posX := xp.trans_le xle
  have pos : 0<FifthChildRadial.ρ N ⌊X⌋₊ := by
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
  filter_upwards [FifthChildAlgebra.meshRoom C Cp] with N room
  exact (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le
    (ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2).2.1

set_option maxHeartbeats 2000000 in
/-- For any disjoint union of the actual reflected mesh rectangles, the
global, partner-independent residual obeys the original conditioned
coefficient expectation bound. The two explicit additional terms are
the omitted physical probability and the Gaussian kernel distortion. -/
theorem underOriginalGaussian (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (ι : Type u) (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), g.width≤childV N →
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
      ≤ FifthChildRadial.ρ N ⌊X⌋₊*FifthChildRadial.ρ N ⌊Y⌋₊*exp (-(78*ShortDescent.rate N))
        +outside+((1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1) := by
  filter_upwards [FifthChildAlgebra.gaussian rh grh C Cp.le,densityAtAnchor rh C Cp.le,
    anchorPrice C Cp.le,meshPositive C Cp,geometry] with N box density price mes geo
  intro ι g n r a form width unit₁ unit₂ slope₁ slope₂ gap X Y Xp Yp S I J lc rc sizes G dis w F outside
  let f := residual N a.h.natAbs X C
  let v := residual N a.h'.natAbs Y C
  let b := (D N)^(64*(C+2)+1)
  let dx := FifthChildRadial.ρ N ⌊X⌋₊
  let dy := FifthChildRadial.ρ N ⌊Y⌋₊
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

/-- The widths required by the integer interval constructor hold for
every radial bin with the actual coefficient periods. -/
theorem allWidths (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ), 0<q → 0<h → 0<k → q≤childY N → (childV N:ℝ)/2≤b → b≤childV N →
    q*k≤2*(childV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    ∀i<bins N C,2*(h*k)≤PhysicalGeometricCells.length X (mesh N C) i := by
  filter_upwards [FifthChildAlgebra.meshRoom C Cp,retainedCell C 1 Cp.le zero_lt_one]
    with N room cost
  intro q h b k t qp hp kp qY strip box det t0 t1 height X i ii
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  obtain ⟨_,small,big⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<mesh N C := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le small
  let l := PhysicalGeometricCells.level X (mesh N C) (i+1)
  have low := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).2 i ii
  have upper := PhysicalGeometricCells.down X0 rp (Nat.zero_le (i+1))
  have up : l≤X := by simpa only [l,PhysicalGeometricCells.level,pow_zero,div_one] using upper
  have lo : X/(2*(cutoff N:ℝ)^C)≤l := (div_le_div_of_nonneg_left X0 (rpow_pos_of_pos yp C)
    (le_mul_of_one_le_left (rpow_nonneg yp.le C) (by norm_num : (1:ℝ)≤2))).trans low
  have id : PhysicalGeometricCells.length X (mesh N C) i=ShortScorePhysicalWidth.integerLength l (mesh N C) := by
    dsimp only [PhysicalGeometricCells.length,PhysicalGeometricCells.node,ShortScorePhysicalWidth.integerLength,l]
    rw [PhysicalGeometricCells.edge (X:=X) rp i,mul_comm (1+mesh N C)]
  rw [id]
  exact (cost q h b k t l _ qp hp kp qY strip box t0 t1 height det lo up small big).2.2.2.2.2.2.2.2.2.2.1

/-- Deterministically realizing the partner-independent residual on a
requested signed window of the actual equal-log mesh. -/
theorem meshCell (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ), 0<q → 0<h → 0<k → q≤childY N → (childV N:ℝ)/2≤b → b≤childV N →
    q*k≤2*(childV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    ∀i<bins N C,∀w : Window k,w.start=PhysicalGeometricCells.node X (mesh N C) (i+1)+1 →
      w.len=PhysicalGeometricCells.length X (mesh N C) i → w.period=h*k → Nonempty (RadialCell N h X C w) := by
  filter_upwards [FifthChildAlgebra.meshFit C Cp] with N fit
  intro q h b k t qp hp kp qY strip box det t0 t1 height X i ii w start length period
  obtain ⟨f,atX,fq,fb,ft⟩ := fit q h b k t qp hp kp qY strip box det t0 t1 height i ii w start length period
  exact ⟨⟨f,i,ii,atX,length,by rw [fq,fb,ft]⟩⟩

private theorem posCast (z : ℤ) (zp : 0<z) : (z.natAbs:ℝ)=(z:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr zp)]

theorem wholeMesh (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), n+2=mainDegree N → r.q.natAbs≤childY N →
    g.width=(childV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (childV N:ℝ)/2≤(g.b:ℝ) → (childV N:ℝ)/2≤(g.B:ℝ) →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    let s := (g.a:ℝ)/g.b
    let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n r
    let ax := X g n r a j
    let ay := Y g n r a j
    let A := FifthRadialDensity.outerWidth N ax.width
    let B := FifthRadialDensity.outerWidth N ay.width
    |ax.center|≤A/2 → |ay.center|≤B/2 →
    let f := tests g n r a (residual N a.h.natAbs A C) (residual N a.h'.natAbs B C)
    let omitted := PhysicalPairOmission.outside g n r a (N.size:ℝ)
        (FifthChildRadial.lowRadius N C ax.width) (FifthChildRadial.lowRadius N C ay.width)
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g) (allowed g n r) f|
       ≤ FifthChildRadial.ρ N ⌊A⌋₊*FifthChildRadial.ρ N ⌊B⌋₊*exp (-(78*ShortDescent.rate N))+
         PhysicalGaussianTails.odds (weight g n r a) omitted+exp (-(FifthRadialDensity.stripDebt N+H N))/16 := by
  filter_upwards [underOriginalGaussian rh grh C Cp,allWidths C Cp,meshCell C Cp,
    FifthChildAlgebra.meshRoom C Cp,FifthRetainedPair.gaussianDebtsNarrow,eventually_gt_atTop (0:ℕ),actualRanges] with N joint wide cell room prices np ranges
  intro g n r a form degree qY box sigma unit₁ unit₂ strip₁ strip₂ height₁ height₂ s t s0 s1 t0 t1 gap j ax ay A B center₁ center₂ f omitted
  let q := r.q.natAbs
  let k := r.k.natAbs
  have qp := Int.natAbs_pos.mpr r.qpos.ne'
  have hp := Int.natAbs_pos.mpr a.hpos.ne'
  have hp' := Int.natAbs_pos.mpr a.h'pos.ne'
  have kp := Int.natAbs_pos.mpr (kNonzero g n r)
  have det : q*k≤2*(childV N)^2 := fullDeterminantSize g n r (childV N) box.le
  have lo₁ : (childV N:ℝ)/2≤g.b.natAbs := by rw [posCast g.b a.bpos];exact strip₁
  have lo₂ : (childV N:ℝ)/2≤g.B.natAbs := by rw [posCast g.B a.Bpos];exact strip₂
  have ub₁ : g.b.natAbs≤childV N := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bb)
  have ub₂ : g.B.natAbs≤childV N := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bB)
  have e₁ : ShortScorePhysicalWidth.outer N q a.h.natAbs g.b.natAbs s=A :=
    FifthSeparatedPair.extent N n g r.q a.h g.b s r.qpos a.hpos a.bpos degree sigma
  have e₂ : ShortScorePhysicalWidth.outer N q a.h'.natAbs g.B.natAbs t=B :=
    FifthSeparatedPair.extent N n g r.q a.h' g.B t r.qpos a.h'pos a.Bpos degree sigma
  have sizePos : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Ap : 0<A := mul_pos (mul_pos (by norm_num) (pow_pos sizePos 11)) ax.wp
  have Bp : 0<B := mul_pos (mul_pos (by norm_num) (pow_pos sizePos 11)) ay.wp
  have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sU := s1.trans (show (11/12:ℝ)≤1 by norm_num)
  have tU := t1.trans (show (11/12:ℝ)≤1 by norm_num)
  have w₁ := wide q _ _ k s qp hp kp qY lo₁ ub₁ det s0 sU height₁
  have w₂ := wide q _ _ k t qp hp' kp qY lo₂ ub₂ det t0 tU height₂
  dsimp only at w₁ w₂
  rw [e₁] at w₁
  rw [e₂] at w₂
  let L : FifthMeshCover.Mesh (a.h.natAbs*k) := ⟨A,cutoff N,C,eta N,Ap.le,yp,room.1,room.2.1,room.2.2,fun i => w₁ i i.isLt⟩
  let V : FifthMeshCover.Mesh (a.h'.natAbs*k) := ⟨B,cutoff N,C,eta N,Bp.le,yp,room.1,room.2.1,room.2.2,fun i => w₂ i i.isLt⟩
  let ι := L.Slot×V.Slot
  let I := fun z : ι => L.chart z.1
  let J := fun z : ι => V.chart z.2
  have lcell := cell q _ _ k s qp hp kp qY lo₁ ub₁ det s0 sU height₁
  have rcell := cell q _ _ k t qp hp' kp qY lo₂ ub₂ det t0 tU height₂
  dsimp only at lcell rcell
  rw [e₁] at lcell
  rw [e₂] at rcell
  let left (i : ι) := Classical.choice (lcell i.1.1 i.1.1.isLt (leftWindow g n r a (I i)) rfl rfl rfl)
  let right (i : ι) := Classical.choice (rcell i.2.1 i.2.1.isLt (rightWindow g n r a (J i)) rfl rfl rfl)
  have sizes (i : ι) (_ : i∈(univ : Finset ι)) :
      A=8*(N.size:ℝ)^11*(leftWindow g n r a (I i)).width ∧ |(leftWindow g n r a (I i)).center|≤A ∧
      B=8*(N.size:ℝ)^11*(rightWindow g n r a (J i)).width ∧ |(rightWindow g n r a (J i)).center|≤B :=
    ⟨rfl,center₁.trans (half_le_self Ap.le),rfl,center₂.trans (half_le_self Bp.le)⟩
  have dis : Set.PairwiseDisjoint (Set.univ : Set ι)
      (fun i => PhysicalCellCover.ground g n r a (I i) (J i)) := by
    change Set.PairwiseDisjoint (Set.univ : Set (L.Slot × V.Slot)) (FifthMeshCover.rectangle g n r a L V)
    exact FifthMeshCover.groundDisjoint g n r a L V
  have actual := joint ι g n r a form box.le unit₁ unit₂ (by rwa [abs_of_nonneg s0]) (by rwa [abs_of_nonneg t0])
    gap A B Ap Bp univ I J left right sizes (by simpa only [coe_univ] using dis)
  let w := weight g n r a
  let Z := FifthMeshCover.rectangles g n r a L V
  let outside := (∑'p : {p // p∉Z},w p.val)/(∑'p,w p)
  have k1 : (1:ℝ)≤N.size := by exact_mod_cast (Nat.size_pos.mpr np)
  have grow := pow_le_pow_right₀ k1 (by norm_num : 1≤11)
  rw [pow_one] at grow
  have radius (z : ℝ) (zp : 0≤z) : (N.size:ℝ)*z≤8*(N.size:ℝ)^11*z/2 := by
    have m := mul_le_mul_of_nonneg_right grow zp
    have b := mul_nonneg (pow_nonneg (Nat.cast_nonneg N.size : (0:ℝ)≤N.size) 11) zp
    linarith only [m,b]
  have cheap (z : ℝ) (zp : 0≤z) : z/(cutoff N:ℝ)^C≤2*z/(cutoff N:ℝ)^C := by
    apply div_le_div_of_nonneg_right _ (rpow_nonneg yp.le C)
    linarith only [zp]
  have ws := PhysicalCoefficientLaw.facts g n r a
  have covers (p : Tags g n r) (no : p∉Z) : p∈omitted :=
    FifthMeshCover.outsideOfMissing g n r a L V p center₁ (radius _ ax.wp.le) center₂ (radius _ ay.wp.le)
      (cheap A Ap.le) (cheap B Bp.le) no
  have charge := PhysicalPairOmission.complement w (fun _ => (exp_pos _).le) ws.1 ws.2 Z omitted covers
    (le_refl (PhysicalGaussianTails.odds w omitted))
  have comp : outside≤PhysicalGaussianTails.odds w omitted := (div_le_iff₀ ws.2).mpr charge
  have tilt := (prices g n degree (box.le.trans (Nat.cast_le.mpr ranges.widthHigh)) sigma).2
  exact actual.trans (add_le_add (add_le_add_right comp _) tilt)

theorem anchorFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀(q h b k : ℕ) (t : ℝ),0<q → 0<h → 0<k → q≤childY N → (childV N:ℝ)/2≤b → b≤childV N →
    q*k≤2*(childV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    exp (-(2048*H N))≤FifthChildRadial.ρ N ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊ := by
  filter_upwards [retainedCell 0 1 le_rfl zero_lt_one,densityFloor rh]
    with N cells floor
  intro q h b k t qp hp kp qY strip box det t0 t1 height
  let X := ShortScorePhysicalWidth.outer N q h b t
  let r := exp (-(ShortDescent.meshCost N))
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have lo : X/(2*(cutoff N:ℝ)^(0:ℝ))≤X := by rw [rpow_zero,mul_one];linarith only [X0]
  have rs : r/3≤r := by linarith only [(exp_pos (-(ShortDescent.meshCost N))).le]
  obtain ⟨xp,_,_,xl,xh,_⟩ := cells q h b k t X r qp hp kp qY strip box t0 t1
    height det lo le_rfl rs le_rfl
  exact floor _ xp xl xh

theorem absorbOmitted {x y h R : ℝ} (h0 : 0≤h) (R1 : 1≤R) (dx : exp (-(2048*h))≤x) (dy : exp (-(2048*h))≤y) :
    let debt := 4096*h+80*R+h
    x*y*exp (-(78*R))+(exp (-debt)/2+exp (-debt))+exp (-debt)/16≤x*y*exp (-(77*R)) := by
  intro debt
  have yn := (exp_pos _).le.trans dy
  have prod := mul_le_mul dx dy (exp_pos _).le ((exp_pos _).le.trans dx)
  rw [←exp_add,show -(2048*h)+ -(2048*h)= -(4096*h) by ring] at prod
  have pay : exp (-debt)≤x*y*exp (-(80*R)) := by
    have e := exp_le_exp.mpr (show -debt≤ -(4096*h)+ -(80*R) by dsimp only [debt];linarith only [h0])
    rw [exp_add] at e
    exact e.trans (mul_le_mul_of_nonneg_right prod (exp_pos _).le)
  have squeeze (j k : ℝ) (gap : 1≤(j-k)*R) :
      2*exp (-(j*R))≤exp (-(k*R)) := by
    have e : 2≤exp ((j-k)*R) := by linarith only [gap,add_one_le_exp ((j-k)*R)]
    exact (mul_le_mul_of_nonneg_right e (exp_pos (-(j*R))).le).trans_eq (by rw [←exp_add];congr 1;ring)
  have xy := mul_nonneg ((exp_pos _).le.trans dx) yn
  have e₁ := mul_le_mul_of_nonneg_left (squeeze 80 78 (by linarith only [R1])) xy
  have e₂ := mul_le_mul_of_nonneg_left (squeeze 78 77 (by linarith only [R1])) xy
  linarith only [pay,e₁,e₂,(exp_pos (-debt)).le]

set_option maxHeartbeats 1600000 in
/-- The entire original coefficient expectation at separated slopes on the fifth source. -/
theorem separated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), n+2=mainDegree N → r.q.natAbs≤childY N →
    g.width=(childV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (childV N:ℝ)/2≤(g.b:ℝ) → (childV N:ℝ)/2≤(g.B:ℝ) →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    let s := (g.a:ℝ)/g.b
    let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n r
    let ax := X g n r a j
    let ay := Y g n r a j
    let A := FifthRadialDensity.outerWidth N ax.width
    let B := FifthRadialDensity.outerWidth N ay.width
    |ax.center|≤A/2 → |ay.center|≤B/2 →
    let f := tests g n r a (residual N a.h.natAbs A C) (residual N a.h'.natAbs B C)
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g) (allowed g n r) f|
       ≤ FifthChildRadial.ρ N ⌊A⌋₊*FifthChildRadial.ρ N ⌊B⌋₊*exp (-(77*ShortDescent.rate N)) := by
  filter_upwards [wholeMesh rh grh C Cp,FifthChildRadial.actualOmitted C Cp,FifthRetainedPair.gaussianDebtsNarrow,
    anchorFloor rh,geometry,actualRanges] with N joint omitBound prices floor geo ranges
  intro g n r a form degree qY box sigma unit₁ unit₂ strip₁ strip₂ ht₁ ht₂ s t s0 s1 t0 t1 gap j ax ay A B center₁ center₂ f
  have raw := joint g n r a form degree qY box sigma unit₁ unit₂ strip₁ strip₂ ht₁ ht₂ s0 s1 t0 t1 gap center₁ center₂
  have outside := omitBound g n r a degree qY box sigma strip₁ strip₂ s0 s1 t0 t1 ht₁ ht₂
  have far := (prices g n degree (box.le.trans (Nat.cast_le.mpr ranges.widthHigh)) sigma).1
  have q := Int.natAbs_pos.mpr r.qpos.ne'
  have k := Int.natAbs_pos.mpr (kNonzero g n r)
  have det := fullDeterminantSize g n r (childV N) box.le
  have lo₁ : (childV N:ℝ)/2≤g.b.natAbs := by rw [posCast g.b a.bpos];exact strip₁
  have lo₂ : (childV N:ℝ)/2≤g.B.natAbs := by rw [posCast g.B a.Bpos];exact strip₂
  have ub₁ : g.b.natAbs≤childV N := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bb)
  have ub₂ : g.B.natAbs≤childV N := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←box];exact g.bB)
  have xf := floor _ _ _ _ s q (Int.natAbs_pos.mpr a.hpos.ne') k qY lo₁ ub₁ det s0 (s1.trans (by norm_num)) ht₁
  have yf := floor _ _ _ _ t q (Int.natAbs_pos.mpr a.h'pos.ne') k qY lo₂ ub₂ det t0 (t1.trans (by norm_num)) ht₂
  rw [FifthSeparatedPair.extent N n g r.q a.h g.b s r.qpos a.hpos a.bpos degree sigma] at xf
  rw [FifthSeparatedPair.extent N n g r.q a.h' g.B t r.qpos a.h'pos a.Bpos degree sigma] at yf
  have h0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have R1 : 1≤ShortDescent.rate N := one_le_rpow geo.1 (by norm_num)
  have total := outside.trans (add_le_add_left far _)
  exact raw.trans ((add_le_add_left (add_le_add_right total _) _).trans (absorbOmitted h0 R1 xf yf))

end FifthChildSignedPair
