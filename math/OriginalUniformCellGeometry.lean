module

public import OriginalUniformSignedScales
public import SignedPhysicalPlane
public import FifthFittedRectangle

@[expose] public section

/-! Astra 6.2. Native reflected geometry for the literal long-schedule
mesh. The radial width and progression margin are deterministic inputs
from the field, with independent radii for coverage and oscillation. -/
noncomputable section
namespace OriginalUniformCellGeometry

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open PhysicalSignedPartition PhysicalGeometricCells SignedCellTransport
open PositiveRetainedRectangle PhysicalPointTest
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open scoped Topology Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- Keep the divided determinant in the angular bound. This is the
period estimate used before any slope separation, so it also applies
to the nearly parallel positive pairs. -/
theorem periodAngle (g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root)
    (h : ℕ) (V : ℝ) (Vg : g.width≤V)
    (slope : |(g.a:ℝ)/g.b|≤11/12) (slope' : |(g.A:ℝ)/g.B|≤11/12) :
    ((h*root.k.natAbs:ℕ):ℝ)*(sinAngle g n)⁻¹≤8*(h:ℝ)*V^2/root.q.natAbs := by
  have b : 0<(g.b:ℝ) := Int.cast_pos.mpr a.bpos
  have B : 0<(g.B:ℝ) := Int.cast_pos.mpr a.Bpos
  let s := (g.a:ℝ)/g.b
  let t := (g.A:ℝ)/g.B
  let det := PairGeometry.det g.a g.b g.A g.B
  let q := root.q.natAbs
  let k := root.k.natAbs
  have det0 : det≠0 := g.distinct
  have realDet : (det:ℝ)≠0 := Int.cast_ne_zero.mpr det0
  have eq : t-s=-(det:ℝ)/((g.b:ℝ)*g.B) := by
    dsimp only [s,t,det,PairGeometry.det]
    push_cast
    field_simp [b.ne',B.ne']
    ring
  have st : s≠t := by
    intro same
    rw [same,sub_self] at eq
    exact (div_ne_zero (neg_ne_zero.mpr realDet) (mul_ne_zero b.ne' B.ne')) eq.symm
  have bound := EvaluationPlane.reciprocalSine n slope slope' st
  change (sinAngle g n)⁻¹≤8/|t-s| at bound
  rw [eq,abs_div,abs_neg,abs_of_pos (mul_pos b B),div_div_eq_mul_div] at bound
  have detAbs : |(det:ℝ)|=(q:ℝ)*k := by
    have p := congrArg Int.natAbs root.detEq
    rw [Int.natAbs_mul] at p
    rw [←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast p
  rw [detAbs] at bound
  have qP : 0<(q:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr root.qpos.ne')
  have kP : 0<(k:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root))
  have bV : (g.b:ℝ)≤V := ((le_abs_self _).trans g.bb).trans Vg
  have BV : (g.B:ℝ)≤V := ((le_abs_self _).trans g.bB).trans Vg
  have bb : (g.b:ℝ)*(g.B:ℝ)≤V^2 := by
    rw [pow_two]
    exact mul_le_mul bV BV B.le (b.le.trans bV)
  have h0 : 0<=(h:ℝ) := Nat.cast_nonneg h
  have good := mul_le_mul_of_nonneg_left bound (mul_nonneg h0 kP.le)
  have cancel : ((h:ℝ)*k)*(8*((g.b:ℝ)*g.B)/((q:ℝ)*k))=8*h*((g.b:ℝ)*g.B)/q := by
    field_simp [qP.ne',kP.ne'] <;> ring
  rw [cancel] at good
  rw [Nat.cast_mul]
  apply good.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bb (mul_nonneg (by norm_num) h0)) qP.le

structure Mesh (m : ℕ) (X r b : ℝ) where
  grid : Grid m
  outer : grid.X=X
  step : grid.r=r
  nonempty : 0<grid.J
  inner : (node grid.X grid.r grid.J:ℝ)≤2*b
  last : b≤level X r grid.J
  next : level X r (grid.J+1)<b
  cell : ∀i : Slot grid,
    b/2≤(node grid.X grid.r (i.1.val+1):ℝ) ∧
    0<(chart grid i).len ∧
    r/2≤((chart grid i).len:ℝ)/node grid.X grid.r (i.1.val+1) ∧
    ((chart grid i).len:ℝ)/node grid.X grid.r (i.1.val+1)≤2*r ∧
    ((chart grid i).start:ℝ)≤X ∧ ((chart grid i).len:ℝ)≤2*r*X

/-- The large determinant period fits even in the last retained bin.
The lower radial cutoff uses the current integer smooth alphabet. -/
theorem printedGrid (C Cg Cx κ : ℝ) (C1 : 1≤C) (Cg1 : 1≤Cg) (Cx0 : 0<Cx) (κ0 : 0<κ) :
    ∀ᶠ N : ℕ in atTop,∀ (e m : ℕ) (d X : ℝ),
    1≤d → d≤C*(D N)^(1/3:ℝ) → 0<m → 0<X →
    H N≤C*levelY e →
    κ*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e)≤log X-log (m:ℝ) →
    let r := exp (-(printedMeshCost N Cg d))
    let b := X/(((2^e:ℕ):ℝ)^Cx)
    0<r ∧ r≤1/2 ∧
    printedMeshCost N Cg d+Cx*levelY e+log 8≤κ*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e) ∧
    Nonempty (Mesh m X r b) := by
  let Q : ℝ := max 2 (max (8/κ+4) (2*Cx/κ+2*C/Cx))
  have top := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have Cp := zero_lt_one.trans_le C1
  have C0 := Cp.le
  filter_upwards [printedMeshRange C Cg C1 Cg1,geometry,top.eventually_ge_atTop Q]
    with N mesh g large
  intro e m d X d1 dU mp Xp yLow gap r b
  let a := (D N)^(1/3:ℝ)
  let Y := levelY e
  let W := ShortDescent.work N
  let cost := printedMeshCost N Cg d
  have ap : 0<a := rpow_pos_of_pos (zero_lt_one.trans_le g.1) _
  have Cmul : a≤C*a := le_mul_of_one_le_left ap.le C1
  have rp : 0<r := exp_pos _
  have en := mesh d a r d1 dU Cmul Cmul (div_le_self rp.le (by norm_num))
    (le_mul_of_one_le_left rp.le (by norm_num))
  have costA : cost≤a := by
    have t := neg_le_neg_iff.mp (exp_le_exp.mp en.1)
    change cost≤a^(3/5:ℝ) at t
    exact t.trans ((rpow_le_rpow_of_exponent_le (one_le_rpow g.1 (by norm_num))
      (by norm_num : (3/5:ℝ)≤1)).trans_eq (rpow_one a))
  have a2 : 2≤a := (le_max_left _ _).trans large
  have rHalf : r≤1/2 := en.2.trans (one_div_le_one_div_of_le (by norm_num) a2)
  have hA : a≤H N := le_mul_of_one_le_right ap.le g.2.1
  have hP := ap.trans_le hA
  have Yp : 0<Y := pos_of_mul_pos_right (hP.trans_le yLow) C0
  have yP : 0<(((2^e:ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yp := rpow_pos_of_pos yP Cx
  have bp : 0<b := div_pos Xp yp
  have angleCost : 2*Cx≤κ*a := by
    have k := (le_max_right _ _).trans ((le_max_right (2:ℝ) _).trans large)
    change 2*Cx/κ+2*C/Cx≤a at k
    have x := (div_le_iff₀ κ0).mp (show 2*Cx/κ≤a by
      linarith only [k,div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) C0) Cx0.le])
    linarith only [x]
  have room : 2≤(((2^e:ℕ):ℝ)^Cx) := by
    have k := (le_max_right _ _).trans ((le_max_right (2:ℝ) _).trans large)
    change 2*Cx/κ+2*C/Cx≤a at k
    have t : 2*C≤Cx*a := by
      rw [mul_comm Cx a]
      apply (div_le_iff₀ Cx0).mp
      linarith only [k,div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Cx0.le) κ0.le]
    apply (log_le_log_iff (by norm_num) yp).mp
    rw [log_rpow yP]
    change log 2≤Cx*Y
    have u := mul_le_mul_of_nonneg_left (hA.trans yLow) Cx0.le
    have z := le_of_mul_le_mul_left (show C*2≤C*(Cx*Y) by nlinarith only [u,t]) Cp
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),z]
  have upper : (1+r)*b≤X := by
    dsimp only [b]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ yp).2
    have atMost := mul_le_mul_of_nonneg_right (show 1+r≤2 by linarith only [rHalf]) Xp.le
    have endp := mul_le_mul_of_nonneg_left room Xp.le
    nlinarith only [atMost,endp]
  have price : cost+Cx*Y+log 8≤κ*(W+a*Y) := by
    have h := (le_max_left _ _).trans ((le_max_right (2:ℝ) _).trans large)
    change 8/κ+4≤a at h
    have ay0 : (8:ℝ)/κ≤a := by linarith only [h]
    have ay : 8≤κ*a := by rw [mul_comm κ a]; exact (div_le_iff₀ κ0).mp ay0
    have low := mul_le_mul_of_nonneg_right ay hP.le
    have aa := mul_le_mul_of_nonneg_left hA (show 0≤(8:ℝ) by norm_num)
    have costY := mul_le_mul_of_nonneg_right angleCost Yp.le
    have a1 : 1≤a := (by norm_num : (1:ℝ)≤2).trans a2
    change 8*H N≤κ*a*H N at low
    change _≤κ*(a*H N+a*Y)
    have b : cost+log 8≤κ*a*H N := by
      linarith only [costA,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),a1,aa,low]
    have y : Cx*Y≤κ*a*Y := by linarith only [costY,mul_nonneg Cx0.le Yp.le]
    rw [mul_add]
    linarith only [b,y,mul_assoc κ a (H N),mul_assoc κ a Y]
  have mp' : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have period : (8:ℝ)*m≤r*b := by
    apply (log_le_log_iff (mul_pos (by norm_num) mp') (mul_pos rp bp)).mp
    rw [log_mul (by norm_num) mp'.ne',log_mul rp.ne' bp.ne']
    change log 8+log (m:ℝ)≤log (exp (-cost))+log (X/(((2^e:ℕ):ℝ)^Cx))
    rw [log_exp,log_div Xp.ne' yp.ne',log_rpow yP]
    change _≤-cost+(log X-Cx*Y)
    change κ*(W+a*Y)≤log X-log (m:ℝ) at gap
    linarith only [price,gap]
  have space : 4≤r*b := (by have mm : (1:ℝ)≤m := Nat.one_le_cast.mpr mp;linarith only [mm] :
    (4:ℝ)≤8*(m:ℝ)).trans period
  obtain ⟨G,eX,eR,jp,small,last,next,width⟩ := SignedPhysicalPlane.retainedGridExact m X r b bp rp
    (rHalf.trans (by norm_num)) upper space period
  exact ⟨rp,rHalf,price,⟨⟨G,eX,eR,jp,small,last,next,width⟩⟩⟩

def isRadialStop (X r b : ℝ) (j : ℕ) := b≤level X r j ∧ level X r (j+1)<b

def radialCount (X r b : ℝ) : ℕ :=
  if h : ∃j,isRadialStop X r b j then Classical.choose h else 0

theorem radialCountAt {X r b : ℝ} {j : ℕ} (Xp : 0≤X) (rp : 0<r) (stop : isRadialStop X r b j) :
    radialCount X r b=j := by
  let h : ∃k,isRadialStop X r b k := ⟨j,stop⟩
  rw [radialCount,dif_pos h]
  let k := Classical.choose h
  have other : isRadialStop X r b k := Classical.choose_spec h
  change k=j
  by_contra! ne
  rcases lt_or_gt_of_ne ne with ht | ht
  · exact (not_lt_of_ge (stop.1.trans (down Xp rp ht))) other.2
  · exact (not_lt_of_ge (other.1.trans (down Xp rp ht))) stop.2

theorem Mesh.count {m : ℕ} {X r b : ℝ} (G : Mesh m X r b) :
    radialCount X r b=G.grid.J := by
  apply radialCountAt (G.outer ▸ G.grid.xp) (G.step ▸ G.grid.rp)
  exact ⟨G.last,G.next⟩

theorem windowOscillation {k : ℕ} (w : Window k) (kp : 0<k)
    (N : ℕ) (X r : ℝ) (r1 : r≤1)
    (extent : X=8*(N.size:ℝ)^11*w.width) (center : |w.center|≤X)
    (start : (w.start:ℝ)≤X) (len : (w.len:ℝ)≤2*r*X) :
    let δ := 16*(N.size:ℝ)^11*r
    PhysicalArithmeticRectangle.spread w≤δ ∧
      |PhysicalArithmeticRectangle.coordStart kp w|+δ≤32*(N.size:ℝ)^11 := by
  intro δ
  have spread : PhysicalArithmeticRectangle.spread w≤δ := by
    apply (div_le_iff₀ w.wp).mpr
    rw [extent] at len
    change (w.len:ℝ)≤16*(N.size:ℝ)^11*r*w.width
    linarith only [len]
  have ss := congrArg (fun i : ℤ => (i:ℝ)) w.unit
  push_cast at ss
  have sign : |(w.sign:ℝ)|=1 := by rw [←Real.sqrt_sq_eq_abs,pow_two,ss,Real.sqrt_one]
  have tri := abs_sub_le ((w.sign:ℝ)*w.start) 0 w.center
  rw [sub_zero,zero_sub,abs_neg,abs_mul,sign,one_mul,abs_of_nonneg (Nat.cast_nonneg w.start : (0:ℝ)≤w.start)] at tri
  have c : |PhysicalArithmeticRectangle.coordStart kp w|≤16*(N.size:ℝ)^11 := by
    change |((w.sign:ℝ)*w.start-w.center)/w.width|≤_
    rw [abs_div,abs_of_pos w.wp,div_le_iff₀ w.wp]
    linarith only [start,center,tri,extent]
  have d := mul_le_mul_of_nonneg_left r1
    (mul_nonneg (by norm_num : (0:ℝ)≤16) (pow_nonneg (Nat.cast_nonneg N.size) 11))
  have two : |PhysicalArithmeticRectangle.coordStart kp w|+δ≤32*(N.size:ℝ)^11 := by
    dsimp only [δ]
    linarith only [c,d]
  exact ⟨spread,two⟩

theorem chartBounds {m : ℕ} {X r b : ℝ} (G : Mesh m X r b) (i : Slot G.grid)
    (bp : 0<b) (rp : 0<r) :
    let x := node G.grid.X G.grid.r (i.1.val+1)
    let len := (chart G.grid i).len
    0<x ∧ 0<len ∧ log b-log 2≤log (x:ℝ) ∧ log (x:ℝ)≤log X ∧
    log (r*b)-log 4≤log (len:ℝ) ∧ ((x+len:ℕ):ℝ)≤X := by
  intro x len
  obtain ⟨lower,lp,ratio,_,_,_⟩ := G.cell i
  change b/2≤(x:ℝ) at lower
  have xr := (half_pos bp).trans_le lower
  have xp := Nat.cast_pos.mp xr
  have lo := log_le_log (half_pos bp) lower
  rw [log_div bp.ne' (by norm_num)] at lo
  have y := down G.grid.xp G.grid.rp (Nat.le_succ i.1.val)
  have inside : node G.grid.X G.grid.r (i.1.val+1)≤node G.grid.X G.grid.r i.1.val :=
    Nat.floor_mono y
  have sum : x+len=node G.grid.X G.grid.r i.1.val :=
    Nat.add_sub_of_le inside
  have outer : ((x+len:ℕ):ℝ)≤X := by
    rw [sum]
    have a := down G.grid.xp G.grid.rp (Nat.zero_le i.1.val)
    rw [show level G.grid.X G.grid.r 0=G.grid.X by simp [level]] at a
    exact ((Nat.floor_le (div_nonneg G.grid.xp
      (pow_nonneg (add_nonneg (by norm_num) G.grid.rp.le) _))).trans a).trans_eq G.outer
  have xX : (x:ℝ)≤X := (Nat.cast_le.mpr (Nat.le_add_right x len)).trans outer
  have lLo := (le_div_iff₀ xr).mp ratio
  have last : r*b/4≤(len:ℝ) := by
    have s := mul_le_mul_of_nonneg_left lower (half_pos rp).le
    nlinarith only [lLo,s]
  have loglen := log_le_log (div_pos (mul_pos rp bp) (by norm_num)) last
  rw [log_div (mul_pos rp bp).ne' (by norm_num)] at loglen
  exact ⟨xp,lp,lo,log_le_log xr xX,loglen,outer⟩

/-- Construct the scalar phase cell at an exact reflected chart.
The same constructor handles an ordinary test or a complete band.
The field's strict logarithmic progression margin is given before
radial trimming. -/
theorem phaseCell {k h K e : ℕ} {w : Window k} {m : ℕ} {X r b : ℝ}
    (G : Mesh m X r b) (i : Slot G.grid) (bp : 0<b) (rp : 0<r)
    (start : w.start=(chart G.grid i).start) (len : w.len=(chart G.grid i).len)
    (period : w.period=m) (step : m=h*k) (j : ℕ) (split : k=K*j)
    (cop : h.Coprime K) (supp : PhysicalPhases.supportedOn j h)
    (unit : ∀t,h.Coprime (w.residue t)) (o : Request e) (debt : ℝ)
    (margin : 32*debt+32*(log X-(log (r*b)-log 4))≤
      15*log X-33*log (m:ℝ)-15*log (PhysicalProgressionMargin.parent (test o):ℝ)) :
    ∃c : Cell w h K e,c.ask=o ∧ c.debt=debt ∧ c.x=node G.grid.X G.grid.r (i.1.val+1) := by
  let x := node G.grid.X G.grid.r (i.1.val+1)
  obtain ⟨xp,_,_,_,width,outer⟩ := chartBounds G i bp rp
  rw [←len] at width outer
  let trim := log X-log (w.len:ℝ)
  have s : w.start=x+1 := start
  have debtGood : 33*log ((w.period:ℝ)*1)-15*log X+
      15*log (PhysicalProgressionMargin.parent (test o):ℝ)+32*trim≤ -32*debt := by
    rw [mul_one,period]
    dsimp only [trim]
    linarith only [margin,width]
  have interval : log X-trim-log 1≤log (w.len:ℝ) := by dsimp only [trim];rw [log_one];linarith
  let c : Cell w h K e :=
    ⟨x,s,xp,period.trans step,j,split,cop,supp,unit,o,X,1,trim,debt,outer,le_rfl,interval,debtGood⟩
  exact ⟨c,rfl,rfl,rfl⟩

/-- Pay the trimming inside the native spectral margin. The input
uses the endpoint and untrimmed phase period of the physical field. -/
theorem spectralGrid (C Cg Cx κ : ℝ) (C1 : 1≤C) (Cg1 : 1≤Cg) (Cx0 : 0<Cx) (κ0 : 0<κ) :
    ∀ᶠ N : ℕ in atTop,∀ (e m P : ℕ) (d X : ℝ),
    1≤d → d≤C*(D N)^(1/3:ℝ) → 0<m → 0<P → 0<X →
    H N≤C*levelY e →
    κ*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e)≤
      15*log X-33*log (m:ℝ)-15*log (P:ℝ) →
    let r := exp (-(printedMeshCost N Cg d))
    let b := X/(((2^e:ℕ):ℝ)^Cx)
    let debt := κ/64*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e)
    0<r ∧ r≤1/2 ∧ Nonempty (Mesh m X r b) ∧
    32*debt+32*(log X-(log (r*b)-log 4))≤
      15*log X-33*log (m:ℝ)-15*log (P:ℝ) := by
  filter_upwards [printedGrid C Cg Cx (κ/64) C1 Cg1 Cx0 (div_pos κ0 (by norm_num)),geometry]
    with N make g
  intro e m P d X d1 dU mp _pp Xp yL strict r b debt
  let a := (D N)^(1/3:ℝ)
  let Y := levelY e
  let W := ShortDescent.work N
  have ap : 0<a := rpow_pos_of_pos (zero_lt_one.trans_le g.1) _
  have hP : 0<H N := mul_pos ap (zero_lt_one.trans_le g.2.1)
  have Yp : 0<Y := pos_of_mul_pos_right (hP.trans_le yL) (zero_le_one.trans C1)
  have wp : 0<W := mul_pos ap hP
  have margin : κ/64*(W+a*Y)≤log X-log (m:ℝ) := by
    change κ*(W+a*Y)≤_ at strict
    nlinarith only [strict,log_natCast_nonneg m,log_natCast_nonneg P,mul_pos κ0 (add_pos wp (mul_pos ap Yp))]
  obtain ⟨rp,half,trim,G⟩ := make e m d X d1 dU mp Xp yL margin
  have yp : 0<(((2^e:ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bp : 0<b := div_pos Xp (rpow_pos_of_pos yp Cx)
  have charge : log X-(log (r*b)-log 4)≤debt := by
    rw [log_mul rp.ne' bp.ne']
    change log X-(log (exp (-(printedMeshCost N Cg d)))+log (X/(((2^e:ℕ):ℝ)^Cx))-log 4)≤debt
    rw [log_exp,log_div Xp.ne' (rpow_pos_of_pos yp Cx).ne',log_rpow yp]
    change log X-(-printedMeshCost N Cg d+(log X-Cx*Y)-log 4)≤κ/64*(W+a*Y)
    change printedMeshCost N Cg d+Cx*Y+log 8≤κ/64*(W+a*Y) at trim
    linarith only [trim,log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ)≤8)]
  have eq : 64*debt=κ*(W+a*Y) := by dsimp only [debt,W,a,Y];ring
  refine ⟨rp,half,G,?_⟩
  change 32*debt+32*(log X-(log (r*b)-log 4))≤_
  have s : 64*debt≤15*log X-33*log (m:ℝ)-15*log (P:ℝ) := eq ▸ strict
  linarith only [charge,s]

/-- The same comparison which produces the GRH exponent leaves enough
relative width for the integer phase denominator. The stronger bound
with the reciprocal sine can be decreased to the native integer period. -/
theorem scalarWidth {m P : ℕ} {X r b W aY : ℝ} (G : Mesh m X r b)
    (bp : 0<b) (rp : 0<r) (mp : 0<m) (W0 : 0≤W) (Y0 : 0≤aY)
    (margin : (W+aY)/10≤15*log X-33*log (m:ℝ)-15*log (P:ℝ))
    (trim : 32*((W+aY)/640)+32*(log X-(log (r*b)-log 4))≤
      15*log X-33*log (m:ℝ)-15*log (P:ℝ)) (i : Slot G.grid) :
    aY≤2048*log (((chart G.grid i).len:ℝ)/m) := by
  obtain ⟨_,lp,_,_,width,_⟩ := chartBounds G i bp rp
  rw [log_div (Nat.cast_pos.mpr lp).ne' (Nat.cast_pos.mpr mp).ne']
  have m0 := log_natCast_nonneg m
  have P0 := log_natCast_nonneg P
  linarith only [margin,trim,width,m0,P0,W0,Y0]

/-- The two coprime phase cells are read from the same divided
determinant and field form. Their native origins, including the two
reflections, are not selected separately. -/
theorem nativeCells (g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root)
    (form : PhysicalCommonContent.FieldForm g n root a)
    (ul : a.h.natAbs.Coprime a.x.natAbs) (ur : a.h'.natAbs.Coprime a.y.natAbs)
    (N e e' : ℕ) (o : Request e) (o' : Request e') (X₁ X₂ r₁ r₂ b₁ b₂ debt₁ debt₂ : ℝ)
    (G : Mesh (a.h.natAbs*root.k.natAbs) X₁ r₁ b₁)
    (G' : Mesh (a.h'.natAbs*root.k.natAbs) X₂ r₂ b₂)
    (bp₁ : 0<b₁) (bp₂ : 0<b₂) (rp₁ : 0<r₁) (rp₂ : 0<r₂) (r₁1 : r₁≤1) (r₂1 : r₂≤1)
    (left :
      32*debt₁+32*(log X₁-(log (r₁*b₁)-log 4))≤15*log X₁-
        33*log ((a.h.natAbs*root.k.natAbs:ℕ):ℝ)-15*log (PhysicalProgressionMargin.parent (test o):ℝ))
    (right :
      32*debt₂+32*(log X₂-(log (r₂*b₂)-log 4))≤15*log X₂-
        33*log ((a.h'.natAbs*root.k.natAbs:ℕ):ℝ)-15*log (PhysicalProgressionMargin.parent (test o'):ℝ))
    (ext₁ : ∀i, X₁=8*(N.size:ℝ)^11*(leftWindow g n root a (chart G.grid i)).width)
    (ext₂ : ∀i, X₂=8*(N.size:ℝ)^11*(rightWindow g n root a (chart G'.grid i)).width)
    (cent₁ : ∀i,|(leftWindow g n root a (chart G.grid i)).center|≤X₁)
    (cent₂ : ∀i,|(rightWindow g n root a (chart G'.grid i)).center|≤X₂) :
    ∃K j : ℕ,0<K ∧ root.k.natAbs=K*j ∧
      ∀i : Slot G.grid,∀i' : Slot G'.grid,
        let w := leftWindow g n root a (chart G.grid i)
        let w' := rightWindow g n root a (chart G'.grid i')
        let kp := Int.natAbs_pos.mpr (kNonzero g n root)
        let R := 32*(N.size:ℝ)^11
        let δ := 16*(N.size:ℝ)^11*r₁
        let δ' := 16*(N.size:ℝ)^11*r₂
        ∃c : Cell w a.h.natAbs K e,∃c' : Cell w' a.h'.natAbs K e',
          c.ask=o ∧ c'.ask=o' ∧ c.debt=debt₁ ∧ c'.debt=debt₂ ∧
          c.x=node G.grid.X G.grid.r (i.1.val+1) ∧ c'.x=node G'.grid.X G'.grid.r (i'.1.val+1) ∧
          PhysicalArithmeticRectangle.spread w≤δ ∧ |PhysicalArithmeticRectangle.coordStart kp w|+δ≤R ∧
          PhysicalArithmeticRectangle.spread w'≤δ' ∧ |PhysicalArithmeticRectangle.coordStart kp w'|+δ'≤R := by
  obtain ⟨K,j,Kp,split,cop,cop',supp,supp'⟩ := FifthFittedRectangle.sharedSplit g n root a form
  refine ⟨K,j,Kp,split,?_⟩
  intro i i' w w' kp R δ δ'
  obtain ⟨u₁,u₂⟩ := FifthSignedRectangle.nativeUnits g n root a (chart G.grid i) (chart G'.grid i') ul ur
  obtain ⟨c,ca,cd,cx⟩ := phaseCell G i bp₁ rp₁ (w:=w) rfl rfl rfl rfl j split cop supp u₁ o debt₁ left
  obtain ⟨c',ca',cd',cx'⟩ := phaseCell G' i' bp₂ rp₂ (w:=w') rfl rfl rfl rfl j split cop' supp' u₂ o' debt₂ right
  have h := G.cell i
  have h' := G'.cell i'
  obtain ⟨u,u'⟩ := windowOscillation w kp N X₁ r₁ r₁1
    (ext₁ i) (cent₁ i) h.2.2.2.2.1 h.2.2.2.2.2
  obtain ⟨v,v'⟩ := windowOscillation w' kp N X₂ r₂ r₂1
    (ext₂ i') (cent₂ i') h'.2.2.2.2.1 h'.2.2.2.2.2
  exact ⟨c,c',ca,ca',cd,cd',cx,cx',u,u',v,v'⟩

end OriginalUniformCellGeometry

#print axioms OriginalUniformCellGeometry.printedGrid
#print axioms OriginalUniformCellGeometry.windowOscillation
#print axioms OriginalUniformCellGeometry.chartBounds
#print axioms OriginalUniformCellGeometry.phaseCell
#print axioms OriginalUniformCellGeometry.spectralGrid
#print axioms OriginalUniformCellGeometry.scalarWidth
#print axioms OriginalUniformCellGeometry.Mesh.count
#print axioms OriginalUniformCellGeometry.nativeCells
#print axioms OriginalUniformCellGeometry.periodAngle
