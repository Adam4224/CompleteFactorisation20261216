module

public import ShortDescent
public import FifthSignedRectangle

@[expose] public section

/-! Astra 6.2. The ordinary residual on a fitted fifth-source coefficient
rectangle. The inputs describe its grid, physical bounds and congruences. -/
noncomputable section
namespace FifthFittedRectangle
open Filter Real Finset IntegerInputScales FifthWindowCase
open SignedCellTransport CoefficientCellLaw BinaryCoefficientLaw PhysicalCoefficientGrid
open CoefficientPhaseLattice
open FifthSignedRectangle
open scoped Topology BigOperators Classical

/-- Geometric data for the actual rounded interval observed along one axis. -/
structure Fit (N : ℕ) (C : ℝ) {k : ℕ} (w : Window k) (h : ℕ) where
  q : ℕ
  b : ℕ
  t : ℝ
  l : ℝ
  step : ℝ
  qp : 0<q
  hp : 0<h
  kp : 0<k
  strip : (parentV N:ℝ)/2≤b
  box : b≤parentV N
  det : q*k≤2*childY N*(parentV N)^2
  slope0 : 0≤t
  slope1 : t≤1
  height : (h:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ)
  lo : ShortScorePhysicalWidth.outer N q h b t/(2*(childY N:ℝ)^C)≤l
  hi : l≤ShortScorePhysicalWidth.outer N q h b t
  stepMin : exp (-(ShortDescent.meshCost N))/3≤step
  stepMax : step≤exp (-(ShortDescent.meshCost N))
  start : w.start=⌊l⌋₊+1
  len : w.len=ShortScorePhysicalWidth.integerLength l step
  period : w.period=h*k

namespace Fit
variable {N k h : ℕ} {C : ℝ} {w : Window k}
def x (f : Fit N C w h) := ⌊f.l⌋₊
def d (f : Fit N C w h) := SmoothRatios.Ψ (childY N) f.x/f.x
def cap (f : Fit N C w h) :=
  let u := ShortDescent.index N f.x
  4*u^8*(8*u)^704*f.d
def residual (f : Fit N C w h) (n : ℕ) :=
  ScalarPopulations.ordinary (childY N) n-
    FifthPhaseDiscrepancy.clippedOrdinary N 2048 (childY N) f.x w.len h f.d n
end Fit

theorem oneAxis (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (k h K : ℕ) (w : Window k) (f : Fit N C w h),
    0<K → K∣k → h.Coprime K → K≤2*(parentV N)^2 →
    ∃ s : PhaseSide N 1 w h, s.x=f.x ∧ s.y=childY N ∧ s.d=f.d ∧
      s.residual 2048=f.residual ∧
      energy K (s.profile 2048 K)≤f.d^2*exp (-(79*ShortDescent.rate N)) ∧
      ∀t, ContentProjection.mean (ContentProjection.cell s.x w.len h)
       (fun n => n.gcd K) (ScalarPopulations.ordinary s.y) t≤f.cap := by
  filter_upwards [ShortScorePhysicalWidth.fittedCells C 1 C0 zero_lt_one,
    ShortScorePhysicalWidth.phaseSizes,ShortDescent.fifthDensityFloor rh,
    ShortDescent.fifthEnergyRate rh 1 zero_lt_one,ShortDescent.fifthFullContent rh]
    with N cells sizes density energyBound content
  intro k h K w f Kp dvd cop size
  obtain ⟨xp,lp,xl,xh,rl,rr,hn,full,unit⟩ :=
    cells f.q h f.b k f.t f.l f.step f.qp f.hp f.kp f.strip f.box f.det f.slope0 f.slope1 f.height f.lo f.hi f.stepMin f.stepMax
  rw [←f.len] at lp rl rr full unit
  obtain ⟨m,length,short⟩ := sizes f.q h k f.x w.len f.qp f.hp f.kp xp lp f.det f.height xl rl rr
  let s : PhaseSide N 1 w h :=
    ⟨f.x,childY N,f.d,f.start,f.period,short,xl,m,length,full,density _ xp xl xh⟩
  have wide := w.wide
  rw [f.period] at wide
  have wideK := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (Nat.le_of_dvd f.kp dvd))).trans wide
  refine ⟨s,rfl,rfl,rfl,rfl,?_,?_⟩
  · exact energyBound f.x w.len h K xp f.hp hn Kp size cop wideK xl xh unit rl rr
  · exact content f.x w.len h K xp f.hp hn Kp size cop wideK xl xh rl rr

set_option maxHeartbeats 1500000 in
/-- Signed ordinary residual in the genuine unweighted point sum. Both
one-coordinate determinant energies and phase errors are discharged. -/
theorem native (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r) (_form : PhysicalCommonContent.FieldForm g n r a)
    (K b : ℕ) (_Kp : 0<K) (_split : r.k.natAbs=K*b) (_size : K≤2*(parentV N)^2)
    (_cop₁ : a.h.natAbs.Coprime K) (_cop₂ : a.h'.natAbs.Coprime K)
    (_supp₁ : PhysicalPhases.supportedOn b a.h.natAbs) (_supp₂ : PhysicalPhases.supportedOn b a.h'.natAbs)
    (_unit₁ : a.h.natAbs.Coprime a.x.natAbs) (_unit₂ : a.h'.natAbs.Coprime a.y.natAbs)
    (I : leftInterval g n r a) (J : rightInterval g n r a)
    (L : Fit N C (leftWindow g n r a I) a.h.natAbs)
    (V : Fit N C (rightWindow g n r a J) a.h'.natAbs),
    let P := PhysicalCellCover.ground g n r a I J
    |(∑ p∈P,tests g n r a L.residual V.residual (CoefficientRectangles.point g n r p))/(P.card:ℝ)|
      ≤36*L.d*V.d*exp (-(79*ShortDescent.rate N)) := by
  filter_upwards [oneAxis rh C C0,FifthSignedRectangle.native grh 2048 1 (by norm_num) zero_lt_one,
    geometry] with N axis box geo
  intro g n r a form K b Kp split size cop₁ cop₂ supp₁ supp₂ unit₁ unit₂ I J L V P
  have dvd : K∣r.k.natAbs := ⟨b,split⟩
  obtain ⟨l,_,_,ld,leq,le,_⟩ := axis _ _ K _ L Kp dvd cop₁ size
  obtain ⟨v,_,_,vd,veq,ve,_⟩ := axis _ _ K _ V Kp dvd cop₂ size
  have cov := (box g n r a form K b Kp split cop₁ cop₂ supp₁ supp₂ unit₁ unit₂ I J l v _ _ le ve).2.2
  rw [leq,veq] at cov
  have lpos := (exp_pos _).le.trans l.density
  have vpos := (exp_pos _).le.trans v.density
  rw [ld] at lpos
  rw [vd] at vpos
  have rr : 0≤ShortDescent.rate N := rpow_nonneg (zero_le_one.trans geo.1) _
  have product := FifthSignedRectangle.fittedProduct L.d V.d _ lpos vpos rr
  unfold PhaseSide.error at cov
  rw [ld,vd] at cov
  exact cov.trans ((mul_le_mul_of_nonneg_left product (by norm_num : (0:ℝ)≤9)).trans_eq (by ring))

theorem meshRoom (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    let η := exp (-(ShortDescent.meshCost N))
    0<η ∧ η≤1 ∧ log (1+η)≤C*log (childY N:ℝ) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,ShortDescent.firstRange,grows.eventually_ge_atTop (64/C)] with N geo range big
  intro η
  have dp := zero_le_one.trans geo.1
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have scale0 : 0≤ShortDescent.scale N := rpow_nonneg dp _
  have lb := le_mul_of_one_le_right scale0 H1
  change ShortDescent.scale N≤ShortDescent.work N at lb
  change 64/C≤ShortDescent.scale N at big
  have Y : 64/C≤64*ShortDescent.smoothLog N := by linarith only [big,range.1,lb]
  have yid : log (childY N:ℝ)=ShortDescent.smoothLog N := by simp [childY,ShortDescent.smoothLog,log_pow]
  have m := (div_le_iff₀ Cp).mp Y
  have degree : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have ld : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [degree])
  have m0 : 0≤ShortDescent.meshCost N := by
    unfold ShortDescent.meshCost ShortDescent.rate
    positivity
  have ηp : 0<η := exp_pos _
  have η1 : η≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr m0)
  have p := log_le_sub_one_of_pos (by linarith only [ηp] : 0<1+η)
  rw [yid]
  exact ⟨ηp,η1,by linarith only [m,η1,p,mul_comm C (ShortDescent.smoothLog N)]⟩

/-- Every mesh cell with the indicated radial index is a fit, including
both reflected signs. This works with the full divided determinant period. -/
theorem meshFit (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ), 0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b → b≤parentV N →
    q*k≤2*childY N*(parentV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let η := exp (-(ShortDescent.meshCost N))
    let A := C*log (childY N:ℝ)
    let r := ShortScorePhysicalWidth.relativeStep A η
    ∀ i : ℕ, i<ShortScorePhysicalWidth.steps A η →
    ∀ w : Window k, w.start=PhysicalGeometricCells.node X r (i+1)+1 →
    w.len=PhysicalGeometricCells.length X r i → w.period=h*k →
    ∃ f : Fit N C w h, f.x=PhysicalGeometricCells.node X r (i+1) ∧
      f.q=q ∧ f.b=b ∧ f.t=t := by
  filter_upwards [meshRoom C Cp] with N room
  intro q h b k t qp hp kp strip box det t0 t1 height X η A r i ii w start len period
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have yp : 0<(childY N:ℝ) := by simp only [childY,Nat.cast_pow,Nat.cast_ofNat];positivity
  obtain ⟨_,small,big⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<r := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le small
  let l := PhysicalGeometricCells.level X r (i+1)
  have low := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).2 i ii
  have upper := PhysicalGeometricCells.down X0 rp (Nat.zero_le (i+1))
  have up : l≤X := by simpa only [l,PhysicalGeometricCells.level,pow_zero,div_one] using upper
  have lo : X/(2*(childY N:ℝ)^C)≤l := (div_le_div_of_nonneg_left X0 (rpow_pos_of_pos yp C)
    (le_mul_of_one_le_left (rpow_nonneg yp.le C) (by norm_num : (1:ℝ)≤2))).trans low
  have id : w.len=ShortScorePhysicalWidth.integerLength l r := by
    rw [len]
    dsimp only [PhysicalGeometricCells.length,PhysicalGeometricCells.node,ShortScorePhysicalWidth.integerLength,l]
    rw [PhysicalGeometricCells.edge (X:=X) rp i,mul_comm (1+r)]
  let f : Fit N C w h := ⟨q,b,t,l,r,qp,hp,kp,strip,box,det,t0,t1,
    ShortScorePhysicalWidth.fieldStrip N h height,lo,up,small,big,start,id,period⟩
  exact ⟨f,rfl,rfl,rfl,rfl⟩

/-- The coprime part of the divided determinant works simultaneously at
both points, including prime powers in the common multiplier. -/
theorem sharedSplit (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (f : PhysicalCommonContent.FieldForm g n r a) :
    ∃ K b : ℕ,0<K ∧ r.k.natAbs=K*b ∧ a.h.natAbs.Coprime K ∧ a.h'.natAbs.Coprime K ∧
       PhysicalPhases.supportedOn b a.h.natAbs ∧ PhysicalPhases.supportedOn b a.h'.natAbs := by
  have kp := Int.natAbs_pos.mpr (kNonzero g n r)
  obtain ⟨K,b,split,cop,supp⟩ := PhysicalPhases.split a.h.natAbs r.k.natAbs kp
  have Kp : 0<K := Nat.pos_of_ne_zero fun z => by rw [z,zero_mul] at split;omega
  let d := PairGeometry.det g.a g.b g.A g.B
  let F := PairGeometry.timesLinear f.s f.t (.scalar 1)
  have a₁ : PairGeometry.value F g.a g.b=1*a.h := by
    dsimp only [F]
    rw [PairGeometry.linearValue,PairGeometry.value,f.mult₁,mul_one,one_mul]
  have a₂ : PairGeometry.value F g.A g.B=1*a.h' := by
    dsimp only [F]
    rw [PairGeometry.linearValue,PairGeometry.value,f.mult₂,mul_one,one_mul]
  have same (p : ℕ) (dv : p∣r.k.natAbs) : p∣a.h'.natAbs ↔ p∣a.h.natAbs := by
    have kz : (p:ℤ)∣r.k := Int.ofNat_dvd_left.mpr dv
    have dz : (p:ℤ)∣d := kz.trans (show r.k∣d by rw [show d=r.q*r.k from r.detEq]; exact dvd_mul_left _ _)
    rw [←Int.ofNat_dvd_left,←Int.ofNat_dvd_left]
    exact PairGeometry.commonContent F _ _ _ _ _ _ _ _ 1 d _ _ _ g.first g.second one_ne_zero
      (one_mul d).symm a₁ a₂ dz
  have kd : K∣r.k.natAbs := ⟨b,split⟩
  have bd : b∣r.k.natAbs := split ▸ dvd_mul_left _ _
  refine ⟨K,b,Kp,split,cop,?_,supp,?_⟩
  · by_contra no
    obtain ⟨p,pp,ph,pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,(same p (pk.trans kd)).mp ph,pk⟩) cop
  · intro p pp pb
    exact (same p (pb.trans bd)).mpr (supp p pp pb)

theorem capReserve : ∀ᶠ N : ℕ in atTop, ∀u : ℝ,0≤u → 8*u≤D N →
    4*u^8*(8*u)^704+3≤exp (ShortDescent.rate N) := by
  filter_upwards [ShortDescent.logarithmBudget 10000 (by norm_num) 1 (by norm_num : (0:ℝ)<13/100),
    geometry,Ltop.eventually_ge_atTop 1] with N pay geo ll
  intro u u0 bound
  have dp := zero_lt_one.trans_le geo.1
  have up : u≤D N := by linarith only [u0,bound]
  have prices := mul_le_mul (pow_le_pow_left₀ u0 up 8)
    (pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤8) u0) bound 704)
    (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) u0) 704) (pow_nonneg dp.le 8)
  have fit : u^8*(8*u)^704≤(D N)^712 := by convert prices using 1; ring
  have D1 : 1≤(D N)^712 := one_le_pow₀ (n := _) geo.1
  have upper : 4*u^8*(8*u)^704+3≤7*(D N)^712 := by linarith only [fit,D1]
  have logD : log (D N)≤L N := log_le_log dp (by change D N≤2*D N;linarith only [dp])
  rw [pow_one] at pay
  change 10000*L N≤ShortDescent.rate N at pay
  apply upper.trans ((log_le_iff_le_exp (mul_pos (by norm_num : (0:ℝ)<7) (pow_pos dp _))).mp _)
  rw [log_mul (by norm_num) (pow_ne_zero _ dp.ne'),log_pow]
  push_cast
  linarith only [logD,pay,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7)]

/-- Convert physical extent and centre bounds to the dimensionless
oscillation radii on each reflected cell. -/
theorem radialCoordinates {N k h : ℕ} {C : ℝ} {w : Window k} (f : Fit N C w h)
    (eta : exp (-(ShortDescent.meshCost N))≤1/2)
    (xp : 0<f.x) (length : (w.len:ℝ)/f.x≤2*exp (-(ShortDescent.meshCost N)))
    (extent : ShortScorePhysicalWidth.outer N f.q h f.b f.t=8*(N.size:ℝ)^11*w.width)
    (center : |w.center|≤ShortScorePhysicalWidth.outer N f.q h f.b f.t) :
    let δ := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
    PhysicalArithmeticRectangle.spread w≤δ ∧
      |PhysicalArithmeticRectangle.coordStart f.kp w|+δ≤32*(N.size:ℝ)^11 := by
  intro δ
  let X := 8*(N.size:ℝ)^11*w.width
  let m := (N.size:ℝ)^11
  let η := exp (-(ShortDescent.meshCost N))
  have x0 : 0≤f.l := by
    by_contra z
    have eq := Nat.floor_of_nonpos (le_of_lt (lt_of_not_ge z))
    change 0<⌊f.l⌋₊ at xp
    omega
  have xX := (Nat.floor_le x0).trans (f.hi.trans_eq extent)
  change (f.x:ℝ)≤X at xX
  have sz := (div_le_iff₀ (Nat.cast_pos.mpr xp : (0:ℝ)<f.x)).mp length
  have rise := mul_le_mul_of_nonneg_left xX (show 0≤2*η by dsimp only [η];positivity)
  have normalized : PhysicalArithmeticRectangle.spread w≤δ := by
    apply (div_le_iff₀ w.wp).mpr
    change (w.len:ℝ)≤16*m*η*w.width
    exact sz.trans (rise.trans_eq (by dsimp only [X,m];ring))
  have one : (1:ℝ)≤f.x := by exact_mod_cast xp
  have start : (w.start:ℝ)≤2*X := by
    rw [f.start,Nat.cast_add,Nat.cast_one]
    change (f.x:ℝ)+1≤2*X
    linarith only [xX,one]
  have uu := congrArg (fun a : ℤ => (a:ℝ)) w.unit
  push_cast at uu
  have sign : |(w.sign:ℝ)|=1 := by rw [←Real.sqrt_sq_eq_abs,pow_two,uu,Real.sqrt_one]
  have absx := abs_sub_le ((w.sign:ℝ)*w.start) 0 w.center
  rw [sub_zero,zero_sub,abs_neg,abs_mul,sign,one_mul,abs_of_nonneg (Nat.cast_nonneg w.start : (0:ℝ)≤w.start)] at absx
  rw [extent] at center
  have c : |PhysicalArithmeticRectangle.coordStart f.kp w|≤24*m := by
    change |((w.sign:ℝ)*w.start-w.center)/w.width|≤_
    rw [abs_div,abs_of_pos w.wp,div_le_iff₀ w.wp]
    dsimp only [X] at start
    dsimp only [m]
    linarith only [absx,center,start]
  have m0 : 0≤m := pow_nonneg (Nat.cast_nonneg _) _
  have small := mul_le_mul_of_nonneg_left eta (mul_nonneg (by norm_num : (0:ℝ)≤16) m0)
  exact ⟨normalized,by change _+16*m*η≤32*m;linarith only [c,small]⟩

theorem axisGeometry (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (k h : ℕ) (w : Window k) (f : Fit N C w h),
    ShortScorePhysicalWidth.outer N f.q h f.b f.t=8*(N.size:ℝ)^11*w.width →
    |w.center|≤ShortScorePhysicalWidth.outer N f.q h f.b f.t →
    let δ := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
    0≤f.d ∧ f.cap+3*f.d≤f.d*exp (ShortDescent.rate N) ∧
    PhysicalArithmeticRectangle.spread w≤δ ∧
      |PhysicalArithmeticRectangle.coordStart f.kp w|+δ≤32*(N.size:ℝ)^11 := by
  have sep := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  filter_upwards [ShortScorePhysicalWidth.fittedCells C 1 C0 zero_lt_one,ShortDescent.fifthDensityFloor rh,
    ShortDescent.inputIndex,capReserve,geometry,sep] with N cells density indices pay geo sep
  intro k h w f extent center δ
  obtain ⟨xp,_,xl,xh,_,rr,_,_,_⟩ := cells f.q h f.b k f.t f.l f.step f.qp f.hp f.kp f.strip f.box f.det
    f.slope0 f.slope1 f.height f.lo f.hi f.stepMin f.stepMax
  rw [←f.len] at rr
  have dz : 0≤f.d := (exp_pos _).le.trans (density _ xp xl xh)
  obtain ⟨lo,hi,_⟩ := indices _ xl xh
  have dp := zero_le_one.trans geo.1
  let u := ShortDescent.index N f.x
  change ShortDescent.scale N≤4096*u at lo
  change u≤256*ShortDescent.scale N at hi
  have s0 : 0≤ShortDescent.scale N := rpow_nonneg dp _
  have u0 : 0≤u := by linarith only [s0,lo]
  rw [rpow_one] at sep
  change 4096*ShortDescent.scale N≤D N at sep
  have paid := pay u u0 (by linarith only [s0,hi,sep])
  have cap := mul_le_mul_of_nonneg_right paid dz
  have price : f.cap+3*f.d≤f.d*exp (ShortDescent.rate N) := by
    change 4*u^8*(8*u)^704*f.d+3*f.d≤_
    nlinarith only [cap,mul_comm (exp (ShortDescent.rate N)) f.d]
  have R1 : 1≤ShortDescent.rate N := one_le_rpow geo.1 (by norm_num)
  have degree : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have ld : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [degree])
  have angles := mul_nonneg (rpow_nonneg dp (1/6:ℝ)) (sq_nonneg (lam N))
  have cost : (1:ℝ)≤ShortDescent.meshCost N := by
    change 1≤1000*ShortDescent.rate N+_+_
    linarith only [ld,angles,R1,mul_assoc (2:ℝ) ((D N)^(1/6:ℝ)) ((lam N)^2)]
  have eta : exp (-(ShortDescent.meshCost N))≤1/2 := by
    have big : (2:ℝ)≤exp (ShortDescent.meshCost N) := by
      linarith only [cost,add_one_le_exp (ShortDescent.meshCost N)]
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  exact ⟨dz,price,radialCoordinates f eta xp rr extent center⟩

/-- Turn the energy and oscillation prices into a relative Gaussian
error in a single actual cell. -/
theorem mixPrice {d v R ε A M V : ℝ} (dn : 0≤d) (vn : 0≤v) (R1 : 1≤R)
    (e0 : 0≤ε) (small : ε≤exp (-(999*R)))
    (mass : A≤36*d*v*exp (-(79*R))) (pos : 0≤V) (left : M≤d*exp R) (right : V≤v*exp R) :
    (A+ε*(M*V))/(1-ε)≤74*d*v*exp (-(79*R)) := by
  have er := exp_pos R
  have two : 2≤exp (999*R) := by linarith only [R1,add_one_le_exp (999*R)]
  have half : ε≤1/2 := small.trans (by rw [exp_neg,inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) two)
  have den : 0<1-ε := by linarith only [half]
  have prod := mul_le_mul left right pos (mul_nonneg dn er.le)
  have compare := mul_le_mul_of_nonneg_left prod e0
  have ep := mul_le_mul_of_nonneg_right small (mul_nonneg (mul_nonneg dn er.le) (mul_nonneg vn er.le))
  have comp : exp (-(999*R))*((d*exp R)*(v*exp R))≤d*v*exp (-(79*R)) := by
    have sim : exp (-(999*R))*exp R*exp R≤exp (-(79*R)) := by
      rw [←exp_add,←exp_add,exp_le_exp];linarith only [R1]
    convert mul_le_mul_of_nonneg_left sim (mul_nonneg dn vn) using 1; ring
  have cross := compare.trans (ep.trans comp)
  have share := mul_le_mul_of_nonneg_left (show 1/2≤1-ε by linarith only [half])
    (show 0≤74*d*v*exp (-(79*R)) by positivity)
  apply (div_le_iff₀ den).mpr
  linarith only [mass,cross,share]

theorem determinantSize {N : ℕ} (g : Geometry) (n : ℕ) (r : Root g n) (bound : g.width≤parentV N) :
    r.k.natAbs≤2*(parentV N)^2 := by
  let V := (parentV N:ℝ)
  have p (x y : ℤ) (xx : |(x:ℝ)|≤g.width) (yy : |(y:ℝ)|≤g.width) : |((x*y:ℤ):ℝ)|≤V^2 := by
    rw [Int.cast_mul,abs_mul,pow_two]
    exact mul_le_mul (xx.trans bound) (yy.trans bound) (abs_nonneg _) (Nat.cast_nonneg _)
  have det := abs_sub_le ((g.a:ℝ)*g.B) 0 ((g.A:ℝ)*g.b)
  simp only [sub_zero,zero_sub,abs_neg] at det
  have p₁ := p _ _ g.ba g.bB
  have p₂ := p _ _ g.bA g.bb
  rw [Int.cast_mul] at p₁ p₂
  have eq := congrArg (fun z : ℤ => |(z:ℝ)|) r.detEq
  change |((g.a*g.B-g.A*g.b:ℤ):ℝ)|=|((r.q*r.k:ℤ):ℝ)| at eq
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,abs_mul,abs_of_pos (Int.cast_pos.mpr r.qpos : (0:ℝ)<r.q)] at eq
  have q1 : (1:ℝ)≤r.q := by exact_mod_cast r.qpos
  have k := le_mul_of_one_le_left (abs_nonneg (r.k:ℝ)) q1
  have endcap : |(r.k:ℝ)|≤2*V^2 := by linarith only [k,p₁,p₂,eq,det]
  rw [←Int.cast_abs,←Nat.cast_natAbs] at endcap
  dsimp only [V] at endcap
  exact_mod_cast endcap

set_option maxHeartbeats 1900000 in
/-- Actual Gaussian-weighted ordinary residual on a nonthin physical
fifth-source rectangle. Every analytic cap is paid in the conclusion. -/
theorem gaussian (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), g.width≤parentV N →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    |(g.a:ℝ)/g.b|≤11/12 → |(g.A:ℝ)/g.B|≤11/12 →
    1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| →
    ∀ (I : leftInterval g n r a) (J : rightInterval g n r a)
    (L : Fit N C (leftWindow g n r a I) a.h.natAbs)
    (V : Fit N C (rightWindow g n r a J) a.h'.natAbs),
    let l := leftWindow g n r a I
    let v := rightWindow g n r a J
    let X := ShortScorePhysicalWidth.outer N L.q a.h.natAbs L.b L.t
    let Y := ShortScorePhysicalWidth.outer N V.q a.h'.natAbs V.b V.t
    X=8*(N.size:ℝ)^11*l.width → |l.center|≤X → Y=8*(N.size:ℝ)^11*v.width → |v.center|≤Y →
    let P := PhysicalCellCover.ground g n r a I J
    let W := PhysicalCoefficientGrid.weight g n r a
    let F := tests g n r a L.residual V.residual
    |(∑ p∈P,W p*F (CoefficientRectangles.point g n r p))/(∑ p∈P,W p)|
      ≤74*L.d*V.d*exp (-(79*ShortDescent.rate N)) := by
  filter_upwards [oneAxis rh C C0,axisGeometry rh C C0,ShortDescent.fifthOscillation,
    FifthSignedRectangle.nativeGaussian grh 2048 1 (by norm_num) zero_lt_one,geometry]
    with N axis geo osc combine sched
  intro g n r a form width unit₁ unit₂ slope₁ slope₂ gap I J L V l v X Y ext₁ center₁ ext₂ center₂ P W F
  obtain ⟨K,b,Kp,split,cop₁,cop₂,supp₁,supp₂⟩ := sharedSplit g n r a form
  have dvd : K∣r.k.natAbs := ⟨b,split⟩
  have size := (Nat.le_of_dvd (Int.natAbs_pos.mpr (kNonzero g n r)) dvd).trans (determinantSize g n r width)
  obtain ⟨left,_,_,ld,leq,en₁,cap₁⟩ := axis _ _ K l L Kp dvd cop₁ size
  obtain ⟨right,_,_,vd,veq,en₂,cap₂⟩ := axis _ _ K v V Kp dvd cop₂ size
  obtain ⟨dl,ml,ds₁,ra₁⟩ := geo _ _ l L ext₁ center₁
  obtain ⟨dv,mv,ds₂,ra₂⟩ := geo _ _ v V ext₂ center₂
  let R := ShortDescent.rate N
  let rad := 32*(N.size:ℝ)^11
  let spread := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
  let ε := 2*(Real.pi*(10*rad*spread/(sinAngle g n)^2))
  have rad0 : 0≤rad := mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
  have sp0 : 0≤spread := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) (exp_pos _).le
  have e0 : 0≤ε := mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) rad0) sp0) (sq_nonneg _)))
  have tiny : ε≤exp (-(999*R)) := by
    convert osc g n _ _ rad spread rfl rfl slope₁ slope₂ gap rad0 le_rfl sp0 le_rfl using 1; ring
  have R1 : 1≤R := one_le_rpow sched.1 (by norm_num)
  have small : ε<1 := tiny.trans_lt (exp_lt_one_iff.mpr (by linarith only [R1]))
  have cov := combine g n r a form K b Kp split cop₁ cop₂ supp₁ supp₂ unit₁ unit₂ I J left right _ _ L.cap V.cap
    rad spread en₁ en₂ cap₁ cap₂ ds₁ ds₂ ra₁ ra₂ small
  rw [leq,veq] at cov
  unfold PhaseSide.error at cov
  rw [ld,vd] at cov
  have product := FifthSignedRectangle.fittedProduct L.d V.d R dl dv (zero_le_one.trans R1)
  have A := (mul_le_mul_of_nonneg_left product (by norm_num : (0:ℝ)≤9)).trans_eq
    (show 9*(4*L.d*V.d*exp (-(79*R)))=36*L.d*V.d*exp (-(79*R)) by ring)
  have v0 : 0≤V.cap+3*V.d := by dsimp only [Fit.cap];positivity
  exact cov.trans (mixPrice dl dv R1 e0 tiny A v0 ml mv)

end FifthFittedRectangle
#print axioms FifthFittedRectangle.oneAxis
#print axioms FifthFittedRectangle.native
#print axioms FifthFittedRectangle.meshFit
#print axioms FifthFittedRectangle.sharedSplit
#print axioms FifthFittedRectangle.axisGeometry
#print axioms FifthFittedRectangle.gaussian
