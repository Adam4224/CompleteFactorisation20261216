module

public import AuxiliaryCellCalibration
public import Mathlib.Data.Nat.Size
public import PhysicalAuxiliaryLatticeTail
public import OriginalMainPhysicalVolume

@[expose] public section

/-! Astra 6.2. One separated-pair volume proof for calibrated auxiliary schedules. -/
noncomputable section
namespace PhysicalAuxiliaryVolumeCore
open Filter Real Finset IntegerInputScales OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry OriginalUniformGaussianEnvelope
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalGeometricCells PhysicalSignedPartition PhysicalPointTest SignedPhysicalScore
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rootIdentity)
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open AuxiliaryPrintedProfile (mainD)
open scoped Topology Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

structure Profile where
  degreeScale : ℝ
  width : ℝ
  parent : ℕ→ℕ
  child : ℕ→ℕ
  ratio : ℝ

structure Valid (S : Profile) : Prop where
  degreePos : 0<S.degreeScale
  degreeBound : S.degreeScale<2
  widthPos : 0<S.width
  densityPrice : S.ratio/3+1/1000≤966/1000
  scales : ∀ᶠ N : ℕ in atTop,
    (24/25:ℝ)*H N≤levelY (S.child N) ∧
    (1:ℝ)≤degree S.degreeScale N ∧ (degree S.degreeScale N:ℝ)≤2048*rootScale N
  parameters : ∀
    (C Cg ω : ℝ) (_C0 : 0≤C) (_Cg1 : 1≤Cg) (ω0 : 0<ω),
    ∃J : ℝ,0≤J ∧ ∀(v T u₀ : ℝ) (P₀ : ℕ),∀ᶠ N : ℕ in atTop,
    ∀(q h b k K : ℕ) (t l : ℝ) (w : SignedCellTransport.Window k)
      (m : Mode (S.parent N) (S.child N) ω ω0)
      (c : PositiveRetainedRectangle.Cell w h K (S.child N)),
    0<q → q≤alphabet mainD 2048 N → 0<h →
    (height S.degreeScale N:ℝ)*(alphabet S.degreeScale S.width N:ℝ)/8≤h → h≤height S.degreeScale N*alphabet S.degreeScale S.width N →
    (alphabet S.degreeScale S.width N:ℝ)/2≤b → b≤alphabet S.degreeScale S.width N → 0≤t → t≤1 →
    0<K → K≤2*(alphabet S.degreeScale S.width N)^2 → c.ask=m.ask → c.x=⌊l⌋₊ →
    let X := outer S.degreeScale N q h b t
    let Y := levelY (S.child N)
    let y : ℕ := 2^S.child N
    let r := exp (-(printedMeshCost N Cg (degree S.degreeScale N)))
    X/(2*(y:ℝ)^C)≤l → l≤X →
    r/4≤(w.len:ℝ)/c.x → (w.len:ℝ)/c.x≤2*r →
    rootScale N*Y≤2048*log ((w.len:ℝ)/w.period) → workScale N/2048≤c.debt →
    let u := FixedContentBand.index (S.child N) c.x m.edge
    u₀≤u ∧ 8≤u ∧ Nonempty (ScheduledSignedWindow.Parameters c N u Y
      (maxTilt 2048) J (power 2048) 2 v T P₀)
  radial : ∀
    (C vr : ℝ) (_C0 : 0≤C),
    ∀ᶠ N : ℕ in atTop,∀(q h b p x : ℕ) (t : ℝ),0<q → q≤alphabet mainD 2048 N → 0<h →
    (height S.degreeScale N:ℝ)*(alphabet S.degreeScale S.width N:ℝ)/8≤h → h≤height S.degreeScale N*alphabet S.degreeScale S.width N →
    (alphabet S.degreeScale S.width N:ℝ)/2≤b → b≤alphabet S.degreeScale S.width N → 0≤t → t≤1 →
    0<p → p≤2^S.parent N →
    let X := outer S.degreeScale N q h b t
    let y : ℕ := 2^S.child N
    X/(2*(y:ℝ)^C)≤(x:ℝ) → (x:ℝ)≤X →
    0<⌊X⌋₊ ∧ RadialReferenceCharge.RangeAt vr (log (((⌊X⌋₊:ℕ):ℝ)/x))
      (32*(C+1)*L N) (S.child N) ⌊X⌋₊ x p
  bandFloor : ∀
    (C ω ε : ℝ) (_C0 : 0≤C) (ω0 : 0<ω) (_ep : 0<ε),
    ∀ᶠ N : ℕ in atTop,∀(q h b : ℕ) (t l : ℝ) (m : Mode (S.parent N) (S.child N) ω ω0),
    0<q → q≤alphabet mainD 2048 N → 0<h →
    (height S.degreeScale N:ℝ)*(alphabet S.degreeScale S.width N:ℝ)/8≤h → h≤height S.degreeScale N*alphabet S.degreeScale S.width N →
    (alphabet S.degreeScale S.width N:ℝ)/2≤b → b≤alphabet S.degreeScale S.width N → 0≤t → t≤1 →
    let X := outer S.degreeScale N q h b t
    let y : ℕ := 2^S.child N
    X/(2*(y:ℝ)^C)≤l → l≤X → 0<⌊l⌋₊ ∧
    exp (-((S.ratio/3+ε)*H N))≤PhysicalPointTest.ref m.ask ⌊l⌋₊ h

private theorem castAbs (b : ℤ) (bp : 0<b) : (b.natAbs:ℝ)=(b:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr bp)]

private theorem radiusPos (N : ℕ) (np : 0<N) (T : ℝ) (Tp : 0<T) : 0<8*(N.size:ℝ)^11*T :=
  mul_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (Nat.size_pos.mpr np)) 11)) Tp

private theorem tagUnit {m : ℕ} (G : Grid m) {h e N : ℕ} (o : Request e) (ρ : ℝ)
    (pos : ∀i : Fin G.J,0≤correctedRef o h (node G.X G.r (i.val+1))) :
    ∀n,|SinglePointResidual.read o h N G.J ρ G.X G.r n|≤1 :=
  SinglePointResidual.unit o h N G.J ρ G.X G.r pos

private theorem sideRef {e e' X x h : ℕ} {ω : ℝ} {ω0 : 0<ω}
    (o : Mode e e' ω ω0) (vr S : ℝ)
    (each : ∀p∈parents o.ask h,RadialReferenceCharge.RangeAt vr (log ((X:ℝ)/x)) S e' X x p) :
    RadialReferenceCharge.admitted o.ask vr (log ((X:ℝ)/x)) S X x h := by
  cases o with
  | ordinary => exact each 1 (by simp [Mode.ask,parents])
  | octave P w lo hi wt => exact each

theorem leftAxisRadius (δ : ℝ) (N n : ℕ) (g : BinaryCoefficientLaw.Geometry)
    (root : CoefficientPhaseLattice.Root g n) (a : PhysicalCoefficientGrid.Input g n root)
    (j : Fin root.k.natAbs) (degree : n+2=ActualFieldDegree.degree δ N) (draw : g.σ=(noise N:ℝ)) :
    let axis := PhysicalCoefficientGrid.X g n root a j
    outer δ N root.q.natAbs a.h.natAbs g.b.natAbs ((g.a:ℝ)/g.b)=8*(N.size:ℝ)^11*axis.width ∧
    axis.step=((a.h.natAbs*root.k.natAbs:ℕ):ℝ) := by
  intro axis
  have pow : ActualFieldDegree.degree δ N-1=n+1 := by omega
  constructor
  · dsimp only [outer,axis,PhysicalCoefficientGrid.X,PhysicalCoefficientGrid.axis,PhysicalCoefficientGrid.width]
    rw [pow,←degree,castAbs root.q root.qpos,castAbs a.h a.hpos,castAbs g.b a.bpos,draw]
    ring
  · dsimp only [axis,PhysicalCoefficientGrid.X,PhysicalCoefficientGrid.axis]
    rw [Nat.cast_mul,castAbs a.h a.hpos]

theorem rightAxisRadius (δ : ℝ) (N n : ℕ) (g : Geometry) (root : Root g n) (a : Input g n root)
    (j : Fin root.k.natAbs) (degree : n+2=ActualFieldDegree.degree δ N) (draw : g.σ=(noise N:ℝ)) :
    let y := Y g n root a j
    outer δ N root.q.natAbs a.h'.natAbs g.B.natAbs ((g.A:ℝ)/g.B)=8*(N.size:ℝ)^11*y.width ∧
      y.step=((a.h'.natAbs*root.k.natAbs:ℕ):ℝ) := by
  intro y
  have pow : ActualFieldDegree.degree δ N-1=n+1 := by omega
  constructor
  · dsimp only [outer,y,PhysicalCoefficientGrid.Y,PhysicalCoefficientGrid.axis,PhysicalCoefficientGrid.width]
    rw [pow,←degree,castAbs root.q root.qpos,castAbs a.h' a.h'pos,castAbs g.B a.Bpos,draw]
    ring
  · dsimp only [y,PhysicalCoefficientGrid.Y,PhysicalCoefficientGrid.axis]
    rw [Nat.cast_mul,castAbs a.h' a.h'pos]

theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (S : Profile) (valid : Valid S) (ω : ℝ) (ω0 : 0<ω) :
    ∃A₀ : ℝ,0≤A₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∀(g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root)
      (form : PhysicalCommonContent.FieldForm g n root a),
    let V := alphabet S.degreeScale S.width N
    let M := height S.degreeScale N
    let e' := S.child N
    n+2=degree S.degreeScale N → g.σ=(noise N:ℝ) → g.width=(V:ℝ) →
    root.q.natAbs≤alphabet mainD 2048 N →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (V:ℝ)/2≤(g.b:ℝ) → (V:ℝ)/2≤(g.B:ℝ) →
    (M:ℝ)*(V:ℝ)/8≤a.h.natAbs → (M:ℝ)*(V:ℝ)/8≤a.h'.natAbs →
    a.h.natAbs≤M*V → a.h'.natAbs≤M*V →
    let s := (g.a:ℝ)/g.b; let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a j; let y := Y g n root a j
    let A := 8*(N.size:ℝ)^11*x.width; let B' := 8*(N.size:ℝ)^11*y.width
    |x.center|≤A/2 → |y.center|≤B'/2 →
    let price := MainInternalSpectralPair.price g n root
    (∀P : ℕ,0<P → P≤2^S.parent N →
      (workScale N+rootScale N*levelY e')/10≤15*log A-33*log ((a.h.natAbs:ℝ)*price)-15*log (P:ℝ)) →
    (∀P : ℕ,0<P → P≤2^S.parent N →
      (workScale N+rootScale N*levelY e')/10≤15*log B'-33*log ((a.h'.natAbs:ℝ)*price)-15*log (P:ℝ)) →
    ∀ (o o' : Mode (S.parent N) e' ω ω0),
    ∃G : Grid (a.h.natAbs*root.k.natAbs),∃G' : Grid (a.h'.natAbs*root.k.natAbs),
    let r := exp (-(printedMeshCost N 100 (degree S.degreeScale N)))
    let d := ref o.ask ⌊A⌋₊ a.h.natAbs
    let d' := ref o'.ask ⌊B'⌋₊ a.h'.natAbs
    let f := SinglePointResidual.read o.ask a.h.natAbs N G.J 2 G.X G.r
    let f' := SinglePointResidual.read o'.ask a.h'.natAbs N G'.J 2 G'.X G'.r
    let W := SignedPhysicalPlane.bound o.ask N ⌊A⌋₊ a.h.natAbs A₀ (power 2048) (32*257*L N)
    let W' := SignedPhysicalPlane.bound o'.ask N ⌊B'⌋₊ a.h'.natAbs A₀ (power 2048) (32*257*L N)
    G.X=A ∧ G'.X=B' ∧ G.r=r ∧ G'.r=r ∧
    G.J=radialCount A r (A/(((2^S.child N:ℕ):ℝ)^(256:ℝ))) ∧
    G'.J=radialCount B' r (B'/(((2^S.child N:ℕ):ℝ)^(256:ℝ))) ∧
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (o.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d) ∧
    (o'.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d') ∧
    (∀m,|f m|≤1 ∧ |f' m|≤1) ∧
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a f f')|≤74*(W*W')*(D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
  obtain ⟨J,J0,price⟩ := valid.parameters 256 100 ω (by norm_num) (by norm_num) ω0
  obtain ⟨v,T,vr,u₀,A₀,P₀,A0,plane⟩ := SignedPhysicalPlane.fromRH rh grh (maxTilt 2048) J (power 2048) 2
    (by norm_num [maxTilt]) J0 (by norm_num [power]) (by norm_num)
  refine ⟨A₀,A0,?_⟩
  filter_upwards [plane,price v T u₀ P₀,valid.radial 256 vr (by norm_num),
    valid.bandFloor 256 ω (1/1000) (by norm_num) ω0 (by norm_num),
    spectralGrid 2048 100 256 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    axis (1/10) 256 (by norm_num) (by norm_num),angular 100 (by norm_num),valid.scales,
    PhysicalAuxiliaryLatticeTail.actual S.degreeScale S.width valid.degreePos valid.degreeBound valid.widthPos,geometry,eventually_gt_atTop (0:ℕ)]
    with N plane prices radial ref₀ mesh gaussian oscillation bounds tails geo np
  intro g n root a form V M e' deg sigma box qY ul ur bl bL hlo hlo' hV hV'
    s t s0 s1 t0 t1 gap j x y A B' xc yc price' cost₁ cost₂ o o'
  let k := root.k.natAbs
  let q := root.q.natAbs
  let h := a.h.natAbs
  let h' := a.h'.natAbs
  let v₁ := g.b.natAbs
  let v₂ := g.B.natAbs
  let y₀ : ℕ := 2^e'
  let τ := sinAngle g n
  let p₁ := PhysicalProgressionMargin.parent (test o.ask)
  let p₂ := PhysicalProgressionMargin.parent (test o'.ask)
  let W := workScale N
  let Y₀ := levelY e'
  let R := 32*(N.size:ℝ)^11
  let δ := 16*(N.size:ℝ)^11*exp (-(printedMeshCost N 100 (degree S.degreeScale N)))
  have kp : 0<k := Int.natAbs_pos.mpr (kNonzero g n root)
  have qp : 0<q := Int.natAbs_pos.mpr root.qpos.ne'
  have hp : 0<h := Int.natAbs_pos.mpr a.hpos.ne'
  have h'p : 0<h' := Int.natAbs_pos.mpr a.h'pos.ne'
  have ap := radiusPos N np x.width x.wp
  have bp := radiusPos N np y.width y.wp
  have sabs : |s|≤11/12 := by rwa [abs_of_nonneg s0]
  have tabs : |t|≤11/12 := by rwa [abs_of_nonneg t0]
  have su := s1.trans (by norm_num : (11/12:ℝ)≤1)
  have tu := t1.trans (by norm_num : (11/12:ℝ)≤1)
  have v1l : (V:ℝ)/2≤v₁ := by rw [castAbs g.b a.bpos];exact bl
  have v2l : (V:ℝ)/2≤v₂ := by rw [castAbs g.B a.Bpos];exact bL
  have v1u : v₁≤V := by
    have z : (v₁:ℝ)≤V := by change (g.b.natAbs:ℝ)≤_;rw [Nat.cast_natAbs,Int.cast_abs];exact g.bb.trans_eq box
    exact_mod_cast z
  have v2u : v₂≤V := by
    have z : (v₂:ℝ)≤V := by change (g.B.natAbs:ℝ)≤_;rw [Nat.cast_natAbs,Int.cast_abs];exact g.bB.trans_eq box
    exact_mod_cast z
  have e₁ : outer S.degreeScale N q h v₁ s=A := (leftAxisRadius S.degreeScale N n g root a j deg sigma).1
  have e₂ : outer S.degreeScale N q h' v₂ t=B' := (rightAxisRadius S.degreeScale N n g root a j deg sigma).1
  obtain ⟨τp,sumτ⟩ := PhysicalPairOmission.angles g n
  have τ1 : τ≤1 := by
    by_contra! v
    have prod := mul_pos (sub_pos.mpr v) (add_pos τp zero_lt_one)
    change corr g n^2+τ^2=1 at sumτ
    nlinarith only [prod,sumτ,sq_nonneg (corr g n)]
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have W0 : 0≤W := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) H0
  obtain ⟨Ylo,d1,dU⟩ := bounds
  have Y0 : 0≤Y₀ := (mul_nonneg (by norm_num) H0).trans Ylo
  have aY0 : 0≤rootScale N*Y₀ := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) Y0
  have Yprice : H N≤2048*levelY e' := by change H N≤2048*Y₀; change (24/25:ℝ)*H N≤Y₀ at Ylo;linarith only [Ylo,H0]
  have det := FifthChildAlgebra.fullDeterminantSize g n root (V) box.le
  have kV : k≤2*(V)^2 := (Nat.le_mul_of_pos_left k qp).trans det
  have strict₁ := cost₁ p₁ o.spectralParent.1 o.spectralParent.2
  have strict₂ := cost₂ p₂ o'.spectralParent.1 o'.spectralParent.2
  change _≤15*log A-33*log ((h:ℝ)*((k:ℝ)/τ))-15*log (p₁:ℝ) at strict₁
  change _≤15*log B'-33*log ((h':ℝ)*((k:ℝ)/τ))-15*log (p₂:ℝ) at strict₂
  rw [←mul_div_assoc,←Nat.cast_mul] at strict₁ strict₂
  have lognative (m : ℕ) (mp : 0<m) : log (m:ℝ)≤log ((m:ℝ)/τ) :=
    log_le_log (Nat.cast_pos.mpr mp)
      ((le_div_iff₀ τp).mpr (mul_le_of_le_one_right (Nat.cast_nonneg m) τ1))
  have m₁ := mul_pos hp kp
  have m₂ := mul_pos h'p kp
  have raw₁ : (W+rootScale N*Y₀)/10≤15*log A-33*log ((h*k:ℕ):ℝ)-15*log (p₁:ℝ) := by
    linarith only [strict₁,lognative (h*k) m₁]
  have raw₂ : (W+rootScale N*Y₀)/10≤15*log B'-33*log ((h'*k:ℕ):ℝ)-15*log (p₂:ℝ) := by
    linarith only [strict₂,lognative (h'*k) m₂]
  obtain ⟨rp,rhalf,⟨G⟩,tr₁⟩ := mesh e' (h*k) p₁ (degree S.degreeScale N) A d1 dU m₁ o.spectralParent.1 ap Yprice
    (by change (1/10:ℝ)*(W+rootScale N*Y₀)≤_; linarith only [raw₁])
  obtain ⟨_,_,⟨G'⟩,tr₂⟩ := mesh e' (h'*k) p₂ (degree S.degreeScale N) B' d1 dU m₂ o'.spectralParent.1 bp Yprice
    (by change (1/10:ℝ)*(W+rootScale N*Y₀)≤_; linarith only [raw₂])
  let r := exp (-(printedMeshCost N 100 (degree S.degreeScale N)))
  let b₁ := A/(y₀:ℝ)^(256:ℝ)
  let b₂ := B'/(y₀:ℝ)^(256:ℝ)
  let debt := (W+rootScale N*Y₀)/640
  have yp : 0<(y₀:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have b1p : 0<b₁ := div_pos ap (rpow_pos_of_pos yp _)
  have b2p : 0<b₂ := div_pos bp (rpow_pos_of_pos yp _)
  have tr₁' : 32*debt+32*(log A-(log (r*b₁)-log 4))≤15*log A-33*log ((h*k:ℕ):ℝ)-15*log (p₁:ℝ) := by
    have eq : debt=(1/10:ℝ)/64*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e') := by
      change (W+rootScale N*Y₀)/640=(1/10:ℝ)/64*(W+rootScale N*Y₀)
      ring
    rw [eq]
    exact tr₁
  have tr₂' : 32*debt+32*(log B'-(log (r*b₂)-log 4))≤15*log B'-33*log ((h'*k:ℕ):ℝ)-15*log (p₂:ℝ) := by
    have eq : debt=(1/10:ℝ)/64*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e') := by
      change (W+rootScale N*Y₀)/640=(1/10:ℝ)/64*(W+rootScale N*Y₀)
      ring
    rw [eq]
    exact tr₂
  have xx := fun _ : Slot G.grid => xc.trans (half_le_self ap.le)
  have yy := fun _ : Slot G'.grid => yc.trans (half_le_self bp.le)
  have r1 := rhalf.trans (by norm_num : (1/2:ℝ)≤1)
  obtain ⟨K,z,Kp',split,cells⟩ := nativeCells g n root a form ul ur N e' e' o.ask o'.ask A B' r r b₁ b₂ debt debt
    G G' b1p b2p rp rp r1 r1 tr₁' tr₂' (fun _ => rfl) (fun _ => rfl) xx yy
  have Kk : K≤k := Nat.le_of_dvd kp ⟨z,split⟩
  have debtL : W/2048≤debt := by dsimp only [debt];linarith only [W0,aY0]
  let radialAllowance := 32*257*L N
  let D₁ := ⌊A⌋₊
  let D₂ := ⌊B'⌋₊
  refine ⟨G.grid,G'.grid,?_⟩
  have size₀ : 1≤2*(y₀:ℝ)^(256:ℝ) :=
    (by norm_num : (1:ℝ)≤2).trans (le_mul_of_one_le_right (by norm_num)
      (one_le_rpow (Nat.one_le_cast.mpr (Nat.pow_pos (by decide))) (by norm_num)))
  have outer₁ := ref₀ q h v₁ s A o qp qY hp hlo hV v1l v1u s0 su
  have outer₂ := ref₀ q h' v₂ t B' o' qp qY h'p hlo' hV' v2l v2u t0 tu
  dsimp only at outer₁ outer₂
  rw [e₁] at outer₁
  rw [e₂] at outer₂
  obtain ⟨At,da⟩ := outer₁ (div_le_self ap.le size₀) le_rfl
  obtain ⟨Bt,db⟩ := outer₂ (div_le_self bp.le size₀) le_rfl
  have compare : S.ratio/3+1/1000≤966/1000 := valid.densityPrice
  have fee (c : ℝ) (hc : 966/1000≤c) :
      exp (-c*H N)≤exp (-((S.ratio/3+1/1000)*H N)) := by
    rw [neg_mul]
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (compare.trans hc) H0))
  have floorA := (fee (968/1000) (by norm_num)).trans da
  have floorB := (fee (968/1000) (by norm_num)).trans db
  have ordA := (fee (966/1000) le_rfl).trans da
  have ordB := (fee (966/1000) le_rfl).trans db
  have i₀ : Slot G.grid := (⟨0,G.nonempty⟩,true)
  have i₁ : Slot G'.grid := (⟨0,G'.nonempty⟩,true)
  let lW := fun i : Slot G.grid => leftWindow g n root a (chart G.grid i)
  let rW := fun i : Slot G'.grid => rightWindow g n root a (chart G'.grid i)
  have prep₁ (i : Slot G.grid) : Nonempty (SignedPhysicalPlane.Prepared (h:=h) (K:=K) (lW i) kp o.ask N Y₀
      (maxTilt 2048) J (power 2048) 2 v T vr u₀ R δ radialAllowance P₀ D₁) := by
    obtain ⟨c,_,same,_,del,_,cx,_,narrow,bounded,_,_⟩ := cells i i₁
    let l := node G.grid.X G.grid.r (i.1.val+1)
    obtain ⟨_,_,_,_,_,inside⟩ := chartBounds G i b1p rp
    have far : (l:ℝ)≤A := (Nat.cast_le.mpr (Nat.le_add_right l _)).trans inside
    have near : A/(2*(y₀:ℝ)^(256:ℝ))≤(l:ℝ) := by
      rw [mul_comm (2:ℝ),←div_div]
      exact (G.cell i).1
    have room₁ : r/4≤((lW i).len:ℝ)/c.x := by rw [cx];exact (div_le_div_of_nonneg_left rp.le (by norm_num) (by norm_num : (2:ℝ)≤4)).trans (G.cell i).2.2.1
    have room₂ : ((lW i).len:ℝ)/c.x≤2*r := by rw [cx];exact (G.cell i).2.2.2.1
    have len := scalarWidth G b1p rp m₁ W0 aY0 raw₁ tr₁' i
    have floor : c.x=⌊(l:ℝ)⌋₊ := by simpa using cx
    have ar := prices q h v₁ k K s l (lW i) o c qp qY hp hlo hV v1l v1u s0 su
      Kp' (Kk.trans kV) same floor
    dsimp only at ar
    rw [e₁] at ar
    have dl : W/2048≤c.debt := del ▸ debtL
    obtain ⟨lo,_,⟨p⟩⟩ := ar near far room₁ room₂ len dl
    have rad : RadialReferenceCharge.admitted o.ask vr (log ((D₁:ℝ)/c.x)) radialAllowance D₁ c.x h := by
      apply sideRef o vr radialAllowance
      intro m hm
      have bm := o.parentBounds hm
      have h := radial q h v₁ m l s qp qY hp hlo hV v1l v1u s0 su bm.1 bm.2
      dsimp only at h
      rw [e₁] at h
      rw [cx]
      simpa only [radialAllowance,D₁,l,show (256:ℝ)+1=257 by norm_num] using (h near far).2
    exact ⟨⟨_,c,same,lo,p,rad,narrow,bounded⟩⟩
  have prep₂ (i : Slot G'.grid) : Nonempty (SignedPhysicalPlane.Prepared (h:=h') (K:=K) (rW i) kp o'.ask N Y₀
      (maxTilt 2048) J (power 2048) 2 v T vr u₀ R δ radialAllowance P₀ D₂) := by
    obtain ⟨_,c,_,same,_,del,_,cx,_,_,narrow,bounded⟩ := cells i₀ i
    let l := node G'.grid.X G'.grid.r (i.1.val+1)
    obtain ⟨_,_,_,_,_,inside⟩ := chartBounds G' i b2p rp
    have far : (l:ℝ)≤B' := (Nat.cast_le.mpr (Nat.le_add_right l _)).trans inside
    have near : B'/(2*(y₀:ℝ)^(256:ℝ))≤(l:ℝ) := by
      rw [mul_comm (2:ℝ),←div_div]
      exact (G'.cell i).1
    have room₁ : r/4≤((rW i).len:ℝ)/c.x := by rw [cx];exact (div_le_div_of_nonneg_left rp.le (by norm_num) (by norm_num : (2:ℝ)≤4)).trans (G'.cell i).2.2.1
    have room₂ : ((rW i).len:ℝ)/c.x≤2*r := by rw [cx];exact (G'.cell i).2.2.2.1
    have len := scalarWidth G' b2p rp m₂ W0 aY0 raw₂ tr₂' i
    have floor : c.x=⌊(l:ℝ)⌋₊ := by simpa using cx
    have ar := prices q h' v₂ k K t l (rW i) o' c qp qY h'p hlo' hV' v2l v2u t0 tu
      Kp' (Kk.trans kV) same floor
    dsimp only at ar
    rw [e₂] at ar
    have dl : W/2048≤c.debt := del ▸ debtL
    obtain ⟨lo,_,⟨p⟩⟩ := ar near far room₁ room₂ len dl
    have rad : RadialReferenceCharge.admitted o'.ask vr (log ((D₂:ℝ)/c.x)) radialAllowance D₂ c.x h' := by
      apply sideRef o' vr radialAllowance
      intro m hm
      have bm := o'.parentBounds hm
      have h := radial q h' v₂ m l t qp qY h'p hlo' hV' v2l v2u t0 tu bm.1 bm.2
      dsimp only at h
      rw [e₂] at h
      rw [cx]
      simpa only [radialAllowance,D₂,l,show (256:ℝ)+1=257 by norm_num] using (h near far).2
    exact ⟨⟨_,c,same,lo,p,rad,narrow,bounded⟩⟩
  let left := fun i => Classical.choice (prep₁ i)
  let right := fun i => Classical.choice (prep₂ i)
  have corrected₁ (i : Fin G.grid.J) : 0≤correctedRef o.ask h (node G.grid.X G.grid.r (i.val+1)) := by
    let s := left (i,true)
    have c := s.c.start
    change (node G.grid.X G.grid.r (i.val+1))+1=s.c.x+1 at c
    rw [show node G.grid.X G.grid.r (i.val+1)=s.c.x by omega]
    have p := s.sizes.density
    rw [s.same] at p
    exact (exp_pos _).le.trans p
  have corrected₂ (i : Fin G'.grid.J) : 0≤correctedRef o'.ask h' (node G'.grid.X G'.grid.r (i.val+1)) := by
    let s := right (i,true)
    have c := s.c.start
    change (node G'.grid.X G'.grid.r (i.val+1))+1=s.c.x+1 at c
    rw [show node G'.grid.X G'.grid.r (i.val+1)=s.c.x by omega]
    have p := s.sizes.density
    rw [s.same] at p
    exact (exp_pos _).le.trans p
  have f₁ := tagUnit G.grid (N:=N) o.ask 2 corrected₁
  have f₂ := tagUnit G'.grid (N:=N) o'.ask 2 corrected₂
  obtain ⟨_,cov₁,θ₁,θ₂,tail₁⟩ := gaussian e' (h*k) p₁ x.width τ m₁ o.spectralParent.1 x.wp τp τ1 Ylo
    (by change (1/10:ℝ)*(W+rootScale N*Y₀)≤_; linarith only [strict₁])
  obtain ⟨_,cov₂,θ₃,θ₄,tail₂⟩ := gaussian e' (h'*k) p₂ y.width τ m₂ o'.spectralParent.1 y.wp τp τ1 Ylo
    (by change (1/10:ℝ)*(W+rootScale N*Y₀)≤_; linarith only [strict₂])
  change (N.size:ℝ)*x.width≤A/2 at cov₁
  change (N.size:ℝ)*y.width≤B'/2 at cov₂
  have covx : |x.center|+(N.size:ℝ)*x.width≤G.grid.X := by rw [G.outer];linarith only [xc,cov₁]
  have covy : |y.center|+(N.size:ℝ)*y.width≤G'.grid.X := by rw [G'.outer];linarith only [yc,cov₂]
  obtain ⟨ηh,ηq⟩ := oscillation g n (degree S.degreeScale N) d1 sabs tabs gap
  have R0 : 0≤R := mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
  have δ0 : 0≤δ := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) rp.le
  let L₁ := 2*A/(y₀:ℝ)^(256:ℝ)
  let L₂ := 2*B'/(y₀:ℝ)^(256:ℝ)
  have L₁eq : 2*b₁=L₁ := (mul_div_assoc _ _ _).symm
  have L₂eq : 2*b₂=L₂ := (mul_div_assoc _ _ _).symm
  have xIn : (node G.grid.X G.grid.r G.grid.J:ℝ)≤L₁ := G.inner.trans_eq L₁eq
  have yIn : (node G'.grid.X G'.grid.r G'.grid.J:ℝ)≤L₂ := G'.inner.trans_eq L₂eq
  have L10 : 0≤L₁ := (mul_nonneg (by norm_num) b1p.le).trans_eq L₁eq
  have L20 : 0≤L₂ := (mul_nonneg (by norm_num) b2p.le).trans_eq L₂eq
  have stepx : x.step=((h*k:ℕ):ℝ) := (leftAxisRadius S.degreeScale N n g root a j deg sigma).2
  have stepy : y.step=((h'*k:ℕ):ℝ) := (rightAxisRadius S.degreeScale N n g root a j deg sigma).2
  rw [←stepx] at θ₁ θ₂ tail₁
  rw [←stepy] at θ₃ θ₄ tail₂
  have cover := plane g n root a form K e' e' Kp' ⟨z,split⟩ o.ask o'.ask G.grid G'.grid D₁ D₂
    Y₀ (N.size:ℝ) R δ L₁ L₂ radialAllowance At Bt (Nat.cast_nonneg _) R0 δ0 L10 L20 ηh ηq
    xIn covx yIn covy θ₁ θ₄ θ₂ θ₃ left right
  obtain ⟨tailA,tailB⟩ := tails g n deg sigma box
  have small : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-(100*H N)) := by
    apply exp_le_exp.mpr
    change -(4096*H N+80*(D N)^(13/100:ℝ)+H N)≤_
    linarith only [H0,rpow_nonneg (zero_le_one.trans geo.1) (13/100:ℝ)]
  refine ⟨G.outer,G'.outer,G.step,G'.step,G.count.symm,G'.count.symm,floorA,floorB,
    fun _=>ordA,fun _=>ordB,
    fun m => ⟨f₁ m,f₂ m⟩,?_⟩
  change 8*((x.step:ℝ)+2*L₁)/x.width≤exp (-(100*H N)) at tail₁
  change 8*((y.step:ℝ)+2*L₂)/y.width≤exp (-(100*H N)) at tail₂
  dsimp only [D₁,D₂,radialAllowance] at cover
  dsimp only [x,y,j] at tail₁ tail₂
  exact cover.trans (by linarith only [tail₁,tail₂,tailA,tailB,small,(exp_pos (-(100*H N))).le])

end PhysicalAuxiliaryVolumeCore
#print axioms PhysicalAuxiliaryVolumeCore.complete
