module

public import OriginalMainCalibration
public import Mathlib.Data.Nat.Size
public import OriginalUniformGaussianEnvelope
public import MainInternalSpectral
public import FifthRetainedPair

@[expose] public section

/-! Astra 6.2. Complete physical coefficient volume of the separated
original internal main cells. Both retained radius grids come from the
same actual divided determinant and use the original angular grid. -/
noncomputable section
namespace OriginalMainPhysicalVolume

open Filter Real Finset IntegerInputScales FifthWindowCase MainInternalRational
open FifthIncomingNormalization MainInternalPhysicalEndpoint OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry OriginalUniformGaussianEnvelope
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalGeometricCells PhysicalSignedPartition PhysicalPointTest SignedPhysicalScore
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rootIdentity)
open scoped Topology Classical

set_option maxRecDepth 12000
set_option maxHeartbeats 3100000

theorem integerSize : ∀ᶠ N : ℕ in atTop, ∀ (e h k : ℕ) (θ : ℝ),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<h → h≤M N*internalWidth N e → 0<k → k≤2*(internalWidth N e)^2 →
    h≤N ∧ k≤N ∧ log (k:ℝ)≤10*logCut N e θ := by
  filter_upwards [MainInternalPhysicalScale.bounds,cutBounds,geometry,
    FifthChildAlgebra.actualRanges,scaleTop.eventually_ge_atTop 10,
    timeTop.eventually_ge_atTop 10,eventually_gt_atTop (0:ℕ)] with N bounds cut geo ranges big bigH np
  intro e h k θ elo ehi θ0 θhi nextLe hp hV kp kV
  let a := rootScale N
  let W := workScale N
  let Y := logCut N e θ
  let V := internalWidth N e
  let c := boxBits e (baseBits N)
  have ap : 0<a := by linarith only [big]
  have Wp : 0<W := mul_pos ap (by linarith only [bigH])
  have W1 : 1≤W := by
    change 1≤a*H N
    nlinarith only [mul_le_mul (show (1:ℝ)≤a by linarith only [big])
      (show (1:ℝ)≤H N by linarith only [bigH]) (by norm_num) ap.le]
  have ⟨yl,_,recur⟩ := cut e θ θ0 nextLe ehi
  change (24/25:ℝ)*H N≤Y at yl
  change _≤θ*Y at recur
  have Y1 : 1≤Y := by linarith only [yl,bigH]
  have lm : 0<log (2:ℝ) := log_pos (by norm_num)
  have l2 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have F : (10000:ℝ)*c≤5001*(e:ℝ)+5099*(baseBits N:ℝ)+10000 := by
    exact_mod_cast (show 10000*c≤5001*e+5099*baseBits N+10000 by dsimp only [c,boxBits];omega)
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Mpos : 0<(M N:ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at hV;omega))
  have vr : log (V:ℝ)=(c:ℝ)*log 2 := by
    simp only [V,internalWidth,FifthHighBoxes.width,c,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have vY : log (V:ℝ)≤(69/20:ℝ)*Y+1 := by
    rw [vr]
    have pay := mul_le_mul_of_nonneg_right F lm.le
    have θbound := mul_le_mul_of_nonneg_right θhi (zero_le_one.trans Y1)
    have extra : 0≤FifthWindowCase.interior*(timeBits N:ℝ)*log 2 :=
      mul_nonneg (mul_nonneg (by norm_num [FifthWindowCase.interior]) (Nat.cast_nonneg _)) lm.le
    nlinarith only [recur,pay,θbound,extra,l2]
  have vW : log (V:ℝ)≤(350/1000:ℝ)*W :=
    (log_le_log Vp (Nat.cast_le.mpr ((widthRange elo ehi).2.trans ranges.widthHigh))).trans bounds.width
  have hlog := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ)<h) (Nat.cast_le.mpr hV)
  have klog := log_le_log (Nat.cast_pos.mpr kp : (0:ℝ)<k) (Nat.cast_le.mpr kV)
  rw [Nat.cast_mul,log_mul Mpos.ne' Vp.ne'] at hlog
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num) (pow_pos Vp 2).ne',log_pow] at klog
  norm_num only [Nat.cast_ofNat] at klog
  have nlog : a*W=log (N:ℝ) := rootIdentity geo.1 geo.2.1
  have top := mul_le_mul_of_nonneg_right big Wp.le
  have hx : log (h:ℝ)≤log (N:ℝ) := by linarith only [hlog,bounds.height,vW,nlog,top,Wp.le]
  have kx : log (k:ℝ)≤log (N:ℝ) := by linarith only [klog,vW,nlog,top,W1,l2]
  exact ⟨Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr np)).mp hx),
    Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr np)).mp kx),
    by change _≤10*Y;linarith only [klog,vY,Y1,l2]⟩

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

/-- Full physical volume, including the exact four reflected grids,
both omitted strips, Gaussian tails and discrete coefficient distortion.
Every analytic and numerical parameter is obtained on the printed grid. -/
theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∃A₀ : ℝ,0≤A₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (g : Geometry) (n e : ℕ) (root : Root g n) (a : Input g n root)
      (form : PhysicalCommonContent.FieldForm g n root a) (θ : ℝ),
    n+2=mainDegree N → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) → g.width=(internalWidth N e:ℝ) →
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → root.q.natAbs≤2^e →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (internalWidth N e:ℝ)/2≤(g.b:ℝ) → (internalWidth N e:ℝ)/2≤(g.B:ℝ) →
    a.h.natAbs≤M N*internalWidth N e → a.h'.natAbs≤M N*internalWidth N e →
    let s := (g.a:ℝ)/g.b; let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a j; let y := Y g n root a j
    let A := 8*(N.size:ℝ)^11*x.width; let B' := 8*(N.size:ℝ)^11*y.width
    |x.center|≤A/2 → |y.center|≤B'/2 →
    ∀ (o o' : Mode e (next N e θ) ω ω0),
    ∃G : Grid (a.h.natAbs*root.k.natAbs),∃G' : Grid (a.h'.natAbs*root.k.natAbs),
    let r := exp (-(printedMeshCost N 100 (mainDegree N)))
    let d := ref o.ask ⌊A⌋₊ a.h.natAbs
    let d' := ref o'.ask ⌊B'⌋₊ a.h'.natAbs
    let f := SinglePointResidual.read o.ask a.h.natAbs N G.J 2 G.X G.r
    let f' := SinglePointResidual.read o'.ask a.h'.natAbs N G'.J 2 G'.X G'.r
    let W := SignedPhysicalPlane.bound o.ask N ⌊A⌋₊ a.h.natAbs A₀ (power 2048) (32*257*L N)
    let W' := SignedPhysicalPlane.bound o'.ask N ⌊B'⌋₊ a.h'.natAbs A₀ (power 2048) (32*257*L N)
    G.X=A ∧ G'.X=B' ∧ G.r=r ∧ G'.r=r ∧
    G.J=radialCount A r (A/(((2^next N e θ:ℕ):ℝ)^(256:ℝ))) ∧
    G'.J=radialCount B' r (B'/(((2^next N e θ:ℕ):ℝ)^(256:ℝ))) ∧
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (o.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d) ∧
    (o'.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d') ∧
    (∀m,|f m|≤1 ∧ |f' m|≤1) ∧
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a f f')|≤74*(W*W')*(D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
  obtain ⟨J,J0,price⟩ := mainParameters rh grh 256 100 ω (by norm_num) (by norm_num) ω0
  obtain ⟨v,T,vr,u₀,A₀,P₀,A0,plane⟩ := SignedPhysicalPlane.fromRH rh grh (maxTilt 2048) J (power 2048) 2
    (by norm_num [maxTilt]) J0 (by norm_num [power]) (by norm_num)
  refine ⟨A₀,A0,?_⟩
  filter_upwards [plane,price v T u₀ P₀,radialAt rh 256 vr (by norm_num),outerReference rh grh ω ω0,
    spectralGrid 2048 100 256 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    MainInternalSpectral.margin,axis (1/10) 256 (by norm_num) (by norm_num),angular 100 (by norm_num),
    integerSize,cutBounds,MainInternalPhysicalScale.bounds,FifthChildAlgebra.actualRanges,
    FifthRetainedPair.gaussianDebtsNarrow,geometry,eventually_gt_atTop (0:ℕ)]
    with N plane prices radial ref₀ mesh spectral gaussian oscillation integers cut dims ranges tails geo np
  intro g n e root a form θ deg sigma box elo ehi θ0 θhi nextLe qY ul ur bl bL hV hV'
    s t s0 s1 t0 t1 gap j x y A B' xc yc o o'
  let k := root.k.natAbs
  let q := root.q.natAbs
  let h := a.h.natAbs
  let h' := a.h'.natAbs
  let e' := next N e θ
  let v₁ := g.b.natAbs
  let v₂ := g.B.natAbs
  let y₀ : ℕ := 2^e'
  let τ := sinAngle g n
  let p₁ := PhysicalProgressionMargin.parent (test o.ask)
  let p₂ := PhysicalProgressionMargin.parent (test o'.ask)
  let W := workScale N
  let Y₀ := logCut N e θ
  let R := 32*(N.size:ℝ)^11
  let δ := 16*(N.size:ℝ)^11*exp (-(printedMeshCost N 100 (mainDegree N)))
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
  have v1l : (internalWidth N e:ℝ)/2≤v₁ := by rw [castAbs g.b a.bpos];exact bl
  have v2l : (internalWidth N e:ℝ)/2≤v₂ := by rw [castAbs g.B a.Bpos];exact bL
  have v1u : v₁≤ internalWidth N e := by
    have z : (v₁:ℝ)≤ internalWidth N e := by change (g.b.natAbs:ℝ)≤_;rw [Nat.cast_natAbs,Int.cast_abs];exact g.bb.trans_eq box
    exact_mod_cast z
  have v2u : v₂≤ internalWidth N e := by
    have z : (v₂:ℝ)≤ internalWidth N e := by change (g.B.natAbs:ℝ)≤_;rw [Nat.cast_natAbs,Int.cast_abs];exact g.bB.trans_eq box
    exact_mod_cast z
  have e₁ : ShortScorePhysicalWidth.outer N q h v₁ s=A :=
    FifthSeparatedPair.extent N n g root.q a.h g.b s root.qpos a.hpos a.bpos deg sigma
  have e₂ : ShortScorePhysicalWidth.outer N q h' v₂ t=B' :=
    FifthSeparatedPair.extent N n g root.q a.h' g.B t root.qpos a.h'pos a.Bpos deg sigma
  obtain ⟨τp,sumτ⟩ := PhysicalPairOmission.angles g n
  have τ1 : τ≤1 := by
    by_contra! v
    have prod := mul_pos (sub_pos.mpr v) (add_pos τp zero_lt_one)
    change corr g n^2+τ^2=1 at sumτ
    nlinarith only [prod,sumτ,sq_nonneg (corr g n)]
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have W0 : 0≤W := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) H0
  have ⟨Ylo,_,_⟩ := cut e θ θ0 nextLe ehi
  have Y0 : 0≤Y₀ := (mul_nonneg (by norm_num) H0).trans Ylo
  have aY0 : 0≤rootScale N*Y₀ := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) Y0
  have Yprice : H N≤2048*levelY e' := by change H N≤2048*Y₀; change (24/25:ℝ)*H N≤Y₀ at Ylo;linarith only [Ylo,H0]
  have d1 : (1:ℝ)≤mainDegree N := Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1)
  have dU : (mainDegree N:ℝ)≤2048*rootScale N := by nlinarith only [dims.degreeHigh,rpow_nonneg (zero_le_one.trans geo.1) (1/3:ℝ)]
  have det := FifthChildAlgebra.fullDeterminantSize g n root (internalWidth N e) box.le
  have kV : k≤2*(internalWidth N e)^2 := (Nat.le_mul_of_pos_left k qp).trans det
  obtain ⟨hN,kN,klog⟩ := integers e h k θ elo ehi θ0 θhi nextLe hp hV kp kV
  obtain ⟨h'N,_,_⟩ := integers e h' k θ elo ehi θ0 θhi nextLe h'p hV' kp kV
  have Kp : 0<(k:ℝ)/τ := div_pos (Nat.cast_pos.mpr kp) τp
  have Kcap : (k:ℝ)/τ≤8*(internalWidth N e:ℝ)^2/q := by
    simpa only [Nat.cast_one,mul_one,one_mul,div_eq_mul_inv] using
      periodAngle g n root a 1 (internalWidth N e:ℝ) box.le sabs tabs
  have strict₁ := spectral e q h v₁ p₁ θ s ((k:ℝ)/τ) elo ehi θ0 nextLe qp qY hp hV v1l v1u s0 su
    o.spectralParent.1 o.spectralParent.2 Kp Kcap
  have strict₂ := spectral e q h' v₂ p₂ θ t ((k:ℝ)/τ) elo ehi θ0 nextLe qp qY h'p hV' v2l v2u t0 tu
    o'.spectralParent.1 o'.spectralParent.2 Kp Kcap
  rw [e₁,←mul_div_assoc,←Nat.cast_mul] at strict₁
  rw [e₂,←mul_div_assoc,←Nat.cast_mul] at strict₂
  have lognative (m : ℕ) (mp : 0<m) : log (m:ℝ)≤log ((m:ℝ)/τ) :=
    log_le_log (Nat.cast_pos.mpr mp)
      ((le_div_iff₀ τp).mpr (mul_le_of_le_one_right (Nat.cast_nonneg m) τ1))
  have m₁ := mul_pos hp kp
  have m₂ := mul_pos h'p kp
  have raw₁ : (W+rootScale N*Y₀)/10≤15*log A-33*log ((h*k:ℕ):ℝ)-15*log (p₁:ℝ) := by
    linarith only [strict₁,lognative (h*k) m₁]
  have raw₂ : (W+rootScale N*Y₀)/10≤15*log B'-33*log ((h'*k:ℕ):ℝ)-15*log (p₂:ℝ) := by
    linarith only [strict₂,lognative (h'*k) m₂]
  obtain ⟨rp,rhalf,⟨G⟩,tr₁⟩ := mesh e' (h*k) p₁ (mainDegree N) A d1 dU m₁ o.spectralParent.1 ap Yprice
    (by change (1/10:ℝ)*(W+rootScale N*Y₀)≤_; linarith only [raw₁])
  obtain ⟨_,_,⟨G'⟩,tr₂⟩ := mesh e' (h'*k) p₂ (mainDegree N) B' d1 dU m₂ o'.spectralParent.1 bp Yprice
    (by change (1/10:ℝ)*(W+rootScale N*Y₀)≤_; linarith only [raw₂])
  let r := exp (-(printedMeshCost N 100 (mainDegree N)))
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
  have KL : log (K:ℝ)≤10*Y₀ := (log_le_log (Nat.cast_pos.mpr Kp') (Nat.cast_le.mpr Kk)).trans klog
  have debtL : W/2048≤debt := by dsimp only [debt];linarith only [W0,aY0]
  let S := 32*257*L N
  let D₁ := ⌊A⌋₊
  let D₂ := ⌊B'⌋₊
  refine ⟨G.grid,G'.grid,?_⟩
  have outer₁ := ref₀ e q h v₁ θ s o elo ehi θ0 θhi nextLe qp qY hp hV hN v1l v1u s0 su
  have outer₂ := ref₀ e q h' v₂ θ t o' elo ehi θ0 θhi nextLe qp qY h'p hV' h'N v2l v2u t0 tu
  dsimp only at outer₁ outer₂
  rw [e₁] at outer₁
  rw [e₂] at outer₂
  have i₀ : Slot G.grid := (⟨0,G.nonempty⟩,true)
  have i₁ : Slot G'.grid := (⟨0,G'.nonempty⟩,true)
  let lW := fun i : Slot G.grid => leftWindow g n root a (chart G.grid i)
  let rW := fun i : Slot G'.grid => rightWindow g n root a (chart G'.grid i)
  have prep₁ (i : Slot G.grid) : Nonempty (SignedPhysicalPlane.Prepared (h:=h) (K:=K) (lW i) kp o.ask N Y₀
      (maxTilt 2048) J (power 2048) 2 v T vr u₀ R δ S P₀ D₁) := by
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
    have ar := prices e q h v₁ k K θ s l (lW i) o c elo ehi θ0 θhi nextLe qp qY hp hV v1l v1u s0 su
      Kp' hN (Kk.trans kN) same floor
    dsimp only at ar
    rw [e₁] at ar
    have dl : W/2048≤c.debt := del ▸ debtL
    obtain ⟨lo,_,⟨p⟩⟩ := ar near far room₁ room₂ KL len dl
    have rad : RadialReferenceCharge.admitted o.ask vr (log ((D₁:ℝ)/c.x)) S D₁ c.x h := by
      apply sideRef o vr S
      intro m hm
      have bm := o.parentBounds hm
      have h := radial e q h v₁ m l θ s elo ehi θ0 θhi nextLe qp qY hp hV v1l v1u s0 su bm.1 bm.2
      dsimp only at h
      rw [e₁] at h
      rw [cx]
      simpa only [S,D₁,l,show (256:ℝ)+1=257 by norm_num] using (h near far).2
    exact ⟨⟨_,c,same,lo,p,rad,narrow,bounded⟩⟩
  have prep₂ (i : Slot G'.grid) : Nonempty (SignedPhysicalPlane.Prepared (h:=h') (K:=K) (rW i) kp o'.ask N Y₀
      (maxTilt 2048) J (power 2048) 2 v T vr u₀ R δ S P₀ D₂) := by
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
    have ar := prices e q h' v₂ k K θ t l (rW i) o' c elo ehi θ0 θhi nextLe qp qY h'p hV' v2l v2u t0 tu
      Kp' h'N (Kk.trans kN) same floor
    dsimp only at ar
    rw [e₂] at ar
    have dl : W/2048≤c.debt := del ▸ debtL
    obtain ⟨lo,_,⟨p⟩⟩ := ar near far room₁ room₂ KL len dl
    have rad : RadialReferenceCharge.admitted o'.ask vr (log ((D₂:ℝ)/c.x)) S D₂ c.x h' := by
      apply sideRef o' vr S
      intro m hm
      have bm := o'.parentBounds hm
      have h := radial e q h' v₂ m l θ t elo ehi θ0 θhi nextLe qp qY h'p hV' v2l v2u t0 tu bm.1 bm.2
      dsimp only at h
      rw [e₂] at h
      rw [cx]
      simpa only [S,D₂,l,show (256:ℝ)+1=257 by norm_num] using (h near far).2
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
  obtain ⟨ηh,ηq⟩ := oscillation g n (mainDegree N) d1 sabs tabs gap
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
  have stepx : x.step=((h*k:ℕ):ℝ) := (ShortScorePhysicalWidth.leftAxisRadius N n g root a j deg sigma).2
  have stepy : y.step=((h'*k:ℕ):ℝ) := (FifthSourcePositiveRows.rightAxisRadius N n g root a j deg sigma).2
  rw [←stepx] at θ₁ θ₂ tail₁
  rw [←stepy] at θ₃ θ₄ tail₂
  have cover := plane g n root a form K e' e' Kp' ⟨z,split⟩ o.ask o'.ask G.grid G'.grid D₁ D₂
    Y₀ (N.size:ℝ) R δ L₁ L₂ S outer₁.1 outer₂.1 (Nat.cast_nonneg _) R0 δ0 L10 L20 ηh ηq
    xIn covx yIn covy θ₁ θ₄ θ₂ θ₃ left right
  have wbound : g.width≤(parentV N:ℝ) := box.trans_le
    (Nat.cast_le.mpr ((widthRange elo ehi).2.trans ranges.widthHigh))
  obtain ⟨tailA,tailB⟩ := tails g n deg wbound sigma
  have small : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-(100*H N)) := by
    apply exp_le_exp.mpr
    change -(4096*H N+80*(D N)^(13/100:ℝ)+H N)≤_
    linarith only [H0,rpow_nonneg (zero_le_one.trans geo.1) (13/100:ℝ)]
  refine ⟨G.outer,G'.outer,G.step,G'.step,G.count.symm,G'.count.symm,outer₁.2.1,outer₂.2.1,outer₁.2.2,outer₂.2.2,
    fun m => ⟨f₁ m,f₂ m⟩,?_⟩
  change 8*((x.step:ℝ)+2*L₁)/x.width≤exp (-(100*H N)) at tail₁
  change 8*((y.step:ℝ)+2*L₂)/y.width≤exp (-(100*H N)) at tail₂
  dsimp only [D₁,D₂,S] at cover
  dsimp only [x,y,j] at tail₁ tail₂
  exact cover.trans (by linarith only [tail₁,tail₂,tailA,tailB,small,(exp_pos (-(100*H N))).le])

end OriginalMainPhysicalVolume

#print axioms OriginalMainPhysicalVolume.integerSize
#print axioms OriginalMainPhysicalVolume.complete
