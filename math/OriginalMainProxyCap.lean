module

public import OriginalMainRootedResidual

@[expose] public section

/-! Astra 6.2. The same clipped scalar proxy is bounded on every original
rational environment. No separated partner is used in the cap. -/
noncomputable section
namespace OriginalMainProxyCap

open Filter Real Finset IntegerInputScales FifthWindowCase MainInternalRational FifthIncomingNormalization
open MainInternalPhysicalEndpoint OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open PhysicalPointTest SignedPhysicalScore PhysicalGeometricCells
open scoped Topology Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

theorem point (rh : RiemannHypothesis) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (e q h b : ℕ) (θ t : ℝ) (o : Mode e (next N e θ) ω ω0),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
    0<h → h≤M N*internalWidth N e → h≤N → (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e →
    0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let d := ref o.ask ⌊X⌋₊ h
    ∀m : ℕ,
    let f := OriginalMainRootedResidual.residual N h o.ask X m
    let proxy := (test o.ask).read m-f
    |f|≤1 ∧ 0≤proxy ∧ proxy≤2*(h.size:ℝ)*exp (4+32*257*L N)*d := by
  obtain ⟨vr,compare⟩ := RadialReferenceCharge.actual rh
  filter_upwards [outerRange,cutBounds,radialAt rh 256 vr (by norm_num),
    dividedAnchors rh 256 (by norm_num),saddleScale 20 1 (by norm_num),
    scaleTop.eventually_ge_atTop 2048,timeTop.eventually_ge_atTop 100]
    with N outer cut radial anchors saddle large Hbig
  intro e q h b θ t o elo ehi θ0 θ1 ne qp qY hp hV _hN bL bU t0 t1 X d m f proxy
  let e' := next N e θ
  let y : ℕ := 2^e'
  let a := rootScale N
  let Y := logCut N e θ
  let r := exp (-(printedMeshCost N 100 (mainDegree N)))
  let B' := X/(y:ℝ)^(256:ℝ)
  let J := radialCount X r B'
  have ⟨Xp,XL,_⟩ := outer e q h b θ t elo ehi θ0 θ1 ne qp qY hp hV bL bU t0 t1
  have ⟨Ylo,YU,_⟩ := cut e θ θ0 ne ehi
  change (24/25:ℝ)*H N≤Y at Ylo
  have Y1 : 1≤Y := by linarith only [Ylo,Hbig]
  have Yp := zero_lt_one.trans_le Y1
  have r0 : 0<r := exp_pos _
  have y1 : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have yp := zero_lt_one.trans_le y1
  have Bp : 0<B' := div_pos Xp (rpow_pos_of_pos yp _)
  have BX : B'≤X := div_le_self Xp.le (one_le_rpow y1 (by norm_num))
  have base : 4≤B' := by
    apply (log_le_log_iff (by norm_num) Bp).mp
    dsimp only [B']
    rw [log_div Xp.ne' (rpow_pos_of_pos yp _).ne',log_rpow yp]
    change _≤log X-256*Y
    have c := mul_le_mul_of_nonneg_right large Yp.le
    change (2048:ℝ)*Y≤a*Y at c
    linarith only [XL,c,Y1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  obtain ⟨j,last,next⟩ := PhysicalGeometricCells.stop Bp BX r0
  have next' : level X r (j+1)<B' := by
    rw [PhysicalGeometricCells.edge (X:=X) r0 j] at next
    exact (mul_lt_mul_iff_right₀ (by linarith only [r0] : 0<1+r)).mp next
  have Jj : J=j := radialCountAt Xp.le r0 ⟨last,next'⟩
  have a0 : 0≤a := by linarith only [large]
  have W0 : 0≤workScale N := Yp.le.trans YU
  have YL : H N≤20*levelY e' := by change H N≤20*Y;linarith only [Ylo,Y1]
  have YH : levelY e'≤20*ShortDescent.work N := YU.trans (le_mul_of_one_le_left W0 (by norm_num))
  have body (i : Fin J) :
      let x := node X r (i.val+1)
      0≤correctedRef o.ask h x ∧ correctedRef o.ask h x≤(h.size:ℝ)*exp (4+32*257*L N)*d := by
    intro x
    have leJ : i.val+1≤j := Jj ▸ Nat.succ_le_of_lt i.isLt
    have enough := last.trans (down Xp.le r0 leJ)
    have real0 : 0≤level X r (i.val+1) := Bp.le.trans enough
    have small := Nat.lt_floor_add_one (level X r (i.val+1))
    change level X r (i.val+1)<(x:ℝ)+1 at small
    have near : X/(2*(y:ℝ)^(256:ℝ))≤(x:ℝ) := by
      rw [mul_comm (2:ℝ),←div_div]
      change B'/2≤(x:ℝ)
      linarith only [small,enough,base]
    have far : (x:ℝ)≤X := (Nat.floor_le real0).trans (by
      simpa only [level,pow_zero,div_one] using down Xp.le r0 (Nat.zero_le (i.val+1)))
    have phase (p : ℕ) (pj : p∈parents o.ask h) :=
      let pb := o.parentBounds pj
      anchors e q h b p θ t (x:ℝ) elo ehi θ0 θ1 ne qp qY hp hV bL bU t0 t1 pb.1 pb.2 near far
    have fit (p : ℕ) (pj : p∈parents o.ask h) : 0<FixedContentBand.beta e' x p := by
      let u := FixedContentBand.index e' x p
      have ⟨_,_,uL,uH,_⟩ := phase p pj
      rw [show ⌊(x:ℝ)⌋₊=x by simp] at uL uH
      change a≤10*u at uL
      change u≤(289/100:ℝ)*a at uH
      have u0 : 0≤u := by linarith only [uL,a0]
      obtain ⟨_,_,_,_,s,_,_⟩ := saddle e' u (by change a≤20*u;linarith only [uL,u0])
        (by change u≤20*a;linarith only [uH,a0]) YL YH
      have id : u*Y=log ((x:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
      change 3/4≤SmoothRatios.saddle e' (u*Y) at s
      rw [id] at s
      exact (by norm_num : (0:ℝ)<3/4).trans_le s
    have ⟨pos,cap⟩ := UnitReferenceCeiling.reference o.ask h x hp fit
    have data (p : ℕ) (pj : p∈parents o.ask h) :=
      let pb := o.parentBounds pj
      radial e q h b p x θ t elo ehi θ0 θ1 ne qp qY hp hV bL bU t0 t1 pb.1 pb.2 near far
    have good : RadialReferenceCharge.admitted o.ask vr (log ((⌊X⌋₊:ℝ)/x)) (32*257*L N) ⌊X⌋₊ x h := by
      cases o with
      | ordinary => simpa only [show (256:ℝ)+1=257 by norm_num,X,Mode.ask,RadialReferenceCharge.admitted] using (data 1 (by simp [Mode.ask,parents])).2
      | octave P w lo hi wt =>
        intro p pj
        simpa only [show (256:ℝ)+1=257 by norm_num] using (data p pj).2
    have bits := (saddle e' a (by change a≤20*a;linarith only [a0])
      (by change a≤20*a;linarith only [a0]) YL YH).1
    have xp : 0<x := Nat.cast_pos.mp ((half_pos Bp).trans_le (by
      rw [show B'/2=X/(2*(y:ℝ)^(256:ℝ)) by dsimp only [B'];rw [div_div,mul_comm _ (2:ℝ)]]
      exact near))
    have X0 : 0<⌊X⌋₊ := xp.trans_le (Nat.le_floor far)
    have s := compare e' ⌊X⌋₊ x h o.ask (32*257*L N) bits X0 xp good
    exact ⟨pos,cap.trans ((mul_le_mul_of_nonneg_left s (Nat.cast_nonneg h.size)).trans_eq (by ring))⟩
  have test := SinglePointResidual.unit o.ask h N J 2 X r (fun i => (body i).1) m
  change |f|≤1 at test
  have bd : 0≤2*(h.size:ℝ)*exp (4+32*257*L N)*d := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (exp_pos _).le) (refNonneg _ _ _)
  refine ⟨test,?_⟩
  change 0≤(PhysicalPointTest.test o.ask).read m-SinglePointResidual.read o.ask h N J 2 X r m ∧
    (PhysicalPointTest.test o.ask).read m-SinglePointResidual.read o.ask h N J 2 X r m≤_
  unfold SinglePointResidual.read
  split
  · rename_i ex
    let i := Classical.choose ex
    let x := node X r (i.val+1)
    let len := length X r i.val
    let c := correctedRef o.ask h x
    let u := (PhysicalPointTest.test o.ask)
    let z := IntegerPhaseDenominator.z N
    let U := IntegerPhaseDenominator.U N 2
    let g := m.gcd (DeterminantExceptions.modulus z h)
    let p := PhysicalSignedPhase.proxy u x len h z U c g
    change 0≤u.read m-(u.read m-p) ∧ u.read m-(u.read m-p)≤_
    rw [sub_sub_cancel]
    have cap := (body i).2
    exact ⟨PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ (body i).1 _,
      (min_le_right _ _).trans (by linarith only [cap])⟩
  · rw [sub_self]
    exact ⟨le_rfl,bd⟩

end OriginalMainProxyCap

#print axioms OriginalMainProxyCap.point
