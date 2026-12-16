module

public import PhysicalLateMainMargins

@[expose] public section

/-! Astra 6.2. Analytic calibration of every retained signed window at the moving main cutoffs. -/
noncomputable section
namespace PhysicalLateMainCalibration
open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open NativeLateMainSchedule
open NativeLateMainGeometry (childExponent sourceExponent)
open NativeLateMainDenominator (outer dividedAnchors)
open PhysicalLateMainSourceBounds (profile)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales (levelY)
open PhysicalPointTest (ref)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000

private theorem geomY (e : ℕ) : levelY e=FifthHighBoxes.E e:=by
  simp [levelY,FifthHighBoxes.E,log_pow]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) (i : Fin 5) :
    PhysicalPairedVolume.Valid (profile k i):=by
  let S:=profile k i
  have lscale : ∀ᶠ N : ℕ in atTop,(24/25:ℝ)*H N≤levelY (S.child N) ∧
      (1:ℝ)≤S.degree N ∧ (S.degree N:ℝ)≤2048*rootScale N:=by
    filter_upwards [PhysicalLateMainSourceBounds.ranges late,MainInternalPhysicalScale.bounds,
      scaleTop.eventually_ge_atTop 0] with N bounds dims ax
    exact ⟨(bounds i).childLow,Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1),
      by change (mainDegree N:ℝ)≤_;linarith only [dims.degreeHigh,ax]⟩
  refine ⟨(PhysicalLateMainGaussian.actual late).mono (fun N h=>h i),lscale,?_,?_,?_⟩
  · intro C Cg ω C0 Cg1 ω0
    obtain ⟨J,J0,num⟩:=OriginalMainCalibration.retainedParameters rh grh Cg ω Cg1 ω0
    refine ⟨J,J0,?_⟩
    intro v T u₀ P₀
    filter_upwards [num v T u₀ P₀,dividedAnchors late rh C C0,PhysicalLateMainMargins.integers late,lscale,
      NativeLateMainGeometry.actual late,timeTop.eventually_ge_atTop 0,scaleTop.eventually_ge_atTop 0] with N fit anchor cost scales geo H0 a0
    intro q h b k₀ K t l w m c qp qc hp _hL hU bL bU t0 t1 kp kU co fl X Y y r near far rL rU long debt u
    let e:=sourceExponent k N i
    let e':=childExponent k N i
    have paid (P : ℕ) (pp : 0<P) (pU : P≤2^e):=cost i h K P hp hU kp kU pp pU
    have cap:=paid 1 (by decide) (Nat.pow_pos (by decide))
    have per (P : ℕ) (pp : 0<P) (pU : P≤2^e) :
        0<c.x ∧ rootScale N≤10*FixedContentBand.index e' c.x P ∧
        FixedContentBand.index e' c.x P≤3*rootScale N ∧ exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e' c.x P:=by
      have pa:=anchor i q h b P t l qp qc hp hU bL bU t0 t1 pp pU near far
      rw [fl]
      exact ⟨pa.1,pa.2.2.1,by linarith only [pa.2.2.2.1,a0],(exp_le_exp.mpr (by linarith only [H0])).trans pa.2.2.2.2⟩
    exact fit e e' (mainDegree N) h k₀ K w m c hp kp cap.1 cap.2.1 co scales.1 (show levelY (childExponent k N i)≤workScale N by rw [geomY];exact (geo i).childSmall)
      scales.2.1 scales.2.2 (fun P pp pu=>(paid P pp pu).2.2.2) per rL rU cap.2.2.1 long debt
  · intro C vr C0
    filter_upwards [dividedAnchors late rh C C0,dividedAnchors late rh 0 (by norm_num),
      OriginalMainCalibration.radialFromIndices C vr C0,lscale,NativeLateMainGeometry.actual late,
      scaleTop.eventually_ge_atTop 0,NativeLateMainDenominator.outerRange late] with N anchors outerA radial sc geo a0 ext
    intro q h b p x t qp qc hp _hL hU bL bU t0 t1 pp pu X y near far
    have X0 : 0<X:=(ext i q h b t qp qc hp hU bL bU t0 t1).1
    have A:=outerA i q h b p t X qp qc hp hU bL bU t0 t1 pp pu
      (by simpa only [rpow_zero,mul_one] using! div_le_self X0.le (by norm_num : (1:ℝ)≤2)) le_rfl
    have L:=anchors i q h b p t (x:ℝ) qp qc hp hU bL bU t0 t1 pp pu near far
    have Fx : ⌊(x:ℝ)⌋₊=x := by simp
    rw [Fx] at L
    exact ⟨A.1,radial (S.child N) x p X X0 L.1 pp L.2.1 sc.1 (show levelY (childExponent k N i)≤workScale N by rw [geomY];exact (geo i).childSmall) A.2.2.1
      (A.2.2.2.1.trans (by linarith only [a0])) near far⟩
  · intro C ω C0 ω0
    filter_upwards [dividedAnchors late rh C C0,PhysicalLateMainMargins.integers late,lscale,
      OriginalMainCalibration.bandReference rh grh 2048 ω (4/5) (1/10) (by norm_num) ω0 (by norm_num),
      NativeLateMainGeometry.actual late,timeTop.eventually_ge_atTop 0,workTop.eventually_ge_atTop 0] with N anchor cost sc band geo H0 W0
    intro q h b t l m qp qc hp _hL hU bL bU t0 t1 X y near far
    let e:=sourceExponent k N i
    let e':=childExponent k N i
    have per (p : ℕ) (pp : 0<p) (pu : p≤2^e):=anchor i q h b p t l qp qc hp hU bL bU t0 t1 pp pu near far
    have kfit : 1≤2*(sourceWidth k N i)^2:=by
      have w : 0<sourceWidth k N i:=Nat.pow_pos (by decide)
      exact Nat.mul_pos (by decide) (Nat.pow_pos w)
    have paid (p : ℕ) (pp : 0<p) (pu : p≤2^e):=cost i h 1 p hp hU (by decide) kfit pp pu
    refine ⟨(per 1 (by decide) (Nat.pow_pos (by decide))).1,?_⟩
    cases m with
    | ordinary =>
      exact (exp_le_exp.mpr (by linarith only [H0])).trans (per 1 (by decide) (Nat.pow_pos (by decide))).2.2.2.2
    | octave P weight lo hi wt =>
      let o : Mode e e' ω ω0:=Mode.octave P weight lo hi wt
      have z:=paid (2*P) o.edgeBounds.1 hi
      have yL : H N≤2048*levelY e':=by have x:=sc.1;change (24/25:ℝ)*H N≤levelY e' at x;linarith only [x,H0]
      have yU : levelY e'≤workScale N:=(show levelY (childExponent k N i)≤workScale N by rw [geomY];exact (geo i).childSmall)
      have pL : log ((2*P:ℕ):ℝ)≤2048*ShortDescent.work N:=by change _≤2048*workScale N;linarith only [z.2.2.2,yU,W0]
      have est:=band e' ⌊l⌋₊ h P weight lo wt hp z.1 yL pL
        (fun p pj=>by
          have b:=o.parentBounds (h:=h) pj
          simpa only [neg_mul] using (per p b.1 b.2).2.2.2.2)
      exact (exp_le_exp.mpr (by linarith only [H0])).trans est
end PhysicalLateMainCalibration
#print axioms PhysicalLateMainCalibration.actual
