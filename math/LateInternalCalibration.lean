module

public import LateInternalProfile
public import LateInternalAnchors
public import OriginalMainCalibration

@[expose] public section

/-! Astra 6.2. Full signed cell calibration for a selected genuine rounded
internal depth, uniformly in the mode and its complete parent octave. -/
noncomputable section
namespace LateInternalCalibration

open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open FifthIncomingNormalization (M)
open NativeLateMainSchedule LateInternalGeometry LateInternalEndpoint
open LateInternalProfile
open NativeLateMainDenominator (outer)
open LateInternalAnchors (dividedAnchors)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales (levelY)
open PhysicalPointTest (ref)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 21000

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k)
    (e₀ : ℕ→ℕ) (eligibleAt : ∀ᶠ N in atTop,eligible k N (e₀ N)) :
    PhysicalPairedVolume.Valid (profile k e₀) := by
  let S:=profile k e₀
  have lscale : ∀ᶠ N : ℕ in atTop,(24/25:ℝ)*H N≤levelY (S.child N) ∧
      (1:ℝ)≤S.degree N ∧ (S.degree N:ℝ)≤2048*rootScale N:=by
    filter_upwards [LateInternalProfile.actual late,MainInternalPhysicalScale.bounds,eligibleAt,
      scaleTop.eventually_ge_atTop 0] with N bounds dims eligible ax
    exact ⟨(bounds (e₀ N) eligible).2.2.1,
      Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1),by
        change (mainDegree N:ℝ)≤_;linarith only [dims.degreeHigh,ax]⟩
  have lats : ∀ᶠ N : ℕ in atTop, ∀ (g : BinaryCoefficientLaw.Geometry) (n : ℕ),
        n+2=S.degree N → g.σ=(S.noise N:ℝ) → g.width=(S.width N:ℝ) →
        64*GaussianSlice.tail (N.size:ℝ)≤exp (-(100*H N))/2 ∧
        (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-(100*H N))/16 := by
    filter_upwards [lattice late,eligibleAt] with N eq good
    exact eq (e₀ N) good
  refine ⟨lats,lscale,?_,?_,?_⟩
  · intro C Cg ω C0 Cg1 ω0
    obtain ⟨J,J0,num⟩:=OriginalMainCalibration.retainedParameters rh grh Cg ω Cg1 ω0
    refine ⟨J,J0,?_⟩
    intro v T u₀ P₀
    filter_upwards [num v T u₀ P₀,dividedAnchors late rh C C0,integers late,lscale,
      LateInternalProfile.actual late,eligibleAt,timeTop.eventually_ge_atTop 0,scaleTop.eventually_ge_atTop 0] with
      N fit anchor cost scales geom eligible H0 a0
    intro q h b k₀ K t l w m c qp qc hp _hL hU bL bU t0 t1 kp kU co fl X Y y r near far rL rU long debt u
    let e:=e₀ N
    let e':=cut k N e
    have geo := geom e eligible
    have paid (P : ℕ) (pp : 0<P) (pU : P≤2^e):=cost e eligible h K P hp hU kp kU pp pU
    have cap:=paid 1 (by decide) (Nat.pow_pos (by decide))
    have per (P : ℕ) (pp : 0<P) (pU : P≤2^e) :
        0<c.x ∧ rootScale N≤10*FixedContentBand.index e' c.x P ∧
        FixedContentBand.index e' c.x P≤3*rootScale N ∧ exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e' c.x P:=by
      have pa:=anchor e q h b P t l eligible.1 eligible.2 geo.1 qp qc hp hU bL bU t0 t1 pp pU near far
      rw [fl]
      exact ⟨pa.1,pa.2.2.1,by linarith only [pa.2.2.2.1,a0],
        (exp_le_exp.mpr (by linarith only [H0])).trans pa.2.2.2.2⟩
    exact fit e e' (mainDegree N) h k₀ K w m c hp kp cap.1 cap.2.1 co scales.1 geo.2.2.2.1
      scales.2.1 scales.2.2 (fun P pp pu=>(paid P pp pu).2.2.2) per rL rU cap.2.2.1 long debt
  · intro C vr C0
    filter_upwards [dividedAnchors late rh C C0,dividedAnchors late rh 0 (by norm_num),
      OriginalMainCalibration.radialFromIndices C vr C0,lscale,LateInternalProfile.actual late,
      scaleTop.eventually_ge_atTop 0,outerRange late,eligibleAt] with N anchors outerA radial sc geom a0 ext eligible
    intro q h b p x t qp qc hp _hL hU bL bU t0 t1 pp pu X y near far
    let e:=e₀ N
    have geo := geom e eligible
    have X0 : 0<X:=(ext e q h b t eligible.1 eligible.2 geo.1 qp qc hp hU bL bU t0 t1).1
    have A:=outerA e q h b p t X eligible.1 eligible.2 geo.1 qp qc hp hU bL bU t0 t1 pp pu
      (by simpa only [rpow_zero,mul_one] using! div_le_self X0.le (by norm_num : (1:ℝ)≤2)) le_rfl
    have L:=anchors e q h b p t (x:ℝ) eligible.1 eligible.2 geo.1 qp qc hp hU bL bU t0 t1 pp pu near far
    have Fx : ⌊(x:ℝ)⌋₊=x := by simp
    rw [Fx] at L
    exact ⟨A.1,radial (S.child N) x p X X0 L.1 pp L.2.1 sc.1 geo.2.2.2.1 A.2.2.1
      (A.2.2.2.1.trans (by linarith only [a0])) near far⟩
  · intro C ω C0 ω0
    filter_upwards [dividedAnchors late rh C C0,integers late,lscale,
      OriginalMainCalibration.bandReference rh grh 2048 ω (9655/10000) (5/10000) (by norm_num) ω0 (by norm_num),
      LateInternalProfile.actual late,eligibleAt,timeTop.eventually_ge_atTop 0,workTop.eventually_ge_atTop 0]
      with N anchor cost sc band geom eligible H0 W0
    intro q h b t l m qp qc hp _hL hU bL bU t0 t1 X y near far
    let e:=e₀ N
    let e':=cut k N e
    let V:=width k N e
    have geo := geom e eligible
    have per (p : ℕ) (pp : 0<p) (pu : p≤2^e):=anchor e q h b p t l eligible.1 eligible.2 geo.1
      qp qc hp hU bL bU t0 t1 pp pu near far
    have kfit : 1≤2*V^2:=Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
    have paid (p : ℕ) (pp : 0<p) (pu : p≤2^e):=cost e eligible h 1 p hp hU (by decide) kfit pp pu
    refine ⟨(per 1 (by decide) (Nat.pow_pos (by decide))).1,?_⟩
    cases m with
    | ordinary =>
      exact (exp_le_exp.mpr (by linarith only [H0])).trans (per 1 (by decide) (Nat.pow_pos (by decide))).2.2.2.2
    | octave P weight lo hi wt =>
      let o : Mode e e' ω ω0:=Mode.octave P weight lo hi wt
      have z:=paid (2*P) o.edgeBounds.1 hi
      have yL : H N≤2048*levelY e':=by have x:=sc.1;change (24/25:ℝ)*H N≤levelY e' at x;linarith only [x,H0]
      have yU : levelY e'≤workScale N:=geo.2.2.2.1
      have pL : log ((2*P:ℕ):ℝ)≤2048*ShortDescent.work N:=by change _≤2048*workScale N;linarith only [z.2.2.2,yU,W0]
      have est:=band e' ⌊l⌋₊ h P weight lo wt hp z.1 yL pL
        (fun p pj=>by
          have b:=o.parentBounds (h:=h) pj
          simpa only [neg_mul] using (per p b.1 b.2).2.2.2.2)
      exact (exp_le_exp.mpr (by linarith only [H0])).trans est
end LateInternalCalibration
#print axioms LateInternalCalibration.actual
