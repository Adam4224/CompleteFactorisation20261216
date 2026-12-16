module

public import PhysicalModeComparison
public import OriginalMainCountAtPrintedStep

@[expose] public section

/-! Astra 6.2. Uniform reference prices for the internal main descent
at its actual field degree, coefficient width, and integer radii. -/
noncomputable section
namespace MainOuterReferences
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint MainInternalPhysicalScale OriginalMainCalibration
open OriginalUniformSignedScales FifthOwnRationalPopulation
open AuxiliaryOuterReferences (Site)
open scoped Topology BigOperators Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def radius {M V : ℕ} (N q : ℕ) (u : Site M V) := ⌊ShortScorePhysicalWidth.outer N q u.h u.b u.t⌋₊

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) (θ : ℝ)
      (v w : Site (M N) (internalWidth N e)) (o : Mode e (next N e θ) ω ω0),
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
      v.h≤N → 0<ShortScorePhysicalWidth.sigma N →
      PhysicalPointTest.ref o.ask (radius N q w) w.h≤
        AuxiliaryOuterBand.factor ω*PhysicalPointTest.ref o.ask (radius N q v) v.h := by
  obtain ⟨P₀,pop⟩ := eventually_atTop.mp (PhysicalAllowedComparison.population rh grh)
  filter_upwards [PhysicalOuterComparison.compare rh 8192 (by norm_num),dividedAnchors rh 0 (by norm_num),
    AuxiliaryOuterBand.guard P₀,cutBounds,MainInternalPhysicalScale.bounds,scaleTop.eventually_ge_atTop 2,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0] with N law anchor ready cuts bd a1 jp
  intro e q θ v w o elo ehi θ0 θhi cut qp qc hn sig
  have cc := cuts e θ θ0 cut ehi
  apply PhysicalModeComparison.lift ω0 (exp_pos _).le o
  · intro P lo
    obtain ⟨pl,sz⟩ := ready _ _ _ cc.1 lo v.pos hn
    exact pop P pl v.h v.pos sz
  · intro p p' pp pc pp' pc' oct oct'
    let M' := M N
    let V := internalWidth N e
    let c := 8*(N.size:ℝ)^11*(ShortScorePhysicalWidth.sigma N:ℝ)/(q:ℝ)
    have cr : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr jp) _))
      (Nat.cast_pos.mpr sig)) (Nat.cast_pos.mpr qp)
    have np : 0<mainDegree N := Nat.cast_pos.mp ((mul_pos (by norm_num : (0:ℝ)<8299/10000)
      ((by norm_num : (0:ℝ)<2).trans_le a1)).trans_le bd.degreeLow)
    have du : (mainDegree N:ℝ)≤2048*rootScale N := bd.degreeHigh.trans
      (mul_le_mul_of_nonneg_right (by norm_num) ((by norm_num : (0:ℝ)≤2).trans a1))
    have prod : 0<M'*V := v.pos.trans_le v.high
    have mp : 0<M' := Nat.pos_of_mul_pos_right prod
    have vp : 0<V := Nat.pos_of_mul_pos_left prod
    have ax (u : Site M' V) : PhysicalOuterSpan.axis (mainDegree N) c u.h u.b u.t=
        ShortScorePhysicalWidth.outer N q u.h u.b u.t := by dsimp only [PhysicalOuterSpan.axis,ShortScorePhysicalWidth.outer,c];ring
    have A (u : Site M' V) (k : ℕ) (kp : 0<k) (kc : k≤2^e) := by
      let z := ShortScorePhysicalWidth.outer N q u.h u.b u.t
      have z0 : 0≤z := by
        change 0≤ShortScorePhysicalWidth.outer N q u.h u.b u.t
        rw [←ax u]
        exact mul_nonneg (mul_nonneg (mul_nonneg cr.le (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)
      exact anchor e q u.h u.b k θ u.t z elo ehi θ0 θhi cut qp qc u.pos u.high
        u.left u.right u.t0 u.t1 kp kc (by rw [rpow_zero,mul_one];exact div_le_self z0 (by norm_num)) le_rfl
    have va := A v p pp pc
    have wa := A w p' pp' pc'
    have fr := PhysicalOuterSpan.box ((by norm_num : (1:ℝ)≤2).trans a1) np du cr (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp)
      v.low (by exact_mod_cast v.high) w.low (by exact_mod_cast w.high)
      v.left (Nat.cast_le.mpr v.right) w.left (Nat.cast_le.mpr w.right) v.t0 v.t1 w.t0 w.t1
      pp pp' oct oct' (by rw [ax v];exact va.1) (by rw [ax w];exact wa.1)
    rw [ax v,ax w] at fr
    have hi := va.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num : (289/100:ℝ)≤3)
      ((by norm_num : (0:ℝ)≤2).trans a1))
    exact law _ _ _ _ _ pp va.2.1 pp' wa.2.1 va.2.2.1 hi cc.1 cc.2.1 fr

end MainOuterReferences
#print axioms MainOuterReferences.original
