module

public import AuxiliaryCroppedDensity
public import FifthChildAnyModulus

@[expose] public section

/-! Astra 6.2. Auxiliary cofactor endpoints evaluated on the actual
original rational box, also after a bounded incoming-prime division. -/
noncomputable section
namespace AuxiliaryPointDensity
open Filter Real IntegerInputScales ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open scoped Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

theorem cap (δ R : ℝ) (dp : 0<δ) (rp : 0<R) :
    ∀ᶠ N : ℕ in atTop,∀l : ℕ,0<l → l≤alphabet δ R N → log (l:ℝ)≤(R+1)*H N := by
  filter_upwards [(alphabetScale δ R dp rp).eventually (gt_mem_nhds (lt_add_one R)),timeTop.eventually_gt_atTop 0] with N c hp
  intro l lp lhi
  exact (log_le_log (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr lhi)).trans ((div_lt_iff₀ hp).mp c).le

def radius (δ : ℝ) (N q Q r : ℕ) (v : ℕ×ℕ) :=
  outer δ N q (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)

theorem actual (rh : RiemannHypothesis) (δ E δc T δr R C ε : ℝ)
    (dp : 0<δ) (ep : 0<E) (dc : 0<δc) (tp : 0<T) (dr : 0<δr) (rp : 0<R) (Cp : 0≤C) (slack : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q p y0 Q r : ℕ,0<q → 0<p →
    q≤alphabet δr R N → p≤alphabet δr R N →
    Q∈fieldPrimes (height δ N) → r∈offsets (height δ N) → ∀s : ZMod q,∀v∈
    childBox q y0 (height δ N) (alphabet δ E N) Q r s,∀l : ℝ,
    let y := alphabet δc T N
    let X := radius δ N q Q r v/(p:ℝ)
    X/(2*(y:ℝ)^C)≤l → l≤X →
    0<⌊l⌋₊ ∧ exp (-(((1/δ+δ*E)/(3*T)+ε)*H N))≤SmoothRatios.Ψ y ⌊l⌋₊/(⌊l⌋₊:ℕ) := by
  filter_upwards [AuxiliaryCroppedDensity.endpointDensity rh δ E δc T (R+1) C ε dp ep dc tp Cp slack,
    cap δr R dr rp] with N law logcap
  intro q p y0 Q r qp pp qhi phi hQ hr s v hv l y X low high
  let M := height δ N
  let V := alphabet δ E N
  have d : PointData q y0 M V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q y0 M V Q r s hQ hr v hv
  let h := (FifthSourceUnit.step Q r v).natAbs
  have heq : h=2*FifthSourceIdealPair.rationalHeight Q r v := by
    rw [show h=(FifthSourceUnit.step Q r v).natAbs from rfl,stepHeight d,Int.natAbs_mul];rfl
  have hc : M*V≤8*h := by rw [heq];have z := d.heightLower;omega
  have hlow : (M:ℝ)*(V:ℝ)/8≤h := (div_le_iff₀ (by norm_num)).mpr (by
    have z : (M:ℝ)*(V:ℝ)≤8*(h:ℝ) := by exact_mod_cast hc
    linarith only [z])
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip d
  exact law q h v.2 p ((v.1:ℝ)/v.2) l qp pp (Int.natAbs_pos.mpr (stepPositive d).ne') hlow
    (by exact_mod_cast stepBound d) bL (denominatorLe d.denominator) t0 (t1.trans (by norm_num))
    (logcap q qp qhi) (logcap p pp phi) low high

end AuxiliaryPointDensity
#print axioms AuxiliaryPointDensity.actual
