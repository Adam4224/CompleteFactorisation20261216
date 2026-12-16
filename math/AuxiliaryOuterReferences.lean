module

public import PhysicalOuterComparison
public import PhysicalOuterSpan

@[expose] public section

/-! Astra 6.2. Uniform comparison of the actual integer smooth-density
references at two physical points and two parents of the same octave. -/
noncomputable section
namespace AuxiliaryOuterReferences
open Filter Real IntegerInputScales ActualFieldDegree FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryPrintedEndpoint
open AuxiliaryDividedAnchors AuxiliarySignedScales
open scoped Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

structure Site (M V : ℕ) where
  h : ℕ
  b : ℕ
  t : ℝ
  pos : 0<h
  low : (M:ℝ)*(V:ℝ)/8≤h
  high : h≤M*V
  left : (V:ℝ)/2≤b
  right : b≤V
  t0 : 0≤t
  t1 : t≤1

def radius {M V : ℕ} (N q : ℕ) (v : Site M V) := ⌊outer d N q v.h v.b v.t⌋₊

theorem original (rh : RiemannHypothesis) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p p' : ℕ)
      (v w : Site (height d N) (alphabet d (value R.width) N)),
      0<q → q≤alphabet mainD 2048 N → 0<p → p≤alphabet mainD 2048 N →
      0<p' → p'≤alphabet mainD 2048 N → p≤2*p' → p'≤2*p →
      FixedContentBand.dens (exponent R N) (radius N q w) p'≤
        exp (160*8192+1)*FixedContentBand.dens (exponent R N) (radius N q v) p := by
  filter_upwards [PhysicalOuterComparison.compare rh 8192 (by norm_num),scales row,
    window rh row 0 1 0 (by norm_num) (by norm_num),scaleTop.eventually_ge_atTop 1,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0] with N law par anchor a1 Mp jp
  intro q p p' v w qp qc pp pc pp' pc' oct oct'
  let M := height d N
  let V := alphabet d (value R.width) N
  let c := 8*(N.size:ℝ)^11*(noise N:ℝ)/(q:ℝ)
  have cr : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr jp) _))
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))) (Nat.cast_pos.mpr qp)
  have np : 0<degree d N := Nat.cast_pos.mp (zero_lt_one.trans_le par.2.2.1 : (0:ℝ)<_)
  have ax (u : Site M V) :
      PhysicalOuterSpan.axis (degree d N) c u.h u.b u.t=outer d N q u.h u.b u.t := by
    dsimp only [PhysicalOuterSpan.axis,outer,c]
    ring
  have A (u : Site M V) (k : ℕ) (kp : 0<k) (kc : k≤alphabet mainD 2048 N) := by
    let z := outer d N q u.h u.b u.t
    have z0 : 0≤z := by dsimp only [z,outer];positivity
    exact anchor q u.h u.b k u.t z qp u.pos kp qc kc u.low (by exact_mod_cast u.high)
      u.left u.right u.t0 u.t1 (by rw [rpow_zero,mul_one];exact div_le_self z0 (by norm_num)) le_rfl
  have va := A v p pp pc
  have wa := A w p' pp' pc'
  have fr := PhysicalOuterSpan.box a1 np par.2.2.2.1 cr (Nat.cast_pos.mpr Mp)
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)) : (0:ℝ)<V)
    v.low (by exact_mod_cast v.high) w.low (by exact_mod_cast w.high)
    v.left (Nat.cast_le.mpr v.right) w.left (Nat.cast_le.mpr w.right) v.t0 v.t1 w.t0 w.t1
    pp pp' oct oct' (by rw [ax v];exact va.1) (by rw [ax w];exact wa.1)
  rw [ax v,ax w] at fr
  have ul : rootScale N≤10*FixedContentBand.index (exponent R N) (radius N q v) p := by
    have z := va.2.2.1
    change rootScale N≤FixedContentBand.index (exponent R N) (radius N q v) p at z
    linarith only [a1,z]
  exact law _ _ _ _ _ pp va.2.1 pp' wa.2.1 ul va.2.2.2.1 par.1 par.2.1 fr

end AuxiliaryOuterReferences
#print axioms AuxiliaryOuterReferences.original
