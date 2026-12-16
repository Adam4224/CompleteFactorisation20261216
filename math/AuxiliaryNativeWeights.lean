module

public import AuxiliaryObservedTape
public import AuxiliaryOuterReferences

@[expose] public section

/-! Astra 6.2. Deterministic weights at the literal printed auxiliary
cutoffs. They are chosen before the field, root and candidate tapes. -/
noncomputable section
namespace AuxiliaryNativeWeights
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryPrintedEndpoint
open AuxiliaryTaggedPopulation OriginalMainCalibration PhysicalPointTest FixedContentBand
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale tops nums dens)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000

def anchor (R : Row) (N q : ℕ) : ℝ :=
  let M := height d N
  let V := alphabet d (value R.width) N
  outer d N q (M*V) V 0

def reference (R : Row) (N q : ℕ) : ℝ :=
  FixedContentBand.dens (exponent R N) ⌊anchor R N q⌋₊ 1

def own (R : Row) (N q p : ℕ) := AuxiliaryTwentyReferences.ref R N q p*reference R N q

def site (M V : ℕ) (mp : 0<M) (vp : 0<V) : AuxiliaryOuterReferences.Site M V :=
  ⟨M*V,V,0,Nat.mul_pos mp vp,
    (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (1:ℝ)≤8)).trans_eq
      (Nat.cast_mul _ _).symm, le_rfl,div_le_self (Nat.cast_nonneg _) (by norm_num),le_rfl,le_rfl,zero_le_one⟩

theorem anchorDiv (R : Row) (N q : ℕ) : anchor R N q=anchor R N 1/(q:ℝ) := by
  dsimp only [anchor,outer]
  simp only [Nat.cast_one,div_one]

theorem anchorNonneg (R : Row) (N q : ℕ) : 0≤anchor R N q := by
  unfold anchor outer
  positivity

private theorem floorReference (e l : ℕ) (X : ℝ) (xp : 0<⌊X/(l:ℝ)⌋₊) :
    FixedContentBand.dens e ⌊X⌋₊ l≤FixedContentBand.dens e ⌊X/(l:ℝ)⌋₊ 1 := by
  let a : ℝ := (⌊X⌋₊:ℕ)/(l:ℝ)
  let z := ⌊X/(l:ℝ)⌋₊
  have zz : ⌊a⌋₊=z := by dsimp only [a,z];rw [Nat.floor_div_eq_div,Nat.floor_div_natCast]
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr xp
  have za : (z:ℝ)≤a := zz ▸ Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold FixedContentBand.dens PhysicalSmoothProjection.density
  simp only [Nat.cast_one,div_one]
  change SmoothRatios.Ψ (2^e) a/a≤SmoothRatios.Ψ (2^e) (z:ℝ)/(z:ℝ)
  have eq : SmoothRatios.Ψ (2^e) a=SmoothRatios.Ψ (2^e) (z:ℝ) := by
    simp only [SmoothRatios.Ψ,zz,Nat.floor_natCast]
  rw [eq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) zr za

theorem dividedRatio (rh : RiemannHypothesis) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p l : ℕ,0<q → q≤AuxiliaryPrintedProfile.childCap R N →
    0<p → p≤parentCap R N → 0<l → l≤parentCap R N → p≤2*l → l≤2*p →
    FixedContentBand.dens (exponent R N) ⌊anchor R N q⌋₊ p≤(D N)^(132:ℝ)*reference R N l := by
  obtain ⟨v,radial⟩ := RadialReferenceCharge.scalar rh
  let C := exp (160*8192+1)
  filter_upwards [AuxiliaryCellCalibration.radial rh row 1 v (by norm_num),
    AuxiliaryOuterReferences.original rh row,window rh row 0 1 0 (by norm_num) zero_lt_one,
    AuxiliarySignedScales.scales row,AuxiliaryTwentyReferences.compare (posDegree R).1 (realRow row).2.1
      constants.2.2.1 (by norm_num : (0:ℝ)<2048)
      ((realRow row).2.2.2.2.1.trans ((realRow row).2.2.2.1.trans_lt (by norm_num))),
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0,
    Dtop.eventually_ge_atTop (max 4 (max (exp 4) C)),geometry,
    (AuxiliaryRationalReference.alphTop mainD 2048 constants.2.2.1 (by norm_num)).eventually_ge_atTop 2]
    with N radialAt compare atPoint scales childUpper Mp large geo two
  intro q p l qp qcap pp ph lp lh pl lP
  let M := height d N
  let V := alphabet d (value R.width) N
  let h := M*V
  let u := site M V Mp (Nat.pow_pos (by decide))
  let X := anchor R N 1
  let Xq := anchor R N q
  let x := ⌊Xq⌋₊
  let Y := AuxiliaryPrintedProfile.childCap R N
  let e := exponent R N
  have pcap := scales.2.2.2.2.1
  have qY : q≤alphabet mainD 2048 N := qcap.trans childUpper
  have one : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have atAnchor (j p : ℕ) (jp : 0<j) (jc : j≤alphabet mainD 2048 N)
      (pp : 0<p) (pc : p≤alphabet mainD 2048 N) :=
    atPoint j h V p 0 (anchor R N j) jp u.pos pp jc pc u.low (by exact_mod_cast u.high)
      u.left u.right u.t0 u.t1 (by
        rw [rpow_zero,mul_one]
        exact div_le_self (anchorNonneg R N j) (by norm_num)) le_rfl
  have x2 : 2≤x := (atAnchor q 2 qp qY (by decide) two).2.1
  have xp : 0<x := (by decide : 0<2).trans_le x2
  have Xq0 := anchorNonneg R N q
  have xle : (x:ℝ)≤Xq := Nat.floor_le Xq0
  have X0 := anchorNonneg R N 1
  have form : Xq=X/(q:ℝ) := anchorDiv R N q
  have leX : Xq≤X := by rw [form];exact div_le_self X0 (Nat.one_le_cast.mpr qp)
  have near : X/(2*(Y:ℝ)^(1:ℝ))≤(x:ℝ) := by
    rw [rpow_one,mul_comm (2:ℝ),←div_div]
    have yq : X/(Y:ℝ)≤Xq := by
      rw [form]
      exact div_le_div_of_nonneg_left X0 (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr qcap)
    have x1 : (1:ℝ)≤x := Nat.one_le_cast.mpr xp
    exact (div_le_div_of_nonneg_right yq (by norm_num)).trans (by linarith only [Nat.lt_floor_add_one Xq,x1])
  have r := radialAt 1 h V l x 0 (by decide) one u.pos u.low u.high u.left u.right u.t0 u.t1 lp lh near (xle.trans leX)
  have bits : 64≤e := (atAnchor 1 l (by decide) one lp (lh.trans pcap)).2.2.2.2.2.1
  have rw₀ := radial e ⌊X⌋₊ x l (32*((1:ℝ)+1)*L N) bits r.1 xp r.2
  have comp := compare q l p u u qp qY lp (lh.trans pcap) pp (ph.trans pcap) lP pl
  change FixedContentBand.dens e x p≤C*FixedContentBand.dens e x l at comp
  have rhs := (atAnchor l 1 lp (lh.trans pcap) (by decide) one).1
  have old : FixedContentBand.dens e ⌊X⌋₊ l≤reference R N l := by
    dsimp only [reference]
    rw [anchorDiv R N l]
    exact floorReference e l X (by rw [←anchorDiv R N l];exact rhs)
  have dp := zero_lt_one.trans_le geo.1
  have d4 : 4≤D N := (le_max_left _ _).trans large
  have dlog := log_le_log (exp_pos 4) ((le_max_left _ _).trans ((le_max_right _ _).trans large))
  rw [log_exp] at dlog
  have capC : C≤D N := (le_max_right _ _).trans ((le_max_right _ _).trans large)
  have LL : L N≤2*log (D N) := by
    change log (2*D N)≤2*log (D N)
    rw [log_mul (by norm_num) dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((by norm_num : (2:ℝ)≤4).trans d4)]
  have sat : C*exp (4+32*((1:ℝ)+1)*L N)≤(D N)^(132:ℝ) := by
    apply (mul_le_mul_of_nonneg_right capC (exp_pos _).le).trans
    conv_lhs => arg 1; rw [←exp_log dp]
    rw [←exp_add,rpow_def_of_pos dp,exp_le_exp]
    linarith only [dlog,LL,log_nonneg geo.1]
  have target0 : 0≤reference R N l := refNonneg (.ordinary (e:=e)) ⌊anchor R N l⌋₊ h
  calc
    _ ≤ C*FixedContentBand.dens e x l := comp
    _ ≤ C*(exp (4+32*((1:ℝ)+1)*L N)*reference R N l) :=
      mul_le_mul_of_nonneg_left (rw₀.trans (mul_le_mul_of_nonneg_left old (exp_pos _).le)) (exp_pos _).le
    _ = (C*exp (4+32*((1:ℝ)+1)*L N))*reference R N l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right sat target0

end AuxiliaryNativeWeights
#print axioms AuxiliaryNativeWeights.dividedRatio
