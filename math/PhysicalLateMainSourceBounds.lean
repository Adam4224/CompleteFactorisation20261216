module

public import PhysicalPairedVolume
public import PhysicalLateMainGaussian

@[expose] public section

/-! Astra 6.2. Integer geometry of the varying main source boxes, including determinant and progression lengths. -/
noncomputable section
namespace PhysicalLateMainSourceBounds
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation (fieldHeight)
open NativeLateMainSchedule
open MainRoutedSchedule (route Bands centre radius)
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop rootIdentity)
open OriginalUniformSignedScales (levelY)
open scoped Topology Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

def profile (k : ℕ) (i : Fin 5) : PhysicalPairedVolume.Profile where
  degree:=mainDegree
  noise:=sigma k
  width:=fun N=>sourceWidth k N i
  height:=fieldHeight
  rootCap:=fun N=>childCeiling k N i
  parent:=fun N=>levelBits k N (route i)
  child:=fun N=>levelBits k N (route i+1)

theorem oldNoise {k : ℕ} (late : 15≤k) (N : ℕ) : ShortScorePhysicalWidth.sigma N≤sigma k N:=by
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_right (by decide)
  have z:=NativeLateMainIncoming.baseMonotone late N
  change boxBits (topBits N) (FifthWindowCase.baseBits N)≤boxBits (topBits N) (NativeLateMainSchedule.baseBits k N)
  unfold boxBits
  omega

theorem center {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ (n q y Q r V : ℕ) (c b : ℕ→ℤ)
    (t : ZMod q) (v : ℕ×ℕ),n+2=mainDegree N → 0<q → Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    FifthChildAlgebra.PointData q y (fieldHeight N) V Q r t v →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤b j ∧ b j≤1) →
    |((FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r c b) v:ℤ):ℝ)/(q:ℝ)|≤
      PhysicalPairedVolume.extent N (mainDegree N) (sigma k N) q (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)/2:=by
  filter_upwards [OriginalMainRootedResidual.actualCenter] with N bound
  intro n q y Q r V c b t v deg qp hQ hr p anchor digits bits
  have cx:=bound n q y Q r V c b t v deg qp hQ hr p anchor digits bits
  refine cx.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  unfold FifthChildPairAtSearch.radius ShortScorePhysicalWidth.outer PhysicalPairedVolume.extent
  gcongr
  exact_mod_cast oldNoise late N

structure Bounds (S : PhysicalPairedVolume.Profile) (N : ℕ) : Prop where
  widthLow : (3/500:ℝ)*workScale N≤log (S.width N:ℝ)
  widthHigh : log (S.width N:ℝ)≤(350/1000:ℝ)*workScale N
  childLow : (24/25:ℝ)*H N≤levelY (S.child N)
  childWidth : levelY (S.child N)≤log (S.width N:ℝ)
  widthChild : log (S.width N:ℝ)≤(69/20:ℝ)*levelY (S.child N)+1
  parentWidth : levelY (S.parent N)≤2*log (S.width N:ℝ)
  parentTop : levelY (S.parent N)≤(698/1000:ℝ)*workScale N
  heightCap : log (S.height N:ℝ)≤(121/100:ℝ)*workScale N

theorem ranges {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀i : Fin 5,Bounds (profile k i) N:=by
  filter_upwards [actualBands late,PhysicalLateMainGaussian.sourceTop late,MainInternalRational.terminalLog,
    MainInternalPhysicalScale.bounds,FifthOwnRationalPopulation.mainRanges,workTop.eventually_ge_atTop 0] with N bands top terminal data main w0
  intro i
  let e:=levelBits k N (route i)
  let e':=nextBits k N e
  let b:=NativeLateMainSchedule.baseBits k N
  let V:=sourceWidth k N i
  let wb:=widthBits k N e
  have v : V=2^wb:=rfl
  have wlog : log (V:ℝ)=(wb:ℝ)*log 2:=by rw [v,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have l2 : 0<log (2:ℝ):=log_pos (by norm_num)
  have one : log (2:ℝ)≤1:=by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have bs : Bands N i (centre N i):=mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have bb:=bands i _ bs
  have ylog (u : ℕ) : levelY u=(u:ℝ)*log 2:=by simp only [levelY,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have eL : e≤2*wb:=by dsimp only [wb,widthBits,boxBits];omega
  have wc : 10000*wb≤5001*e+5099*b+10000:=by dsimp only [wb,widthBits,boxBits,b];omega
  have yc : b≤e':=le_max_left _ _
  have wR : (5001/10000:ℝ)*e+(5099/10000:ℝ)*b≤theta N e*(e':ℝ):=by
    have θp : 0<theta N e:=by unfold theta;split <;> norm_num
    have ceil : proposal k N e (theta N e)≤(e':ℝ):=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have g:=(div_le_iff₀ θp).mp ceil
    have pay:=mul_nonneg (interiorRange late).1 (Nat.cast_nonneg (timeBits N) : 0≤(timeBits N:ℝ))
    change (5001/10000:ℝ)*e+(5099/10000:ℝ)*b+interior k*timeBits N≤(e':ℝ)*theta N e at g
    linarith only [g,pay]
  have tu : theta N e≤69/20:=by unfold theta;split <;> norm_num
  have sb : (wb:ℝ)≤(69/20:ℝ)*e'+1:=by
    have h : (10000:ℝ)*wb≤5001*e+5099*b+10000:=by exact_mod_cast wc
    linarith only [h,wR,mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg e' : 0≤(e':ℝ))]
  have low : (3/500:ℝ)*workScale N≤log (V:ℝ):=by
    have l:=bb.widthLarge
    have b:=main.1
    change (3/5:ℝ)*workScale N≤FifthHighBoxes.E (topBits N) at b
    linarith only [l,b]
  have hi : log (V:ℝ)≤(350/1000:ℝ)*workScale N:=by
    have h:=bb.widthSmall
    have t : FifthHighBoxes.E (topBits N)≤(698/1000:ℝ)*workScale N:=data.top
    linarith only [h,t,w0]
  have bcut:= (NativeLateMainIncoming.baseMonotone late N).trans yc
  have ycut : (24/25:ℝ)*H N≤levelY e':=terminal.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) bcut)))
  have eV : 2^e'≤V:=bb.rootFits.trans (Nat.div_le_self _ _)
  have cV : levelY e'≤log (V:ℝ):=log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr eV)
  refine ⟨low,hi,ycut,cV,?_,?_,?_,data.height⟩
  · change log (V:ℝ)≤(69/20:ℝ)*levelY e'+1
    rw [wlog,ylog]
    linarith only [mul_le_mul_of_nonneg_right sb l2.le,one]
  · change levelY e≤2*log (V:ℝ)
    rw [wlog,ylog]
    have z : (e:ℝ)≤2*wb:=by exact_mod_cast eL
    linarith only [mul_le_mul_of_nonneg_right z l2.le]
  · change levelY e≤_
    rw [ylog]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (top i).1) l2.le).trans data.top
end PhysicalLateMainSourceBounds
#print axioms PhysicalLateMainSourceBounds.ranges
#print axioms PhysicalLateMainSourceBounds.center
