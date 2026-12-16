module

public import AuxiliaryPhysicalSetupGuard
public import MainInternalSpectral
import all AuxiliaryPhysicalSetupGuard

@[expose] public section

/-! Astra 6.2. The original main field tape uses its own width,
with the same derivative and exact gcd semantics as the auxiliary field. -/
noncomputable section
namespace MainPhysicalSetupGuard
open Filter Real Finset Polynomial
open FieldIncidences (Form)
open FifthWindowCase FifthOwnRationalPopulation IntegerInputScales
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open ShortScorePhysicalWidth (sigma)
open FiniteGaussianCost (radius)
open MainExecutedNormHeight (Supported)
open MainParentChildIncidences (tapeForm)
open AuxiliaryPhysicalSetupGuard (discarded sameDerivative perturbation)
open PhysicalPublicPolynomial (polynomial)
open PublicAnchorGuards (derivativeSample)
open scoped Classical Topology
open private widthOfRadius from AuxiliaryPhysicalSetupGuard
set_option maxRecDepth 18000
set_option maxHeartbeats 5400000

private theorem headIn (N : ℕ) (s : ℤ) (tail : List (Option ℤ))
    (supported : Supported N (some s::tail)) : s∈FiniteGaussianCost.points (sigma N) N.size := by
  have h : s.natAbs≤radius (sigma N) N.size := supported 0
  have hs : (s.natAbs:ℤ)≤radius (sigma N) N.size := by exact_mod_cast h
  apply mem_Icc.mpr
  by_cases sg : 0≤s
  · rw [Int.natAbs_of_nonneg sg] at hs
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : s≤0)] at hs
    omega

theorem finite {N n Q r : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (f : Form (n+2)) (large : 64≤N.size) (degreeSize : n+2≤N.size) (sp : 0<sigma N)
    (width : 2*radius (sigma N) N.size<N)
    (qUnit : IsUnit (Q:ZMod N)) (twoUnit : IsUnit (2:ZMod N)) :
    DyadicCoefficientDraw.tape (sigma N) N.size (n+2)
      (fun xs=>if discarded N Q r f xs then (1:ℝ) else 0)≤
      3/(sigma N:ℝ)+2*exp (-(N.size:ℝ)^10) := by
  let A := AuxiliaryGaussianSetupGuard.hit (sigma N) N.size N (polynomial f) (fun tail=>perturbation tail*X) r Q
  let B := fun xs : List (Option ℤ)=> if none∈xs ∨ A xs then (1:ℝ) else 0
  have qi : IsUnit ((Q:ℤ):ZMod N) := by exact_mod_cast qUnit
  have eq (xs : List (Option ℤ)) (len : xs.length=n+2)
      (support : Supported N xs) :
      (if discarded N Q r f xs then (1:ℝ) else 0)=B xs := by
    by_cases lost : none∈xs
    · simp only [discarded,B,lost,true_or,if_true]
    · cases xs with
      | nil => simp at len
      | cons z tail =>
        cases z with
        | none => exact (lost (List.mem_cons_self ..)).elim
        | some s =>
          simp only [discarded,B,AuxiliaryGaussianSetupGuard.hit,A,lost,false_or]
          apply ite_cond_congr
          apply propext
          rw [GuardedPublicDependency.guardUnit_zero_iff,sameDerivative f s tail len lost]
          simp only [headIn N s tail support,true_and]
  rw [MainExecutedCoefficientSupport.original N (n+2) sp _ B eq]
  exact AuxiliaryGaussianSetupGuard.original sp large (n+1)
    (by omega) (polynomial f) (fun tail=>perturbation tail*X) r Q (widthOfRadius width) qi twoUnit

theorem radiusFullRoom : ∀ᶠ N : ℕ in atTop,2*radius (sigma N) N.size+1<N := by
  filter_upwards [MainExecutedNormHeight.scales] with N h
  obtain ⟨m5,d4,_,rad⟩ := h
  let m := M N
  have m0 : 0<m := (by decide : 0<5).trans_le m5
  have mm : 5≤m := m5
  have strict : 2*m^2+1<m^4 := by
    have sq : 5≤m^2 := mm.trans (Nat.le_self_pow (by decide : 2≠0) m)
    have edge : 5*m^2≤m^2*m^2 := Nat.mul_le_mul_right _ sq
    have sq0 : 0<m^2 := Nat.pow_pos m0
    rw [←pow_add,show 2+2=4 by decide] at edge
    omega
  have pow : m^4≤N := (Nat.pow_le_pow_right m0 d4).trans (MainExecutedNormHeight.heightPow N)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ rad) 1).trans_lt (strict.trans_le pow)

theorem sigmaComparison : ∀ᶠ N : ℕ in atTop,AuxiliaryPrintedScales.noise N≤sigma N := by
  filter_upwards [AuxiliaryPrintedScales.noiseCost.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<69/100)),
    MainInternalSpectral.sourceWidth,FifthOwnSeparated.coefficientPrices,workTop.eventually_gt_atTop 0]
    with N small pv co wp
  have σ0 : 0<(sigma N:ℝ) := Nat.cast_pos.mpr co.2.2.1
  have ν0 : 0<(AuxiliaryPrintedScales.noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sz0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le co.1)
  have sz1 : 1≤(N.size:ℝ) := Nat.one_le_cast.mpr ((by decide : 1≤64).trans co.1)
  have vp : 0<(parentV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have cap : (69/100:ℝ)*workScale N≤log (sigma N:ℝ) := by
    rw [sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (pow_ne_zero _ vp.ne') (pow_ne_zero _ sz0.ne'),
      log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [pv,log_nonneg sz1]
  exact Nat.cast_le.mp ((log_le_log_iff ν0 σ0).mp (((div_lt_iff₀ wp).mp small).le.trans cap))

theorem actual (K : ℝ) (positive : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] [Nontrivial (ZMod N)],∀n, n+2=mainDegree N →
    ∀Q r : ℕ,∀f : Form (n+2),IsUnit (Q:ZMod N) → IsUnit (2:ZMod N) →
    DyadicCoefficientDraw.tape (sigma N) N.size (n+2)
      (fun xs=>if discarded N Q r f xs then (1:ℝ) else 0)≤exp (-(K*H N)) := by
  filter_upwards [radiusFullRoom,sigmaComparison,FifthOwnSeparated.coefficientPrices,
    AuxiliaryPhysicalSetupGuard.eventualPrice K positive] with N wr compare p cap
  intro ne nz n deg Q r f qu two
  have sp : 0<sigma N := p.2.2.1
  have degBound : mainDegree N≤N.size := (Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans p.2.1
  have less : 3/(sigma N:ℝ)≤3/(AuxiliaryPrintedScales.noise N:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr compare)
  exact (finite f p.1 (deg.symm ▸ degBound) sp ((Nat.le_succ _).trans_lt wr) qu two).trans
    ((add_le_add_left less _).trans cap)

end MainPhysicalSetupGuard
#print axioms MainPhysicalSetupGuard.finite
#print axioms MainPhysicalSetupGuard.actual
