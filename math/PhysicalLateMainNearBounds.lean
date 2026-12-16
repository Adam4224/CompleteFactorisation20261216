module

public import PhysicalLateMainCalibration
public import Mathlib.Data.Nat.Size
public import PhysicalPairedPositive

@[expose] public section

/-! Astra 6.2. Central interval caps for every actual late main angle, including lattice pairs whose directions almost coincide. -/
noncomputable section
namespace PhysicalLateMainNearBounds
open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open NativeLateMainSchedule
open NativeLateMainGeometry (childExponent sourceExponent)
open NativeLateMainDenominator (outer)
open PhysicalLateMainSourceBounds (profile)
open OriginalUniformSignedScales (levelY)
open PhysicalPointTest (ref)
open scoped Classical Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

private theorem geomY (e : ℕ) : levelY e=FifthHighBoxes.E e:=by
  simp [levelY,FifthHighBoxes.E,log_pow]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) (i : Fin 5) :
    PhysicalPairedPositive.Bounds (profile k i):=by
  constructor
  · intro T ω P₀ ω0
    filter_upwards [OriginalMainNearScale.capFromIndices T ω P₀ ω0,
      PhysicalLateMainSourceBounds.ranges late,NativeLateMainGeometry.actual late,
      NativeLateMainDenominator.dividedAnchors late rh 0 (by norm_num),
      (PhysicalLateMainCalibration.actual rh grh late i).bandFloor 0 ω (by norm_num) ω0,
      NativeLateMainDenominator.outerRange late,PhysicalLateMainMargins.integers late,
      timeTop.eventually_ge_atTop 100,scaleTop.eventually_ge_atTop 1000] with N cap param geo a floor extent prices H100 a1000
    intro q h b K len t G o qp qc hp hL hU bL bU t0 t1 kp ku Gp Y X γ b₀ Glog long
    let Z:=outer k N q h b t
    have ⟨Zp,lo,_⟩:=extent i q h b t qp qc hp hU bL bU t0 t1
    have range : Z/(2*((childCeiling k N i:ℕ):ℝ)^(0:ℝ))≤Z:=by
      rw [rpow_zero,mul_one];exact div_le_self Zp.le (by norm_num)
    have A:=a i q h b o.edge t Z qp qc hp hU bL bU t0 t1 o.edgeBounds.1 o.edgeBounds.2 range le_rfl
    have cost (p : ℕ) (pp : 0<p) (pu : p≤sourceCeiling k N i):=prices i h K p hp hU kp ku pp pu
    have paid:=cost o.edge o.edgeBounds.1 o.edgeBounds.2
    have low : (24/25:ℝ)*H N≤Y:=(param i).childLow
    have yhigh : Y≤workScale N:=by change levelY (childExponent k N i)≤_;rw [geomY];exact (geo i).childSmall
    have lo' : (rootScale N/4)*Y≤log Z:=by change _*levelY (childExponent k N i)≤_;rw [geomY];exact lo
    have yp : 1≤Y:=by linarith only [low,H100]
    have guard:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤rootScale N/4 by linarith only [a1000]) (zero_le_one.trans yp)
    have X13 : 13≤X:=Nat.le_floor ((log_le_log_iff (by norm_num : (0:ℝ)<13) Zp).mp
      (by linarith only [guard,lo',low,H100,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]))
    have den:= (floor q h b t Z o qp qc hp hL hU bL bU t0 t1 range le_rfl).2
    have bl : exp (-H N)≤b₀:=(exp_le_exp.mpr (by linarith only [H100])).trans den
    have upper : FixedContentBand.index (childExponent k N i) X o.edge≤3*rootScale N:=A.2.2.2.1.trans (by linarith only [a1000])
    have out:=cap _ _ h K X len G o hp paid.1 kp paid.2.1 X13 Gp low yhigh A.2.2.1 upper
      (fun p pp pu=>(cost p pp pu).2.2.2) bl Glog paid.2.2.1 long
    exact ⟨out.1,X13,bl,out.2⟩
  ·
    filter_upwards [PhysicalLateMainSourceBounds.ranges late,geometry,InputDegreeScale.logTop.eventually_ge_atTop 2,
      timeTop.eventually_ge_atTop 100,eventually_gt_atTop (0:ℕ)] with N par geo input big np
    intro ξ ξp ξb Y G
    let V := sourceWidth k N i
    have Vp : 0<V := Nat.pow_pos (by decide)
    have Vr := (Nat.cast_pos.mpr Vp : (0:ℝ)<V)
    have vUpper : log (V:ℝ)≤(69/20:ℝ)*Y+1 := (par i).widthChild
    have xp := log_le_log ξp ξb
    change log ξ≤log (8*(V:ℝ)^2) at xp
    rw [log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ Vr.ne'),log_pow] at xp
    have Rp : (0:ℝ)<N.size := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
    have L := log_le_log Rp (show (N.size:ℝ)≤3*log (N:ℝ) by linarith only [logSize np,input])
    rw [log_mul (by norm_num : (3:ℝ)≠0) (by linarith only [input] : log (N:ℝ)≠0)] at L
    change log (N.size:ℝ)≤log 3+lam N at L
    have lm : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1)
      (one_le_rpow geo.1 (by norm_num : (0:ℝ)≤1/3))
    have yp : (0:ℝ)<((2^childExponent k N i:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have rp := mul_pos (by norm_num : (0:ℝ)<16) (pow_pos Rp 11)
    refine ⟨mul_pos (mul_pos rp yp) ξp,?_⟩
    change log (16*(N.size:ℝ)^11*(((2^childExponent k N i:ℕ):ℝ))*ξ)≤2048*Y
    rw [log_mul (mul_pos rp yp).ne' ξp.ne',log_mul rp.ne' yp.ne',log_mul (by norm_num) (pow_pos Rp 11).ne',log_pow]
    norm_num only [Nat.cast_ofNat] at *
    change log 16+11*log (N.size:ℝ)+Y+log ξ≤2048*Y
    have yl : (24/25:ℝ)*H N≤Y := (par i).childLow
    linarith only [vUpper,xp,L,lm,yl,big,log_nonneg (by norm_num : (1:ℝ)≤2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
end PhysicalLateMainNearBounds
#print axioms PhysicalLateMainNearBounds.actual
