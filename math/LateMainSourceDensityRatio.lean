module

public import NativeLateMainPhysicalWeights
public import Batteries.Tactic.OpenPrivate
public import RadialReferenceCharge
import all NativeLateMainPhysicalWeights

@[expose] public section

/-! Astra 6.2. The exact late-source physical anchor can be divided by
its actual incoming prime with only a polynomial loss in ordinary density. -/
noncomputable section
namespace LateMainSourceDensityRatio
open Filter Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (rootScale workScale scaleTop)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards)
open NativeLateMainGeometry (childExponent)
open NativeLateMainDenominator (edge outer density dividedAnchors outerLog)
open MainRoutedSchedule (Bands)
open FifthHighBoxes (E)
open OriginalUniformSignedScales (levelY saddleScale)
open FixedContentBand (dens beta index)
open private floorLog from NativeLateMainPhysicalWeights
open scoped Classical Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s q : ℕ),Bands N i s → 0<q → q≤childCeiling k N i →
    let V:=sourceWidth k N i
    0<density k N i 1 V ∧ 0<density k N i q V ∧
      density k N i q V≤(D N)^(129:ℝ)*density k N i 1 V := by
  obtain ⟨u₀,bound⟩:=RadialReferenceCharge.scalar rh
  filter_upwards [dividedAnchors late rh 0 (by norm_num),actualGuards late,NativeLateMainGeometry.actual late,
    saddleScale 20 (max u₀ 192) (by norm_num),scaleTop.eventually_ge_atTop 200,
    Dtop.eventually_ge_atTop (max 2 (exp 4)),geometry,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp Dtop).eventually_ge_atTop 8]
    with N prices guards shape saddles big wide geo large power
  intro i s q band qp qY V
  let h:=M N*V
  let e:=childExponent k N i
  let Y:=levelY e
  let X₀:=edge k N i 1 V
  let x₀:=edge k N i q V
  let X:=⌊X₀⌋₊
  let x:=⌊x₀⌋₊
  let u:=index e X 1
  let J:=log ((X:ℝ)/x)
  let a:=rootScale N
  have dp:=zero_lt_one.trans_le geo.1
  have a0 : 0≤a := rpow_nonneg dp.le _
  have Hp : 0≤H N := mul_nonneg a0 (zero_le_one.trans geo.2.1)
  have Wp : 0≤workScale N := mul_nonneg a0 Hp
  have v0 : 0<V := (by decide : 0<32).trans_le (guards i s band).widthLarge
  have h0 : 0<h := Nat.mul_pos ((by decide : 0<32).trans_le (guards i s band).fieldLarge) v0
  have half : (V:ℝ)/2≤V := div_le_self (Nat.cast_nonneg _) (by norm_num)
  have data (l : ℕ) (lp : 0<l) (lY : l≤childCeiling k N i) :=
    prices i l h V 1 0 (edge k N i l V) lp lY h0 le_rfl half le_rfl le_rfl zero_le_one
      (by decide) (Nat.pow_pos (by decide)) (by
        have f : 0<edge k N i l V := (outerLog (k:=k) (t:=0) large h0 v0 lp).1
        rw [rpow_zero,mul_one];exact div_le_self f.le (by norm_num)) le_rfl
  have one := data 1 (by decide) (Nat.pow_pos (by decide))
  have many := data q qp qY
  have xp : 0<x := many.1
  have Xp : 0<X := one.1
  have xR : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have XR : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have f : x₀=X₀/(q:ℝ) := by dsimp only [x₀,X₀,edge,outer];simp only [Nat.cast_one,div_one]
  have Xp₀ : 0<X₀ := (outerLog (k:=k) (t:=0) large h0 v0 (by decide : 0<(1:ℕ))).1
  have xX : x≤X := Nat.floor_mono (by rw [f];exact div_le_self Xp₀.le (Nat.one_le_cast.mpr qp))
  have Yeq : Y=E e := by simp [Y,levelY,E,log_pow]
  have lowerY : H N≤20*Y := by
    have r : (200:ℝ)*H N≤workScale N := mul_le_mul_of_nonneg_right big Hp
    have ss : workScale N/200≤Y := Yeq.symm ▸ (shape i).childLarge
    linarith only [r,ss,Hp]
  have upperY : Y≤20*ShortDescent.work N := by
    have ss : Y≤workScale N := Yeq.symm ▸ (shape i).childSmall
    change Y≤20*workScale N
    linarith only [ss,Wp]
  have uL : a≤10*u := one.2.2.1
  have uU : u≤2*a := one.2.2.2.1
  have u0 : 0≤u := by linarith only [a0,uL]
  obtain ⟨e64,uBig,aY,Ya,_,b1,budget⟩ := saddles e u (by change a≤20*u;linarith only [uL,u0])
    (by change u≤20*a;linarith only [uU,a0]) lowerY upperY
  have Yp : 0<Y := (by linarith only [uBig,le_max_right u₀ 192] : 0<u).trans_le aY
  have uY : u*Y=log ((X:ℝ)/((1:ℕ):ℝ)) := div_mul_cancel₀ _ Yp.ne'
  rw [uY] at b1 budget
  change (1-beta e X 1)*Y≤32*TiltedPrimeBand.L u at budget
  have d1 : 0<density k N i 1 V := (exp_pos _).trans_le one.2.2.2.2
  have dq : 0<density k N i q V := (exp_pos _).trans_le many.2.2.2.2
  have logF := (floorLog Xp).2
  have logf := (floorLog xp).1
  change log (X:ℝ)≤log X₀ at logF
  change log x₀-log 2≤log (x:ℝ) at logf
  rw [f,log_div Xp₀.ne' qR.ne'] at logf
  have cap : J≤log (q:ℝ)+log 2 := by dsimp only [J];rw [log_div XR.ne' xR.ne'];linarith only [logF,logf]
  have logQ : log (q:ℝ)≤Y := log_le_log qR (Nat.cast_le.mpr qY)
  have logTwo : log 2≤Y := by
    rw [Yeq,E]
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr ((by decide : 1≤64).trans e64))
      (log_nonneg (by norm_num)))
  have J0 : 0≤J := log_nonneg ((one_le_div xR).mpr (Nat.cast_le.mpr xX))
  have J2 : J≤2*Y := by linarith only [cap,logQ,logTwo]
  have lgU : TiltedPrimeBand.L u≤L N := by
    have z := mul_le_mul_of_nonneg_right power a0
    change 8*a≤(D N)^(2/3:ℝ)*(D N)^(1/3:ℝ) at z
    rw [←rpow_add dp,show (2/3:ℝ)+1/3=1 by norm_num,rpow_one] at z
    have uP : 0<u := by linarith only [uBig,le_max_right u₀ 192]
    apply log_le_log (mul_pos (by norm_num) uP)
    linarith only [uU,z]
  have lgL : 4≤TiltedPrimeBand.L u := by
    have ku : (192:ℝ)≤u := (le_max_right _ _).trans uBig
    have a : log 256≤log (8*u) := log_le_log (by norm_num) (by linarith only [ku])
    rw [show (256:ℝ)=2^8 by norm_num,log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    exact (show (4:ℝ)≤8*0.6931471803 by norm_num).trans
      ((mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num)).trans a)
  have span : |J|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    rw [abs_of_nonneg J0]
    apply J2.trans
    have g := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) lgL 5
    have b := mul_le_mul_of_nonneg_left g Yp.le
    norm_num at b
    linarith only [b,Yp.le]
  have theta0 : 0≤1-beta e X 1 := sub_nonneg.mpr b1
  have tilt : (1-beta e X 1)*J≤64*L N := by
    have t := mul_le_mul_of_nonneg_left J2 theta0
    have c := mul_le_mul_of_nonneg_left (budget.trans (mul_le_mul_of_nonneg_left lgU (by norm_num))) (by norm_num : (0:ℝ)≤2)
    linarith only [t,c,show (1-beta e X 1)*(2*Y)=2*((1-beta e X 1)*Y) by ring]
  have price := bound e X x 1 (64*L N) e64 Xp xp
    ⟨by decide,Nat.one_le_of_lt xp,(le_max_left _ _).trans uBig,aY,Ya,span,tilt⟩
  have LG : L N≤2*log (D N) := by
    change log (2*D N)≤_
    rw [log_mul (by norm_num) dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((le_max_left _ _).trans wide)]
  have LD : 4≤log (D N) := (log_exp (4:ℝ)).symm.le.trans (log_le_log (exp_pos _) ((le_max_right _ _).trans wide))
  have pol : exp (4+64*L N)≤(D N)^(129:ℝ) := by
    rw [rpow_def_of_pos dp,exp_le_exp]
    linarith only [LG,LD]
  exact ⟨d1,dq,price.trans (mul_le_mul_of_nonneg_right pol d1.le)⟩

end LateMainSourceDensityRatio
set_option linter.hashCommand false in
#print axioms LateMainSourceDensityRatio.actual
