module

public import NativeLateMainFixedCentre
public import NativeLateMainFixedResidual
public import MainFibreResidualSquare

@[expose] public section

/-! Astra 6.2. The signed residual is integrated on the original finite
unmarked law for the actual fixed tag, with its diagonal and near pairs. -/
noncomputable section
namespace NativeLateMainFixedResidualMean

open Filter Real Finset IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming hiding residualPrice
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth)
open NativeLateMainFixedCount
open NativeLateMainDenominator (cap)
open NativeLateMainFixedTag (rationalPoints)
open MainRoutedSchedule (Tagged windowBounds xfrac xfracRange)
open MainRoutedRational (lowEdge)
open MainPrivateGenusLimit (Rough)
open FifthIncomingPublic (BaseFamily)
open MainFibreResidualSquare (powerPrice residualPrice)
open scoped Classical BigOperators Topology
set_option maxRecDepth 21500
set_option maxHeartbeats 10500000

def nearConstant : ℝ := 26*(262144^2+1)

theorem roughBand : ∀ᶠ N : ℕ in atTop,∀i p s,
    Rough N → MainRoutedSchedule.Bands N i s → p.Prime → p≤2*lowEdge s → ¬p∣N := by
  filter_upwards [windowBounds,MainRoutedSchedule.smallTime] with N b big
  intro i p s rough band pp hp
  have size := (b i s band).2
  have hi := mul_le_mul_of_nonneg_right (xfracRange i).2 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
  have z : s≤topBits N := Nat.cast_le.mp (show (s:ℝ)≤topBits N by linarith only [size,hi,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)])
  have small : 2*lowEdge s≤2^topBits N := by
    by_cases s0 : s=0
    · subst s
      have top : 1≤topBits N := (by decide : 1≤100000000).trans big.1
      change 2*2^(0-1:ℕ)≤_
      exact (Nat.pow_le_pow_right (by decide) top : 2^1≤_)
    · have a : 2*lowEdge s=2^s := by
        unfold lowEdge
        nth_rw 2 [←Nat.sub_add_cancel (by omega : 1≤s)]
        rw [pow_succ,mul_comm]
      exact a.le.trans (Nat.pow_le_pow_right (by decide) z)
  exact rough p pp (hp.trans small)

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i p,Tagged N i p → Rough N →
      ∀n,n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀base : BaseFamily N n (M N) B₂,
      let c:=centre k N i p
      let R:=fun Q r=>remainder k N i p Q r (base.form Q r)
      0<c ∧ originalMean (M N) (fun Q r=>FifthOwnFieldCount.finiteMean (NativeLateMainSchedule.sigma k N)
        N.size (n+2) (fun x=>(R Q r x)^2))≤16*(16+nearConstant)*residualPrice N*c^2 := by
  have all := (eventually_all_finset (univ : Finset (Fin 5))).mpr
    (fun i _=>NativeLateMainFixedResidual.actual late rh grh i)
  filter_upwards [all,roughBand,NativeLateMainFixedPopulation.original late rh,
    NativeLateMainOwn.referenceFloor late rh,NativeLateMainFixedCentre.pointwise late rh,
    MainFibreResidualSquare.payments,OriginalWeightedExcess.exponentialReserve 7 0 1
      (by norm_num) (by norm_num) (by norm_num),
    scaleTop.eventually_ge_atTop 24000,meshRanges,geometry,timeTop.eventually_ge_atTop 1]
      with N localSq bandR pop floor geometry fee small large meshes geo time
  intro i p tag rough n deg B₂ irr mon fd base c R
  let V:=sourceWidth k N i
  let m:=reference (y N) (M N) V p
  let d:=NativeLateMainDenominator.density k N i 1 V
  let b:=cap k N i 1
  let C:=fun Q r=>(rationalPoints k N i p Q r).card
  let close := fun Q r=>(FifthChildSlopeGrid.pairSet (mesh N) (rationalPoints k N i p Q r)).card
  let P:=powerPrice N
  let η:=residualPrice N
  let J:ℝ:=mesh N
  obtain ⟨mp,square,one,near⟩ := pop i p tag
  obtain ⟨_,dl,cl,_,_⟩ := geometry i p tag
  have dp : 0<d := (exp_pos _).trans_le dl
  have cp : 0<c := (half_pos (mul_pos mp dp)).trans_le cl
  have bp : 0<b := mul_pos (by norm_num) dp
  have p0 : 0≤P := rpow_nonneg (zero_le_one.trans geo.1) _
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have f := floor i p tag
  obtain ⟨pp,s,band,hp⟩ := tag
  have pay := originalMono (M N) _
    (fun Q r=>(C Q r:ℝ)+(P*b^2)*(close Q r:ℝ)+(η*b^2)*(C Q r:ℝ)^2)
    (fun Q hQ r hr => (localSq i (mem_univ _) s n band deg p pp hp
      (fun l lp le=>bandR i l s rough band lp le) irr mon fd base Q hQ r hr).2)
  rw [FifthOwnRationalPopulation.meanAdd,FifthOwnRationalPopulation.meanAdd,originalScale,originalScale] at pay
  have hb' : P/J≤η := by
    have j : (1:ℝ)≤J:=Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshes.1)
    have sq := sqrt_le_sqrt j
    have sq1 : 1≤sqrt J:=by simpa only [sqrt_one] using sq
    have sq0 : 0≤sqrt J:=sqrt_nonneg _
    have sqJ : sqrt J≤J:=by
      nlinarith only [sq_sqrt (zero_le_one.trans j),mul_nonneg sq0 (sub_nonneg.mpr sq1)]
    have res := (div_le_div_of_nonneg_left p0 (zero_lt_one.trans_le sq1) sqJ)
    have h : P/sqrt J≤η := by
      dsimp only [P,J,η]
      rw [FifthChildRationalGrid.meshEq N]
      exact fee.2
    exact res.trans h
  have near' : (P*b^2)*(nearConstant*m^2/J)≤nearConstant*(η*(m*b)^2) := by
    rw [show (P*b^2)*(nearConstant*m^2/J)=nearConstant*((P/J)*(m*b)^2) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg _)) (by norm_num [nearConstant])
  have diag : 1≤η*(m*b^2) := by
    have t := mul_le_mul f (pow_le_pow_left₀ (exp_pos _).le dl 2) (sq_nonneg (exp (-(4/5:ℝ)*H N))) mp.le
    have lower : exp (workScale N/6000)*exp (-(4/5:ℝ)*H N)^2≤m*b^2 := t.trans
      (mul_le_mul_of_nonneg_left (by dsimp only [b,cap];nlinarith only [sq_nonneg d]) mp.le)
    have scale : 24000*H N≤workScale N := mul_le_mul_of_nonneg_right large (show 0≤H N by linarith only [time])
    have powEq : exp (workScale N/6000)*exp (-(4/5:ℝ)*H N)^2=
        exp (workScale N/6000-(8/5:ℝ)*H N) := by rw [←exp_nat_mul,←exp_add];push_cast;congr 1;ring
    rw [powEq] at lower
    have bnd := (exp_le_exp.mpr (show H N≤workScale N/6000-(8/5:ℝ)*H N by linarith only [scale,time])).trans lower
    have s := mul_le_mul (by simpa only [η,residualPrice,zero_add,add_zero,one_mul,neg_mul] using small : exp (-H N)≤η)
      bnd (exp_pos _).le η0
    rw [←exp_add,show -H N+H N=0 by ring,exp_zero] at s
    exact s
  have diag' : 6*m≤6*(η*(m*b)^2) := by
    have t:=mul_le_mul_of_nonneg_right diag (show 0≤6*m by positivity)
    exact (by simpa only [one_mul] using t : _ ≤ η*(m*b^2)*(6*m)).trans_eq (by ring)
  have all := pay.trans (add_le_add (add_le_add one (mul_le_mul_of_nonneg_left near (mul_nonneg p0 (sq_nonneg b))))
    (mul_le_mul_of_nonneg_left square (mul_nonneg η0 (sq_nonneg b))))
  change _≤6*m+(P*b^2)*(nearConstant*m^2/J)+(η*b^2)*(10*m^2) at all
  rw [show (η*b^2)*(10*m^2)=10*(η*(m*b)^2) by ring] at all
  have total : _≤(16+nearConstant)*η*(m*b)^2 := all.trans (by linarith only [diag',near'])
  have mb : m*b≤4*c := by
    change m*(2*d)≤_;linarith only [cl,show m*(2*d)=2*(m*d) by ring]
  have fs := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg mp.le bp.le) mb 2)
    (mul_nonneg (by norm_num [nearConstant]) η0)).trans_eq (by ring : (16+nearConstant)*η*(4*c)^2=16*(16+nearConstant)*η*c^2)
  exact ⟨cp,total.trans fs⟩

end NativeLateMainFixedResidualMean
