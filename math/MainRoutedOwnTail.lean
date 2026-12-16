module

public import MainRoutedOwnCenter
public import MainRoutedOwnCount
public import FifthCleanOctaves
public import MainRoutedOwnPair
public import MainRoutedOwnTailCore

@[expose] public section

/-! Astra 6.2. The native half-mean tail on the rational-good fibres
of the first three printed source routes. -/
noncomputable section
namespace MainRoutedOwnTail
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule hiding radius
open MainRoutedOwnPoint MainRoutedOwnNative MainRoutedOwnPair MainRoutedOwnCenter
open OriginalMainLocalCount FifthOwnFieldCount MainRoutedOwnCount
open FifthOwnRationalPopulation (fieldHeight workScale scaleTop)
open scoped Classical Topology BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 24000000

def price (N : ℕ) : ℝ := (D N)^(-7*IntegerInputScales.B N)
def ratio : ℝ := AuxiliaryOuterBand.factor 1
def closeConstant : ℝ := 52*(262145:ℝ)^2

private theorem ratioPositive : 0<ratio := (exp_pos _).trans_le (le_max_left _ _)

private theorem prices :
    ∀ᶠ N : ℕ in atTop,
    (exceptionCoefficient N+(cap N)^2)*closeConstant*ratio^2/(ShortDescent.angleBins N:ℝ)≤price N ∧
    2*exp ((193/100:ℝ)*H N-workScale N/6000)≤price N ∧
    (cap N+1)*rate N≤price N ∧
    2*exp (-((N.size:ℝ)^10))≤price N ∧
    3*price N≤1/512 ∧ price N≤1/32 ∧
    201*price N≤(D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [OriginalMainLocalCount.scalarPrices,OriginalWeightedExcess.meshPrices 8 600011 1
      (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.exponentialReserve 8 0 2 (by norm_num) (by norm_num) (by norm_num),
    MainRoutedOwnPair.scalarTapeDebt, Dtop.eventually_ge_atTop (max 2000 (closeConstant*ratio^2)),
    scaleTop.eventually_ge_atTop 24000, Ltop.eventually_ge_atTop (100000000:ℝ),
    IntegerInputScales.schedule 2,IntegerInputScales.geometry,FifthOwnSeparated.coefficientPrices] with
    N scalar mesh diagonal tape Dlarge abig Llarge sched geo coeff
  let x := D N
  let b := IntegerInputScales.B N
  let ell := L N
  let j := (N.size:ℝ)
  have xp := zero_lt_one.trans_le geo.1
  have b1 : 1≤b := sched.2.2.2.2.1
  have x2 : 2≤x := (by norm_num : (2:ℝ)≤2000).trans ((le_max_left _ _).trans Dlarge)
  have lb : 1≤ell := (by norm_num : (1:ℝ)≤100000000).trans Llarge
  have H0 : 0≤H N := (pow_nonneg (zero_le_one.trans lb) 16).trans sched.2.2.2.2.2.2.1
  have Jp : 0<(ShortDescent.angleBins N:ℝ) := Nat.cast_pos.mpr mesh.1
  have xb : x≤x^b := (rpow_one x).symm.le.trans (rpow_le_rpow_of_exponent_le geo.1 b1)
  have hEt : x^b*x^(-8*b)=price N := by rw [price,←rpow_add xp];congr 1;ring
  have a0 : 0≤closeConstant*ratio^2 := by unfold closeConstant;positivity
  have Bcap : exceptionCoefficient N+(cap N)^2≤x^(600011:ℝ) := by
    have q : (cap N)^2≤x^(600010:ℝ) := by
      change (x^(17000:ℝ))^2≤_
      rw [pow_two,←rpow_add xp]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have s : exceptionCoefficient N≤x^(600010:ℝ) := scalar.1
    have bnd := mul_le_mul_of_nonneg_right x2 (rpow_nonneg xp.le (600010:ℝ))
    change 2*x^(600010:ℝ)≤x*x^(600010:ℝ) at bnd
    have eqR : x*x^(600010:ℝ)=x^(600011:ℝ) := by
      nth_rw 1 [←rpow_one x]
      rw [←rpow_add xp]
      norm_num [x]
    rw [eqR] at bnd
    linarith only [q,s,bnd]
  have Ccap : closeConstant*ratio^2≤x^b := ((le_max_right _ _).trans Dlarge).trans xb
  have near : (exceptionCoefficient N+(cap N)^2)*closeConstant*ratio^2/
      (ShortDescent.angleBins N:ℝ)≤price N := by
    have q := mul_le_mul_of_nonneg_right Bcap a0
    rw [←mul_assoc] at q
    have z := div_le_div_of_nonneg_right q Jp.le
    apply z.trans
    have mm : 1/(ShortDescent.angleBins N:ℝ)≤x^(-(8*b+600011)) := mesh.2.1
    have p := mul_le_mul_of_nonneg_left mm (mul_nonneg a0 (rpow_nonneg xp.le (600011:ℝ)))
    have e : x^(600011:ℝ)*x^(-(8*b+600011))=x^(-8*b) := by rw [←rpow_add xp];congr 1;ring
    calc
      _ = closeConstant*ratio^2*x^(600011:ℝ)*(1/(ShortDescent.angleBins N:ℝ)) := by ring
      _ ≤ closeConstant*ratio^2*x^(600011:ℝ)*x^(-(8*b+600011)) := p
      _ = closeConstant*ratio^2*x^(-8*b) := by rw [mul_assoc,e]
      _ ≤ x^b*x^(-8*b) := mul_le_mul_of_nonneg_right Ccap (rpow_nonneg xp.le _)
      _ = price N := hEt
  have diag : 2*exp ((193/100:ℝ)*H N-workScale N/6000)≤price N := by
    have time : 24000*H N≤workScale N := mul_le_mul_of_nonneg_right abig H0
    have red : (193/100:ℝ)*H N-workScale N/6000≤ -2*H N := by linarith only [time,H0]
    have base : exp (-2*H N)≤x^(-8*b) := by simpa only [add_zero,neg_mul,x,b] using diagonal
    exact ((mul_le_mul_of_nonneg_left ((exp_le_exp.mpr red).trans base) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (x2.trans xb) (rpow_nonneg xp.le _))).trans_eq hEt
  have rate' : rate N≤56*exp (-OriginalMainScalarBad.rate N) := by
    unfold rate
    have JH : H N≤j := coeff.2.2.2.1
    have jL : 64≤j := Nat.cast_le.mpr coeff.1
    have q : (L N)^12≤H N := (pow_le_pow_right₀ lb (by decide)).trans sched.2.2.2.2.2.2.1
    have pr : OriginalMainScalarBad.rate N≤j^10 := by
      unfold OriginalMainScalarBad.rate
      exact (by linarith only [q,JH,(pow_nonneg (zero_le_one.trans lb) 12)] :
        (L N)^12/20000≤j).trans (le_self_pow₀ (by linarith only [jL]) (by decide))
    linarith only [exp_le_exp.mpr (neg_le_neg pr)]
  have Hprice : 56*exp (-OriginalMainScalarBad.rate N)≤x^(-(8*b+17003)) := by
    have logx := log_le_log xp (show x≤2*x by linarith only [xp])
    change log x≤ell at logx
    have poly : (100000000:ℝ)^2*ell^5≤ell^12 := by
      have l7 : (100000000:ℝ)^2≤ell^7 :=
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100000000) Llarge 2).trans
          (pow_le_pow_right₀ lb (by decide))
      exact (mul_le_mul_of_nonneg_right l7 (pow_nonneg (zero_le_one.trans lb) _)).trans_eq (by ring)
    have ell5 : ell≤ell^5 := le_self_pow₀ lb (by decide)
    have ell5₁ : 1≤ell^5 := one_le_pow₀ (n := _) lb
    have l56 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<56)
    rw [rpow_def_of_pos xp,←exp_log (by norm_num : (0:ℝ)<56),←exp_add,exp_le_exp]
    change log 56+ -(ell^12/20000)≤log x * -(8*b+17003)
    have q1 := mul_le_mul_of_nonneg_left logx (by norm_num : (0:ℝ)≤17003)
    have budget := sched.2.2.2.2.2.2.2.1
    change 8*b*log x≤ell^5/4 at budget
    nlinarith only [poly,ell5,ell5₁,l56,q1,budget]
  have Wpay : (cap N+1)*rate N≤price N := by
    have a : 1≤cap N := one_le_rpow geo.1 (by norm_num)
    have K : cap N+1≤x^(17003:ℝ) := by
      have q := mul_le_mul_of_nonneg_right x2 (show 0≤cap N by unfold cap; positivity)
      change 2*cap N≤x*cap N at q
      have ee : x*cap N=x^(17001:ℝ) := by
        unfold cap
        nth_rw 1 [←rpow_one x]
        rw [←rpow_add xp]
        norm_num [x]
      rw [ee] at q
      exact (show cap N+1≤2*cap N by linarith only [a]).trans
        (q.trans (rpow_le_rpow_of_exponent_le geo.1 (by norm_num)))
    have pp := rate'.trans Hprice
    have both := mul_le_mul K pp (by unfold rate; positivity) (rpow_nonneg xp.le _)
    have id : x^(17003:ℝ)*x^(-(8*b+17003))=x^(-8*b) := by rw [←rpow_add xp];congr 1;ring
    exact (both.trans_eq id).trans (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [b1]))
  have powSmall : price N≤1/2000 := by
    have e : price N≤x^(-1:ℝ) := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [b1])
    rw [rpow_neg_one] at e
    rw [←one_div] at e
    exact e.trans (one_div_le_one_div_of_le (by norm_num) ((le_max_left _ _).trans Dlarge))
  have tape' : 2*exp (-((N.size:ℝ)^10))≤price N := by
    apply tape.trans
    have ex := exp_le_one_iff.mpr (neg_nonpos.mpr H0)
    have tt := mul_le_mul ex ex (exp_pos _).le zero_le_one
    have t := mul_le_mul_of_nonneg_right tt (rpow_nonneg xp.le (-8*b))
    simp only [one_mul] at t
    exact t.trans (show x^(-8*b)≤x^(-7*b) from
      rpow_le_rpow_of_exponent_le geo.1 (by linarith only [b1]))
  have pay : 201*price N≤x^(-6*b) := by
    have u : 201≤x^b := ((by norm_num : (201:ℝ)≤2000).trans
      ((le_max_left _ _).trans Dlarge)).trans xb
    apply (mul_le_mul_of_nonneg_right u (rpow_nonneg xp.le _)).trans_eq
    change x^b*x^(-7*b)=x^(-6*b)
    rw [←rpow_add xp]
    congr 1
    ring
  exact ⟨near,diag,Wpay,tape',by linarith only [powSmall],by linarith only [powSmall],pay⟩



private theorem centeredSum {X : Type*} (S : Finset X) (U d : X → ℝ)
    (B : X → Prop) (C : ℝ) (C0 : 0 ≤ C) (d0 : ∀ v ∈ S, 0 ≤ d v)
    (bounds : ∀ v ∈ S, 0 ≤ U v ∧ U v ≤ C * d v ∧
      (¬ B v → |U v - d v| ≤ d v / 64)) :
    |(∑ v ∈ S, U v) - ∑ v ∈ S, d v| ≤
      (∑ v ∈ S, d v) / 64 + (C + 1) * ∑ v ∈ S, d v * (if B v then 1 else 0) := by
  have atSite (v : X) (hv : v ∈ S) :
      |U v - d v| ≤ d v / 64 + (C + 1) * (d v * (if B v then 1 else 0)) := by
    obtain ⟨lower, upper, typical⟩ := bounds v hv
    have dn := d0 v hv
    by_cases h : B v
    · rw [if_pos h, mul_one, abs_le, add_mul, one_mul]
      have cn := mul_nonneg C0 dn
      constructor <;> linarith only [lower, upper, dn, cn]
    · simpa only [if_neg h, mul_zero, add_zero] using typical h
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ v ∈ S, (d v / 64 + (C + 1) * (d v * (if B v then 1 else 0))) := sum_le_sum atSite
    _ = _ := by rw [sum_add_distrib, ← sum_div, mul_sum]

private theorem weightedBadMean {X : Type*} {σ j k : ℕ} (sp : 0 < σ) (jp : 0 < j)
    (S : Finset X) (d : X → ℝ) (B : X → (Fin k → ℤ) → Prop) (C b : ℝ)
    (C0 : 0 ≤ C + 1) (d0 : ∀ v ∈ S, 0 ≤ d v)
    (bounds : ∀ v ∈ S, probabilityWithExhaustion σ j k (B v) ≤ b) :
    finiteMean σ j k (fun a => (C + 1) * ∑ v ∈ S, d v * (if B v a then 1 else 0)) ≤
      ((C + 1) * b) * ∑ v ∈ S, d v := by
  rw [meanScale, meanSum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C0
  rw [mul_comm b, sum_mul]
  apply sum_le_sum
  intro v hv
  rw [meanScale]
  have q := bounds v hv
  rw [probabilityWithExhaustionEq] at q
  have complete := completionLeOne (d := k) sp jp
  have smaller : completedProbability σ j k (B v) ≤ b := by linarith only [q, complete]
  exact mul_le_mul_of_nonneg_left smaller (d0 v hv)

private theorem smallTail {σ j k : ℕ} (big : 64 ≤ j) (sp : 0 < σ) (dim : k ≤ j)
    (S η : ℝ) (S0 : 0 < S) (Z U R W : (Fin k → ℤ) → ℝ)
    (decomp : ∀ a, Z a = U a + R a) (W0 : ∀ a, 0 ≤ W a)
    (center : ∀ a, |U a - S| ≤ S/64 + W a)
    (MS : finiteMean σ j k (fun a => (R a)^2) ≤ 3*η*S^2)
    (exc : finiteMean σ j k W ≤ η*S)
    (tape : 2*exp (-((j:ℝ)^10)) ≤ η) (squareCap : 3*η ≤ 1/512) (excessCap : η ≤ 1/32) :
    (7/8)*S ≤ finiteMean σ j k Z ∧ finiteMean σ j k Z ≤ (35/32)*S ∧
    twoSidedProbability σ j k Z ≤ 201*η := by
  have square := MS.trans ((mul_le_mul_of_nonneg_right squareCap (sq_nonneg S)).trans_eq
    (by ring : (1/512:ℝ)*S^2 = S^2/512))
  have excess := exc.trans ((mul_le_mul_of_nonneg_right excessCap S0.le).trans_eq
    (by ring : (1/32:ℝ)*S = S/32))
  obtain ⟨lower, upper, tail⟩ := MainRoutedOwnTailCore.finiteTail big sp dim S S0 Z U R W
    decomp W0 center square excess
  have rm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left MS (by norm_num : (0:ℝ) ≤ 64))
    (sq_nonneg S)
  have wm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left exc (by norm_num : (0:ℝ) ≤ 8)) S0.le
  have rEq : 64*(3*η*S^2)/S^2 = 192*η := by field_simp [S0.ne'] <;> ring
  have wEq : 8*(η*S)/S = 8*η := by field_simp [S0.ne'] <;> ring
  rw [rEq] at rm
  rw [wEq] at wm
  exact ⟨lower, upper, tail.trans (by linarith only [rm, wm, tape])⟩

private theorem nativeMoment (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ¬FifthOwnRationalPopulation.bad (ShortDescent.angleBins N)
      (FifthOwnRationalPopulation.rationalCutoff N) (fieldHeight N) (sourceWidth N win) p Q r →
    ∀ A : FixedBase N n Q r,
    let σ := ShortScorePhysicalWidth.sigma N
    let S := MainRoutedRaw.rationalPoints N win p Q r
    let d := fun v => MainRoutedOwnNative.density N win Q r v
    let D₀ := ∑v∈S,d v
    0 < D₀ ∧ finiteMean σ N.size (n+2)
      (fun a => (∑v∈S,MainRoutedOwnPair.residual N n win Q r A.form v a)^2) ≤
      3*price N*D₀^2 := by
  filter_upwards [MainRoutedOwnNative.trueScalarMean rh grh,MainRoutedOwnPair.actual rh grh,
    MainRoutedOwnCenter.point rh grh,MainRoutedOwnCenter.compare rh grh,
    MainRoutedOwn.originalPopulation rh,MainRoutedOwn.referenceFloor rh,prices,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.geometry] with N means pair point compare rational floor reserves coeff geo
  intro n win p Q r degree early tag rough hQ hr good A σ S d D₀
  let Y := ordinary N n win Q r A.form
  let U := MainRoutedOwnCenter.proxy N n win Q r A.form
  let R := MainRoutedOwnPair.residual N n win Q r A.form
  let m := FifthOwnRationalPopulation.reference (FifthOwnRationalPopulation.rationalCutoff N)
    (fieldHeight N) (sourceWidth N win) p
  let c := (S.card:ℝ)
  let J := ShortDescent.angleBins N
  let C := MainRoutedOwnCenter.cap N
  let K := exceptionCoefficient N
  let η := price N
  let E := finiteMean σ N.size (n+2)
  have sp : 0<σ := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have Vp : 0<sourceWidth N win := Nat.pow_pos (by decide)
  have Jp : 0<J := Nat.ceil_pos.mpr (exp_pos _)
  have Jpos : 0<(J:ℝ) := Nat.cast_pos.mpr Jp
  obtain ⟨pop,_,cells⟩ := (rational win p tag).2.1 Q hQ r hr good
  change m/2≤c at pop
  have mL : exp (workScale N/6000)≤m := floor win p tag
  have cp : 0<c := (div_pos (exp_pos _) (by norm_num : (0:ℝ)<2)).trans_le
    ((div_le_div_of_nonneg_right mL (by norm_num)).trans pop)
  have Sn : S.Nonempty := card_pos.mp (Nat.cast_pos.mp cp)
  have dp (v) (hv : v∈S) : exp (-(965/1000:ℝ)*H N)≤d v :=
    (means n win p Q r degree early tag rough hQ hr A v hv).1
  have dpos (v) (hv : v∈S) : 0<d v := (exp_pos _).trans_le (dp v hv)
  have Dp : 0<D₀ := sum_pos dpos Sn
  have C0 : 0≤C := rpow_nonneg (zero_le_one.trans geo.1) _
  have K0 : 0≤K := by
    let u := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
    change (0:ℝ)≤8*(u^2+2)+1
    linarith only [sq_nonneg u]
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have estimates (v) (hv : v∈S) (a) := point n win p Q r early tag hQ hr A.form v hv a
  have ccap (v) (hv : v∈S) : d v≤ratio*D₀/c := by
    apply (le_div_iff₀ cp).mpr
    have compat (w) (hw : w∈S) : d v≤ratio*d w :=
      compare win p Q r early tag hQ hr w v hw hv
    have h : (∑_w∈S,d v)≤∑w∈S,ratio*d w := sum_le_sum compat
    simp only [sum_const,nsmul_eq_mul,←mul_sum] at h
    change c*d v≤ratio*D₀ at h
    rw [mul_comm (d v) c]
    exact h
  have close := @FifthOwnThinGrid.onGood N (FifthOwnRationalPopulation.rationalCutoff N)
    (fieldHeight N) (sourceWidth N win) p Q r tag.1.pos hQ hr Vp Jp m cells
  change ((closePairs N S).card:ℝ)≤13*(262145:ℝ)^2*m^2/(J:ℝ) at close
  have closeCard : ((closePairs N S).card:ℝ)≤closeConstant*c^2/(J:ℝ) := by
    apply close.trans
    have mp : 0≤m := (exp_pos _).le.trans mL
    have bound := pow_le_pow_left₀ mp (show m≤2*c by linarith only [pop]) 2
    have out := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound
      (by norm_num : (0:ℝ)≤13*(262145:ℝ)^2)) Jpos.le
    exact out.trans_eq (congrArg (fun x : ℝ => x/(J:ℝ)) (by unfold closeConstant; ring))
  have cls : (∑z∈closePairs N S,d z.1*d z.2)≤closeConstant*ratio^2/(J:ℝ)*D₀^2 := by
    have pt z (hz : z∈closePairs N S) : d z.1*d z.2≤(ratio*D₀/c)^2 := by
      have ⟨hv,hw⟩ := mem_product.mp (mem_filter.mp hz).1
      have k := mul_le_mul (ccap _ hv) (ccap _ hw) (dpos _ hw).le
        (div_nonneg (mul_nonneg ratioPositive.le Dp.le) cp.le)
      exact k.trans_eq (pow_two _).symm
    have s := sum_le_sum (s:=closePairs N S) pt
    simp only [sum_const,nsmul_eq_mul] at s
    exact s.trans ((mul_le_mul_of_nonneg_right closeCard (sq_nonneg _)).trans_eq
      (by field_simp [cp.ne',Jpos.ne'] <;> ring))
  have diag : c≤η*D₀^2 := by
    let l := exp (-(965/1000:ℝ)*H N)
    have Dlower : c*l≤D₀ := by
      have z := sum_le_sum (s:=S) dp
      simpa only [sum_const,nsmul_eq_mul] using z
    have cInv : 1≤2*exp (-(workScale N/6000))*c := by
      have k := mul_le_mul_of_nonneg_left (show exp (workScale N/6000)≤2*c by
        linarith only [mL,pop]) (exp_pos (-(workScale N/6000))).le
      rw [←exp_add,show -(workScale N/6000)+workScale N/6000=0 by ring,exp_zero] at k
      simpa only [mul_assoc,mul_left_comm,mul_comm] using k
    have e : (2*exp ((193/100:ℝ)*H N-workScale N/6000))*(c*l)^2 =
        (2*exp (-(workScale N/6000))*c)*c := by
      dsimp only [l]
      rw [mul_pow,pow_two (exp _)]
      have eq : exp ((193/100:ℝ)*H N-workScale N/6000)*
          (exp (-(965/1000:ℝ)*H N)*exp (-(965/1000:ℝ)*H N))=exp (-(workScale N/6000)) := by
        rw [←exp_add,←exp_add]; congr 1; ring
      calc
        _ = 2*c^2*(exp ((193/100:ℝ)*H N-workScale N/6000)*
            (exp (-(965/1000:ℝ)*H N)*exp (-(965/1000:ℝ)*H N))) := by ring
        _ = _ := by rw [eq]; ring
    calc
      _ ≤ (2*exp ((193/100:ℝ)*H N-workScale N/6000))*(c*l)^2 := by
        rw [e]; simpa only [one_mul] using mul_le_mul_of_nonneg_right cInv cp.le
      _ ≤ η*D₀^2 := mul_le_mul reserves.2.1
        (pow_le_pow_left₀ (mul_nonneg cp.le (exp_pos _).le) Dlower 2) (sq_nonneg _) η0
  have pairAt (v w : ℕ×ℕ)
      (hv : v∈MainRoutedRaw.rationalPoints N win p Q r)
      (hw : w∈MainRoutedRaw.rationalPoints N win p Q r) (hn : v≠w) :
      |E (fun a => Y v a*Y w a)|≤K*d v*d w ∧
      (1/(J:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
        |E (fun a => R v a*R w a)|≤(d v*d w)*η) := by
    dsimp only [η,price]
    with_reducible
      exact pair n win p Q r degree early tag rough hQ hr A v w hv hw hn
  have near (v) (hv : v∈S) (w) (hw : w∈S) (h : v≠w) :
      E (fun a => Y v a*Y w a)≤K*(d v*d w) := by
    rw [←mul_assoc]
    exact (le_abs_self _).trans (pairAt v w hv hw h).1
  have far (v) (hv : v∈S) (w) (hw : w∈S) (h : v≠w)
      (gap : 1/(J:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      E (fun a => R v a*R w a)≤η*(d v*d w) := by
    rw [mul_comm η]
    exact (le_abs_self _).trans ((pairAt v w hv hw h).2 gap)
  have y0 v a : 0≤Y v a := (PhysicalSignedPhase.Test.unit (.ordinary
    (y:=childCeiling N win)) _).1
  have sqr := MainRoutedOwnTailCore.diagonalAndPairs S Y R U d (closeConstant*ratio^2/(J:ℝ)) K C η J sp jp
    K0 C0 η0 (fun v hv => (dpos v hv).le)
    (fun v a => by dsimp only [U,MainRoutedOwnCenter.proxy]; ring) (fun v hv a => by
      obtain ⟨r1,u0,uc,_⟩ := estimates v hv a
      exact ⟨r1,y0 v a,u0,uc⟩) near far cls
  have MS : E (fun a => (∑v∈S,R v a)^2)≤3*η*D₀^2 := by
    apply sqr.trans
    have closePrice : (K+C^2)*(closeConstant*ratio^2/(J:ℝ))≤η := by
      rw [← mul_div_assoc, ← mul_assoc]
      exact reserves.1
    have x := mul_le_mul_of_nonneg_right closePrice (sq_nonneg D₀)
    linarith only [diag,x]
  exact ⟨Dp,MS⟩

theorem onGood (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ¬FifthOwnRationalPopulation.bad (ShortDescent.angleBins N)
      (FifthOwnRationalPopulation.rationalCutoff N) (fieldHeight N) (sourceWidth N win) p Q r →
    ∀ A : FixedBase N n Q r,
    let σ := ShortScorePhysicalWidth.sigma N
    let μ := MainRoutedRaw.μ N n win p Q r A.form
    let S := MainRoutedRaw.rationalPoints N win p Q r
    let d := fun v => MainRoutedOwnNative.density N win Q r v
    let D₀ := ∑v∈S,d v
    (7/8)*D₀≤μ ∧ μ≤(35/32)*D₀ ∧
    DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs => if μ/2 < |(MainRoutedRaw.ordinaryPoints N n win p Q r A.form xs).card-μ| then 1 else 0)≤
      (D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [nativeMoment rh grh,MainRoutedOwnNative.trueScalarMean rh grh,
    MainRoutedOwnCenter.point rh grh,MainRoutedOwnPoint.badProbability,prices,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.geometry,((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).eventually_ge_atTop 64]
    with N moment means point faults reserves coeff geo small
  intro n win p Q r degree early tag rough hQ hr good A σ μ S d D₀
  let Z := MainRoutedOwnCount.count N n win p Q r A.form
  let U := MainRoutedOwnCenter.proxy N n win Q r A.form
  let R := MainRoutedOwnPair.residual N n win Q r A.form
  let B := MainRoutedOwnCenter.bad N n Q r A.form
  let C := MainRoutedOwnCenter.cap N
  let η := price N
  let W := fun a => (C+1)* ∑v∈S,d v*(if B v a then (1:ℝ) else 0)
  let E := finiteMean σ N.size (n+2)
  have sp : 0<σ := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have dim : n+2≤N.size := by rw [degree]; exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have dpos (v) (hv : v∈S) : 0<d v := (exp_pos _).trans_le
    (means n win p Q r degree early tag rough hQ hr A v hv).1
  have summary := moment n win p Q r degree early tag rough hQ hr good A
  have Dp : 0<D₀ := summary.1
  have MS : E (fun a => (∑v∈S,R v a)^2)≤3*η*D₀^2 := summary.2
  have C0 : 0≤C := rpow_nonneg (zero_le_one.trans geo.1) _
  have estimates (v) (hv : v∈S) (a) := point n win p Q r early tag hQ hr A.form v hv a
  have ε : (D N)^(-(1/4:ℝ))≤1/64 := by
    rw [rpow_neg (zero_le_one.trans geo.1),←one_div]
    exact one_div_le_one_div_of_le (by norm_num) small
  have nonnegative a : 0≤W a := mul_nonneg (by linarith only [C0]) (sum_nonneg fun v hv =>
    mul_nonneg (dpos _ hv).le (by split <;> norm_num))
  have center a : |(∑v∈S,U v a)-D₀|≤D₀/64+W a := by
    apply centeredSum S (fun v => U v a) d (fun v => B v a) C C0 (fun v hv => (dpos v hv).le)
    intro v hv
    obtain ⟨_,u0,u1,typ⟩ := estimates v hv a
    refine ⟨u0,u1,fun good => (typ good).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right ε (dpos v hv).le).trans_eq (by ring)
  have badAt (v) (hv : v ∈ S) : probabilityWithExhaustion σ N.size (n+2) (B v) ≤ rate N := by
    dsimp only [σ,B,MainRoutedOwnCenter.bad]
    exact faults n win p Q r degree early tag hQ hr A v hv
  have exc : E W≤η*D₀ := by
    have first := weightedBadMean sp jp S d B C (rate N) (by linarith only [C0])
      (fun v hv => (dpos v hv).le) badAt
    exact first.trans (mul_le_mul_of_nonneg_right reserves.2.2.1 Dp.le)
  have decomp (a) : Z a=(∑v∈S,U v a)+(∑v∈S,R v a) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    dsimp only [U,MainRoutedOwnCenter.proxy]
    ring
  have out := smallTail coeff.1 sp dim D₀ η Dp Z
    (fun a => ∑v∈S,U v a) (fun a => ∑v∈S,R v a) W decomp nonnegative center
    MS exc reserves.2.2.2.1 reserves.2.2.2.2.1 reserves.2.2.2.2.2.1
  have μeq : E Z=μ := by
    dsimp only [E,finiteMean,μ,MainRoutedRaw.μ,Z]
    exact congrArg (DyadicCoefficientDraw.tape σ N.size (n+2))
      (funext (MainRoutedOwnCount.countTape N n win p Q r A.form))
  obtain ⟨mlo,mhi,tail⟩ := out
  change _≤E Z at mlo
  change E Z≤_ at mhi
  rw [μeq] at mlo mhi
  refine ⟨mlo,mhi,?_⟩
  have same : twoSidedProbability σ N.size (n+2) Z=
      DyadicCoefficientDraw.tape σ N.size (n+2)
        (fun xs => if μ/2 < |(MainRoutedRaw.ordinaryPoints N n win p Q r A.form xs).card-μ| then 1 else 0) := by
    unfold twoSidedProbability
    change DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs =>
      if E Z/2 < |DyadicSearchLaw.completed (MainRoutedOwnCount.count N n win p Q r A.form) xs-E Z| then 1 else 0)=_
    rw [μeq]
    apply congrArg (DyadicCoefficientDraw.tape σ N.size (n+2))
    funext xs
    rw [MainRoutedOwnCount.countTape]
  rw [←same]
  exact tail.trans reserves.2.2.2.2.2.2

#print axioms MainRoutedOwnTail.onGood


/-- The exact own-source failure predicate on the common original field tape. -/
def ownBad (N n : ℕ) (win : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : Prop :=
  let μ := MainRoutedRaw.μ N n win p Q r f
  FifthOwnRationalPopulation.bad (ShortDescent.angleBins N)
    (FifthOwnRationalPopulation.rationalCutoff N) (fieldHeight N) (sourceWidth N win) p Q r ∨
      μ/2 < |(MainRoutedRaw.ordinaryPoints N n win p Q r f xs).card-μ|

def chance (N n : ℕ) (win : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2)) : ℝ :=
  DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
    (fun xs => if ownBad N n win p Q r f xs then 1 else 0)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (win : Fin 5) (p : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀ A : BaseFamily N n,
    FifthIncoming.originalMean (fieldHeight N)
      (fun Q r => chance N n win p Q r (fieldForm A Q r))≤(D N)^(-3*IntegerInputScales.B N) := by
  filter_upwards [onGood rh grh,MainRoutedOwn.originalPopulation rh,MainRoutedOwn.relativeResidual rh,
    MainRoutedOwn.ownInputs,FifthOwnRationalPopulation.primeMargins,FifthOwnSeparated.coefficientPrices,
    OriginalWeightedExcess.meshPrices 0 0 1 (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.exponentialReserve 6 0 1 (by norm_num) (by norm_num) (by norm_num),
    scaleTop.eventually_ge_atTop 84000,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 10,
    IntegerInputScales.geometry,IntegerInputScales.schedule 2,Dtop.eventually_ge_atTop 2]
    with N tail pop relative inputs primes coeff mesh debit wide Hbig geo sched D2
  intro n win p degree early tag rough A
  let M := fieldHeight N
  let V := sourceWidth N win
  let y := FifthOwnRationalPopulation.rationalCutoff N
  let J := ShortDescent.angleBins N
  let ε := (D N)^(-6*IntegerInputScales.B N)
  let b := fun Q r => if FifthOwnRationalPopulation.bad J y M V p Q r then (1:ℝ) else 0
  let f := fun Q r => chance N n win p Q r (fieldForm A Q r)
  have sp := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have M32 : 32≤M := (inputs win p tag).1
  have M1 : (1:ℝ)<M := by exact_mod_cast (show (1:ℕ)<M by omega)
  have env : 0<FifthIncoming.envSize M := by
    exact (div_pos (sq_pos_of_pos (zero_lt_one.trans M1)) (mul_pos (by norm_num) (log_pos M1))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 primes.2.1)
  have e0 : 0≤ε := rpow_nonneg (zero_le_one.trans geo.1) _
  have upto : FifthIncoming.originalMean M f≤
      FifthOwnRationalPopulation.badChance J y M V p+ε := by
    have g := FifthIncoming.originalMono M f (fun Q r => b Q r+ε) (by
      intro Q hQ r hr
      change f Q r≤b Q r+ε
      by_cases bad : FifthOwnRationalPopulation.bad J y M V p Q r
      · rw [show b Q r=1 from if_pos bad]
        have one : f Q r≤1 := (tapeOrdered sp jp _ (fun _ => 1) (fun xs => by
          split <;> norm_num)).trans_eq (tapeOne _ _ _)
        exact one.trans (le_add_of_nonneg_right e0)
      · have bound := (tail n win p Q r degree early tag rough hQ hr bad (A Q hQ r hr)).2.2
        have form := fieldForm_at A hQ hr
        rw [show b Q r=0 from if_neg bad,zero_add]
        simpa only [f,chance,ownBad,form,show ¬FifthOwnRationalPopulation.bad (ShortDescent.angleBins N)
          (FifthOwnRationalPopulation.rationalCutoff N) (fieldHeight N) (sourceWidth N win) p Q r from bad,
          false_or] using bound)
    rw [FifthOwnRationalPopulation.meanAdd,FifthOwnRationalPopulation.meanConst M env] at g
    exact g
  have Jb : (J:ℝ)≤exp (H N) := by
    have t : (J:ℝ)*exp (-H N)≤1 := by
      simpa only [zero_mul,add_zero,neg_zero,rpow_zero,neg_mul,one_mul] using! mesh.2.2
    rw [exp_neg,←div_eq_mul_inv] at t
    simpa only [one_mul] using (div_le_iff₀ (exp_pos _)).mp t
  have J4 : (J:ℝ)^4≤exp (4*H N) := by
    simpa only [←exp_nat_mul,Nat.cast_ofNat] using pow_le_pow_left₀ (Nat.cast_nonneg J) Jb 4
  have large : 1≤exp (4*H N) := one_le_exp (by linarith only [Hbig])
  have long : 84000*H N≤workScale N := mul_le_mul_of_nonneg_right wide (by linarith only [Hbig])
  have rad : (4+(J:ℝ)^4)*exp (-workScale N/12000)≤exp (-H N) := by
    have sum : 4+(J:ℝ)^4≤5*exp (4*H N) := by linarith only [large,J4]
    apply (mul_le_mul_of_nonneg_right sum (exp_pos _).le).trans
    rw [mul_assoc,←exp_add,←exp_log (by norm_num : (0:ℝ)<5),←exp_add,exp_le_exp]
    linarith only [long,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have bad : FifthOwnRationalPopulation.badChance J y M V p≤ε := by
    have q := (pop win p tag).2.2.1
    change FifthOwnRationalPopulation.badChance J y M V p≤(4+(J:ℝ)^4)*FifthOwnRationalPopulation.paidError y M V p/(FifthOwnRationalPopulation.reference y M V p)^2 at q
    have a := mul_le_mul_of_nonneg_left (relative win p tag) (by positivity : 0≤4+(J:ℝ)^4)
    rw [mul_div_assoc] at q
    exact (q.trans a).trans (rad.trans (by simpa only [ε,add_zero,neg_mul,one_mul] using debit))
  have ep : 2*ε≤(D N)^(-3*IntegerInputScales.B N) := by
    have xp := zero_lt_one.trans_le geo.1
    have yes : 2≤(D N)^(3*IntegerInputScales.B N) :=
      D2.trans ((rpow_one (D N)).symm.le.trans (rpow_le_rpow_of_exponent_le geo.1
        (by linarith only [sched.2.2.2.2.1])))
    exact (mul_le_mul_of_nonneg_right yes e0).trans_eq (by
      dsimp only [ε]
      rw [←rpow_add xp]
      exact congrArg (fun e : ℝ => (D N)^e) (by ring))
  have sumBound : FifthOwnRationalPopulation.badChance J y M V p+ε≤2*ε := by linarith only [bad]
  exact upto.trans (sumBound.trans ep)

#print axioms MainRoutedOwnTail.original


theorem originalOnField (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (win : Fin 5) (p : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    ∀ (A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    FifthCleanOctaves.onField (FifthIncomingPublic.originalSampler N large sp) N n
      (fun Q r xs => if ownBad N n win p Q r (fieldForm A Q r) xs then 1 else 0)≤
      (D N)^(-3*IntegerInputScales.B N) := by
  filter_upwards [original rh grh] with N original
  intro n win p degree early tag rough A large sp
  simpa only [FifthCleanOctaves.onField,FifthIncomingPublic.originalSamplerTape,chance] using
    original n win p degree early tag rough A

#print axioms MainRoutedOwnTail.originalOnField

end MainRoutedOwnTail
