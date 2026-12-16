module

public import LateInternalPhysicalParent
public import MainInternalQuotaDensity

@[expose] public section

/-! Astra 6.2. The actual internal ordinate has the sharp regime
dependent algebraic survival price on each late schedule. -/
noncomputable section
namespace LateInternalAlgebraicOdds
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (workScale workTop timeTop rootScale)
open FifthHighBoxes (E)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open NativeLateMainDenominator (outer pointRadius)
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open LateInternalPhysicalParent (mean)
open scoped Classical BigOperators Topology

set_option maxHeartbeats 7300000
set_option maxRecDepth 20000

local instance {k N : ℕ} (q : Incoming k N) : Fact q.val.Prime := ⟨(incomingData q).1⟩
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def loss (N e : ℕ) (η : ℝ) : ℝ := (83/100:ℝ)*theta N e/3+η

theorem point {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ e,eligible k N e → ∀p : Incoming k N,p.val≤2^e →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod p.val,
    ∀v∈childBox p.val (y N) (M N) (width k N e) Q r s,
      exp (-(loss N e η)*H N)≤
        LateInternalProxyMoment.density k N p.val Q r (.ordinary (e:=cut k N e)) v := by
  filter_upwards [LateInternalEndpoint.retained late rh 0 le_rfl,LateInternalEndpoint.outerRange late,
    LateInternalProfile.actual late,MainInternalQuotaDensity.density rh η ηp,timeTop.eventually_ge_atTop 1]
    with N retain ranges depth density h1
  intro e ok p ph Q hQ r hr s v hv
  let Dv := FifthChildAlgebra.pointData s hQ hr hv
  let b := AuxiliaryEnvelopeAtPoint.site Dv
  let X := outer k N p.val b.h b.b b.t
  let Y := E (cut k N e)
  let z := ⌊X⌋₊
  let u := log (z:ℝ)/Y
  let y' := (2:ℕ)^cut k N e
  have x : X=pointRadius k N p.val Q r v := rfl
  have a := depth e ok
  have bound := ranges e p.val b.h b.b b.t ok.1 ok.2 a.1 (incomingData p).1.pos ph
    b.pos b.high b.left b.right b.t0 b.t1
  have xp : 0<X := bound.1
  have lowX : X/(2*(y':ℝ)^(0:ℝ))≤X := by
    rw [rpow_zero,mul_one]
    exact div_le_self xp.le (by norm_num)
  obtain ⟨l,lo,hi,_⟩ := retain e p.val b.h b.b b.t X ok.1 ok.2 a.1 (incomingData p).1.pos ph
    b.pos b.high b.left b.right b.t0 b.t1 lowX le_rfl
  have zp : 0<z := (by decide : 0<13).trans_le l
  have Yl : (24/25:ℝ)*H N≤Y := by rw [show Y=E (cut k N e) from rfl,←LateInternalProfile.yEq];exact a.2.2.1
  have Yh : Y≤workScale N := by rw [show Y=E (cut k N e) from rfl,←LateInternalProfile.yEq];exact a.2.2.2.1
  have Yp : 0<Y := by linarith only [Yl,h1]
  have yEq : log (y':ℝ)=Y := by simp only [y',Y,E,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have identity : (z:ℝ)=exp (u*Y) := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr zp)]
  have t0 : 0≤theta N e := by unfold theta;split <;> norm_num
  have t4 : theta N e≤4 := by unfold theta;split <;> norm_num
  have uθ : u≤(mainDegree N:ℝ)*theta N e := by
    apply (div_le_iff₀ Yp).mpr
    exact ((log_le_log (Nat.cast_pos.mpr zp) (Nat.floor_le xp.le)).trans bound.2.2.1).trans_eq
      (by ring)
  have d := density (cut k N e) z u a.2.1 zp (by linarith only [lo]) hi
    (by rwa [yEq]) (by rwa [yEq]) (by rwa [yEq]) (theta N e) t0 t4 uθ
  change _≤FixedContentBand.dens (cut k N e) ⌊pointRadius k N p.val Q r v⌋₊ 1
  rw [←x]
  simpa only [FixedContentBand.dens,Nat.cast_one,div_one,loss] using! d

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀ n,n+2=mainDegree N →
    ∀p : Incoming k N,p.val≤2^e → (∀q : ℕ,q.Prime → q≤y N → ¬q∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀(A : FifthIncomingPublic.BaseFamily N n (M N) B₂) (large : 64≤N.size)
      (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
    ∀s : ZMod p.val,admissible p.val Q r s →
    ((childBox p.val (y N) (M N) (width k N e) Q r s).card:ℝ)*exp (-(loss N e η)*H N)≤
      mean k e Q r large (A.form Q r) s := by
  apply LateInternalProfile.uniform (LateInternalProfile.live late)
  intro e₀ fit
  filter_upwards [point late rh (η/2) (half_pos ηp),
    LateInternalRealizedFloor.selected rh grh late e₀ fit 1 zero_lt_one,fit,
    timeTop.eventually_ge_atTop (-2*log lowerConstant/η)] with N per floor good time
  intro n dn p ph rough B₂ irr mon bd A large Q r hQ hr unit s adm
  let e := e₀ N
  let o : Mode e (cut k N e) 1 zero_lt_one := .ordinary
  let S := childBox p.val (y N) (M N) (width k N e) Q r s
  have atom := per e good p ph Q hQ r hr s
  have sum : (S.card:ℝ)*exp (-(loss N e (η/2))*H N)≤
      LateInternalSiteProjection.sumAt k N e Q r s o.ask := by
    change _≤∑v∈S,LateInternalProxyMoment.density k N p.val Q r o.ask v
    exact (by simp only [sum_const,nsmul_eq_mul] : (S.card:ℝ)*exp (-(loss N e (η/2))*H N)=
      ∑_v∈S,exp (-(loss N e (η/2))*H N)).le.trans
       (sum_le_sum (s:=S) (fun v hv=>atom v hv))
  have a : exp (-(η/2)*H N)≤lowerConstant := by
    apply (le_log_iff_exp_le lowerConstant_pos).mp
    have big := (div_le_iff₀ ηp).mp time
    linarith only [big]
  have pay := mul_le_mul_of_nonneg_right a (exp_pos (-(loss N e (η/2))*H N)).le
  rw [←exp_add,show -(η/2)*H N+-loss N e (η/2)*H N=-loss N e η*H N by unfold loss;ring] at pay
  have native := (floor n dn p ph o rough irr mon bd A large Q r hQ hr unit s adm).2.1
  calc
    _ ≤ (S.card:ℝ)*(lowerConstant*exp (-(loss N e (η/2))*H N)) :=
      mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg _)
    _ ≤ lowerConstant*LateInternalSiteProjection.sumAt k N e Q r s o.ask :=
      (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left sum lowerConstant_pos.le)
    _ ≤ _ := native

end LateInternalAlgebraicOdds
