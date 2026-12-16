module

public import MainInternalRationalOddsScale
public import FifthPrintedRawQuota
public import LateInternalRational
public import NativeLateMainLimits
public import LateInternalProfile

@[expose] public section

/-! Astra 6.2. Exact rational saddle prices on the late main descent.
The estimates retain arbitrary positive fixed slack, since the literal
schedule reserves approach zero with the schedule index. -/
noncomputable section
namespace LateInternalRationalOddsScale
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthOwnRationalPopulation
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile
open FifthHighBoxes (E)
open MainInternalRationalOddsScale (high)
open MainInternalRational (axis)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def highRatio : ℝ := 3*(FifthPrintedRawQuota.internalLoss:ℝ)

def lowRatio : ℝ := 1/((83/100:ℝ)*1024)

def ratio (N e : ℕ) : ℝ := if high N e then highRatio else lowRatio

private theorem thresholdLimit :
    Tendsto (fun N : ℕ=>E (NativeLateMainSchedule.threshold N)/workScale N) atTop (𝓝 (0:ℝ)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l l0
    filter_upwards [workTop.eventually_gt_atTop 0] with N wp
    exact l0.trans_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) wp.le)
  · intro b bp
    have degree := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
      (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
    have time := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
      (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
    filter_upwards [degree,time,workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0,
      scaleTop.eventually_ge_atTop (max (16/b^2) (4/b)),scaleTop.eventually_gt_atTop 0] with N dg ti wp hp large ap
    let a:=rootScale N
    have d : (mainDegree N:ℝ)≤a := by
      have g : (mainDegree N:ℝ)/a<1 := dg
      exact ((div_lt_iff₀ ap).mp g).le.trans_eq (one_mul _)
    have e : E (timeBits N)≤H N := by
      have g : E (timeBits N)/H N<1 := by
        simpa only [E,timeBits,mainDegree,Nat.cast_mul] using ti
      exact ((div_lt_iff₀ hp).mp g).le.trans_eq (one_mul _)
    have ba : 16≤a*b^2 := (div_le_iff₀ (sq_pos_of_pos bp)).mp ((le_max_left _ _).trans large)
    have b1 : 1≤b*a/4 := by
      have s := (div_le_iff₀ bp).mp ((le_max_right _ _).trans large)
      linarith only [s]
    have ms : sqrt a≤b*a/4 := (sqrt_le_iff).mpr
      ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left ba ap.le]⟩
    have c : (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)≤b*a/2 := by
      linarith only [(Nat.ceil_lt_add_one (sqrt_nonneg (mainDegree N:ℝ))).le,
        (sqrt_le_sqrt d).trans ms,b1]
    have q : E (NativeLateMainSchedule.threshold N)≤(b/2)*workScale N := by
      have h := mul_le_mul c e
        (show 0≤E (timeBits N) from mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
        (by positivity : 0≤b*a/2)
      unfold NativeLateMainSchedule.threshold E at h ⊢
      rw [Nat.cast_mul,mul_assoc]
      exact h.trans_eq (by dsimp only [workScale,a];ring)
    exact ((div_le_iff₀ wp).mpr q).trans_lt (half_lt_self bp)

private def widthUpper (k N b : ℕ) : ℝ :=
  (5001/10000:ℝ)*(E b/workScale N)+(5099/10000:ℝ)*(E (lower k N)/workScale N)+log 2/workScale N

private theorem widthRelative {k N e b : ℕ} (wb : 0<workScale N) (eb : e≤b) :
    log (width k N e:ℝ)/workScale N≤widthUpper k N b := by
  have bnd := (LateInternalEndpoint.widthCaps k N e).1
  have step : E e≤E b := Emono eb
  have base : log (width k N e:ℝ)≤
      (5001/10000:ℝ)*E b+(5099/10000:ℝ)*E (lower k N)+log 2 := by
    unfold E at step ⊢
    linarith only [bnd,step]
  exact (div_le_div_of_nonneg_right base wb.le).trans_eq (by unfold widthUpper;ring)

private theorem envelope {k : ℕ} (late : 15≤k) (b₀ : ℕ→ℕ) (c : ℝ)
    (bc : Tendsto (fun N : ℕ=>E (b₀ N)/workScale N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ=>(log (M N:ℝ)/workScale N+widthUpper k N (b₀ N))/(log (y N:ℝ)/H N))
      atTop (𝓝 (((1/(83/100:ℝ))+(5001/10000:ℝ)*c)/1024)) := by
  have hm := AuxiliaryPrintedScales.heightScale (83/100) (by norm_num)
  change Tendsto (fun N : ℕ=>log (M N:ℝ)/workScale N) atTop (𝓝 (1/(83/100:ℝ))) at hm
  have yL := AuxiliaryPrintedScales.alphabetScale (83/100) 1024 (by norm_num) (by norm_num)
  change Tendsto (fun N : ℕ=>log (y N:ℝ)/H N) atTop (𝓝 (1024:ℝ)) at yL
  have rnd : Tendsto (fun N : ℕ=>log 2/workScale N) atTop (𝓝 (0:ℝ)) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using workTop.inv_tendsto_atTop.const_mul (log 2)
  have up := ((bc.const_mul (5001/10000:ℝ)).add ((NativeLateMainLimits.baseToWork late).const_mul
    (5099/10000:ℝ))).add rnd
  rw [mul_zero,add_zero,add_zero] at up
  exact (hm.add up).div yL (by norm_num)

theorem actual {k : ℕ} (late : 15≤k) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e →
      axis N (width k N e)≤(ratio N e+η)*rootScale N := by
  have B := NativeLateMainLimits.actualLevel late (by decide : 1≤5)
  have hi := envelope late (upper k) (MainRoutedSchedule.slope^1*(250/359:ℝ)) B
  have lo := envelope late NativeLateMainSchedule.threshold 0 thresholdLimit
  have h : ((1/(83/100:ℝ))+(5001/10000:ℝ)*(MainRoutedSchedule.slope^1*(250/359:ℝ)))/1024=highRatio := by
    norm_num [highRatio,FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.alpha,
      FifthPrintedRawQuota.shrink,FifthPrintedRawQuota.theta,FifthPrintedRawQuota.delta,
      FifthPrintedRawQuota.kappa,MainRoutedSchedule.slope]
  have l : ((1/(83/100:ℝ))+(5001/10000:ℝ)*0)/1024=lowRatio := by norm_num [lowRatio]
  rw [h] at hi
  rw [l] at lo
  have hi' := hi.eventually (gt_mem_nhds (lt_add_of_pos_right highRatio ηp))
  have lo' := lo.eventually (gt_mem_nhds (lt_add_of_pos_right lowRatio ηp))
  filter_upwards [hi',lo',workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0,
    scaleTop.eventually_gt_atTop 0,LateInternalRational.windows late,
    LateInternalGeometry.reserveReady late,MainInternalRational.baseTop.eventually_ge_atTop 32]
    with N hN lN wp hp ap windows ready bot
  intro e ok
  let a := rootScale N
  let V := width k N e
  let z := numeratorEnd (M N) V
  have base := NativeLateMainIncoming.baseMonotone late N
  have vlo : 2^FifthWindowCase.baseBits N≤V := (Nat.pow_le_pow_right (by decide) base).trans
    (Nat.pow_le_pow_right (by decide) (LateInternalRational.baseFits ok.1))
  have vhi : V≤width k N (topBits N) := widthMonotone k N (ok.2.trans ready.2.2.2.2.1)
  have v32 : 32≤V := bot.trans vlo
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have win := windows V v32 vhi
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr win.positive
  have zm : z≤M N*V := Nat.div_le_self _ _
  have Mp : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun eq=>by
    rw [eq,zero_mul] at zm;exact not_le_of_gt win.positive zm))
  have zx := log_le_log zp (Nat.cast_le.mpr zm)
  rw [Nat.cast_mul,log_mul Mp.ne' Vp.ne'] at zx
  have yp : 0<log (y N:ℝ) := by
    have y1 : 1<(y N:ℝ) := Nat.one_lt_cast.mpr (Nat.one_lt_pow (by have b:=win.bits;omega : rationalBits N≠0) (by decide : 1<2))
    exact log_pos y1
  have yH : 0<log (y N:ℝ)/H N := div_pos yp hp
  have identity : axis N V/a=(log (z:ℝ)/workScale N)/(log (y N:ℝ)/H N) := by
    change (log (z:ℝ)/log (y N:ℝ))/a=_
    dsimp only [workScale,a]
    field_simp [yp.ne',hp.ne',ap.ne']
  have comparison (b : ℕ) (eb : e≤b) :
      axis N V/a≤(log (M N:ℝ)/workScale N+widthUpper k N b)/(log (y N:ℝ)/H N) := by
    rw [identity]
    apply div_le_div_of_nonneg_right _ yH.le
    have w := widthRelative (k:=k) wp eb
    have s := div_le_div_of_nonneg_right zx wp.le
    rw [add_div] at s
    exact s.trans (add_le_add_right w _)
  apply (div_le_iff₀ ap).mp
  by_cases g : high N e
  · simpa only [ratio,if_pos g] using (comparison (upper k N) ok.2).trans hN.le
  · have limit : e≤NativeLateMainSchedule.threshold N := le_of_not_gt g
    simpa only [ratio,if_neg g] using (comparison (NativeLateMainSchedule.threshold N) limit).trans lN.le

end LateInternalRationalOddsScale
