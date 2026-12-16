module

public import LateInternalRationalOddsScale
public import MainInternalRationalOdds

@[expose] public section

/-! Astra 6.2. The exact rational lattice-volume odds on the original
late internal box, including the actual denominator and root deletion. -/
noncomputable section
namespace LateInternalRationalOdds
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthOwnRationalPopulation NativeLateMainSchedule LateInternalGeometry LateInternalProfile
open MainInternalRational (axis)
open LateInternalRationalOddsScale
open MainInternalRationalOddsScale (high)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000

def loss (N e : ℕ) (η : ℝ) : ℝ := ratio N e/3+η

theorem numerators {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ e q : ℕ,eligible k N e → q.Prime → 2^lower k N≤q →
      let v:=width k N e
      let z:=numeratorEnd (M N) v
      (z:ℝ)*exp (-(loss N e η)*H N)/16≤(childNumerators q (y N) (M N) v).card := by
  have hi0 : 0<highRatio := by
    norm_num [highRatio,FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.alpha,
      FifthPrintedRawQuota.shrink,FifthPrintedRawQuota.theta,FifthPrintedRawQuota.delta,FifthPrintedRawQuota.kappa]
  have lo0 : 0<lowRatio := by norm_num [lowRatio]
  have sp : 0<3*η/2 := by positivity
  obtain ⟨uH,dH⟩ := FifthSharpDensity.fromIndex rh (highRatio+3*η/2) (η/2) (add_pos hi0 sp) (half_pos ηp)
  obtain ⟨uL,dL⟩ := FifthSharpDensity.fromIndex rh (lowRatio+3*η/2) (η/2) (add_pos lo0 sp) (half_pos ηp)
  obtain ⟨uI,cut⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [dH,dL,LateInternalRational.windows late,LateInternalRationalOddsScale.actual late (3*η/2) sp,
    LateInternalRational.afterDeletion late rh,scaleTop.eventually_ge_atTop (1100*(max uH (max uL uI))),
    MainInternalRational.baseTop.eventually_ge_atTop 32,LateInternalGeometry.reserveReady late]
    with N hi lo win prices del big bottom ready
  intro e q ok prime qlo v z
  let u:=axis N v
  let L := H N
  have bl := NativeLateMainIncoming.baseMonotone late N
  have vlow : 2^FifthWindowCase.baseBits N≤v := (Nat.pow_le_pow_right (by decide) bl).trans
    (Nat.pow_le_pow_right (by decide) (LateInternalRational.baseFits ok.1))
  have vup : v≤width k N (topBits N) := widthMonotone k N (ok.2.trans ready.2.2.2.2.1)
  have large:=bottom.trans vlow
  have w:=win v large vup
  have bound:=prices e ok
  have lower := w.lower
  have upper : max uH (max uL uI)≤u := by change rootScale N≤1100*u at lower;linarith only [big,lower]
  have u1 := (le_max_left _ _).trans upper
  have u2 := ((le_max_left _ _).trans (le_max_right _ _)).trans upper
  have u3 := ((le_max_right _ _).trans (le_max_right _ _)).trans upper
  let P:=SmoothRatios.Ψ (y N) (z:ℝ)
  have den : exp (-(loss N e η)*L)≤P/z := by
    by_cases g : high N e
    · simp only [ratio,if_pos g] at bound
      have a := hi u (rationalBits N) u1 bound w.bits w.rangeLow w.rangeHigh
      change _≤SmoothRatios.Ψ (y N) (exp (u*log (y N:ℝ)))/exp (u*log (y N:ℝ)) at a
      rw [←w.identity] at a
      have eq : (highRatio+3*η/2)/3+η/2=loss N e η := by unfold loss ratio;rw [if_pos g];ring
      rw [eq] at a
      simpa only [neg_mul,P,z,L] using a
    · simp only [ratio,if_neg g] at bound
      have a := lo u (rationalBits N) u2 bound w.bits w.rangeLow w.rangeHigh
      change _≤SmoothRatios.Ψ (y N) (exp (u*log (y N:ℝ)))/exp (u*log (y N:ℝ)) at a
      rw [←w.identity] at a
      have eq : (lowRatio+3*η/2)/3+η/2=loss N e η := by unfold loss ratio;rw [if_neg g];ring
      rw [eq] at a
      simpa only [neg_mul,P,z,L,H] using a
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr w.positive
  have avail := (le_div_iff₀ zp).mp den
  have shape : tops (M N) v 1=z := by simp [z,numeratorEnd,tops]
  have c := (cut u u3 (rationalBits N) (M N) v 1 w.bits w.rangeLow w.rangeHigh (shape ▸ w.identity)).1
  rw [shape] at c
  have h := (del v q large vup prime ((Nat.pow_le_pow_right (by decide) bl).trans qlo)).1
  change P/8≤((nums (y N) (M N) v 1).card:ℝ) at c
  linarith only [avail,c,h]

theorem logCost {k : ℕ} (late : 15≤k) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀v : ℕ,32≤v → v≤width k N (topBits N) →
      4096*log (v:ℝ)≤exp (η*H N) := by
  filter_upwards [geometry,NativeLateMainDenominator.width0 late,scaleTop.eventually_ge_atTop (5000/η+2),
    lamTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1] with N g cap scale lamOne h1
  intro v v32 hi
  have v1 : 1<(v:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have vp:=zero_lt_one.trans v1
  have l := (log_le_log vp (Nat.cast_le.mpr hi)).trans cap
  have x1 : 1≤rootScale N := one_le_rpow g.1 (by norm_num)
  have w0 : 0≤workScale N := mul_nonneg (zero_le_one.trans x1) (zero_le_one.trans h1)
  have wn := (le_mul_of_one_le_left w0 x1).trans_eq (rootIdentity g.1 g.2.1)
  have cap : log (v:ℝ)≤log (N:ℝ) := by linarith only [l,wn,w0]
  have ll : log (log (v:ℝ))≤lam N := log_le_log (log_pos v1) cap
  have ax := (div_le_iff₀ ηp).mp (show 5000/η≤rootScale N by linarith only [scale])
  have big := mul_le_mul_of_nonneg_right ax (zero_le_one.trans lamOne)
  apply (log_le_log_iff (mul_pos (by norm_num) (log_pos v1)) (exp_pos _)).mp
  rw [log_mul (by norm_num) (log_pos v1).ne',log_exp]
  change _≤η*(rootScale N*lam N)
  nlinarith only [ll,big,lamOne,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4096)]

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ e q : ℕ,eligible k N e → q.Prime → 2^lower k N≤q →
      let v:=width k N e
      (v:ℝ)^2/q*exp (-(loss N e η)*H N)≤childReference q (y N) (M N) v := by
  filter_upwards [numerators late rh (η/2) (half_pos ηp),MainInternalRational.denominators rh,
    logCost late (η/2) (half_pos ηp),MainInternalRational.baseTop.eventually_ge_atTop 32,
    LateInternalGeometry.reserveReady late,FifthIncomingPooledBudget.parentDenominatorLower rh]
    with N num den logs bot ready mBig
  intro e q ok qp qlo v
  let m := M N
  let z := numeratorEnd m v
  have mono := NativeLateMainIncoming.baseMonotone late N
  have vlow : 2^FifthWindowCase.baseBits N≤v := (Nat.pow_le_pow_right (by decide) mono).trans
    (Nat.pow_le_pow_right (by decide) (LateInternalRational.baseFits ok.1))
  have vup : v≤width k N (topBits N) := widthMonotone k N (ok.2.trans ready.2.2.2.2.1)
  have v32 : 32≤v := bot.trans vlow
  have v1 : 1<(v:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have vp:=zero_lt_one.trans v1
  have vl:=log_pos v1
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le mBig.1)
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have minX : (m:ℝ)*v/16≤(z:ℝ) := by
    have mv : 16≤m*v := (by decide : 16≤32).trans (mBig.1.trans (Nat.le_mul_of_pos_right _ ((by decide : 0<32).trans_le v32)))
    have t : m*v≤16*z := by dsimp only [z,numeratorEnd];omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by
      simpa only [mul_comm (z:ℝ) 16] using (by exact_mod_cast t : (m:ℝ)*v≤16*(z:ℝ)))
  let δ:=exp (-(loss N e (η/2))*H N)
  have δp : 0<δ := exp_pos _
  have hlow:= (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right minX δp.le)
    (by norm_num : (0:ℝ)≤16)).trans (num e q ok qp qlo)
  have b:=mul_le_mul hlow (den v q vlow qp) (div_nonneg vp.le (mul_nonneg (by norm_num) vl.le)) (Nat.cast_nonneg _)
  have lower : (v:ℝ)^2/(q:ℝ)*δ/(4096*log (v:ℝ))≤childReference q (y N) m v := by
    apply le_trans _ (div_le_div_of_nonneg_right b (mul_pos q0 mp).le)
    apply le_of_eq
    field_simp [q0.ne',mp.ne',vl.ne']
    ring
  apply le_trans _ lower
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4096) vl)).mpr
  have price:=mul_le_mul_of_nonneg_left (logs v v32 vup)
    (mul_nonneg (div_nonneg (sq_nonneg (v:ℝ)) q0.le) (exp_pos (-(loss N e η)*H N)).le)
  apply price.trans_eq
  rw [mul_assoc,←exp_add,show -(loss N e η)*H N+η/2*H N=-(loss N e (η/2))*H N by unfold loss;ring]

end LateInternalRationalOdds
