module

public import NativeLateMainWeightedRational
public import NativeWeightedRoutedTailBound
public import Batteries.Tactic.OpenPrivate
import all NativeWeightedRoutedTail

@[expose] public section

/-! Astra 6.2. The weighted rational tail on the actual printed main
incoming root law with fixed deterministic denominator weights. -/
noncomputable section
namespace NativeLateMainWeightedTail
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainPoolPrices NativeLateMainWeightedRational
open NativeWeightedRoutedTailBound (event)
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (mesh meshRanges)
open FifthChildRationalGrid (markedMean markedMono markedScale)
open NativeWeightedRoutedTail
open scoped Classical Topology BigOperators
open private scaleLower from NativeWeightedRoutedTail
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ωp : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s → ∀q : Incoming k N,q.val≤childCeiling k N j →
      ∀w : ℕ→ℝ,(∀b∈denominator (sourceWidth k N j),ω≤w b ∧ |w b|≤1) →
      @markedMean q.val (M N) ⟨(incomingData q).1.ne_zero⟩
        (event q.val (y N) (M N) (sourceWidth k N j) (lowEdge s) w)≤(D N)^(-7*B N) := by
  filter_upwards [energy late rh grh,poolFloor late rh grh,actualGuards late,meshRanges,
    OriginalWeightedExcess.meshPrices 7 1 1 (by norm_num) (by norm_num) (by norm_num),
    Dtop.eventually_ge_atTop (1600/ω^2),geometry] with N e floor guard meshBase reserve const geo
  intro j s band q hq w bounds
  letI : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩
  let V := sourceWidth k N j
  let P := lowEdge s
  let m := sourceReference q.val (y N) (M N) V P
  let J := (mesh N:ℝ)
  let Z := discrepancy q.val (y N) (M N) V P w
  let t := 400/(ω*m)^2
  have m0 : 0<m := (exp_pos _).trans_le (floor j s band q hq)
  have J1 : (1:ℝ)≤J := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshBase.1)
  have Jp : 0<J := zero_lt_one.trans_le J1
  have tm := mul_pos ωp m0
  have t0 : 0≤t := div_nonneg (by norm_num) (sq_nonneg _)
  have room := scaleLower q.val (y N) (M N) V P w ω ωp.le (incomingData q).1.pos
    ((by decide : 0<32).trans_le (guard j s band).fieldLarge) (fun b hb=>(bounds b hb).1)
  have point Q r s : event q.val (y N) (M N) V P w Q r s≤t*(Z Q r s)^2 := by
    unfold event
    split
    · rename_i far
      have low : ω*m/20≤|Z Q r s| := (div_le_div_of_nonneg_right room (by norm_num)).trans far.le
      have h := pow_le_pow_left₀ (div_nonneg tm.le (by norm_num)) low 2
      rw [sq_abs,div_pow] at h
      change (1:ℝ)≤(400/(ω*m)^2)*(Z Q r s)^2
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos tm)).mpr
      rw [one_mul]
      have k := (div_le_iff₀ (show (0:ℝ)<20^2 by norm_num)).mp h
      simpa only [show (20:ℝ)^2=400 by norm_num,mul_comm ((Z Q r s)^2)] using k
    · exact mul_nonneg t0 (sq_nonneg _)
  have sum := markedMono q.val (M N) _ _ (fun Q _ r _ s _=>point Q r s)
  rw [markedScale] at sum
  have h := sum.trans (mul_le_mul_of_nonneg_left (e j s band q hq w (fun b hb=>(bounds b hb).2)) t0)
  have sh : t*(4*m^2/J^2)=(1600/ω^2)*(1/J^2) := by dsimp only [t];field_simp [ωp.ne',m0.ne',Jp.ne'];ring
  change markedMean q.val (M N) _≤t*(4*m^2/J^2) at h
  rw [sh] at h
  have one : (1:ℝ)/J^2≤1/J := div_le_div_of_nonneg_left (by norm_num) Jp (le_self_pow₀ J1 (by decide))
  have bound : (1:ℝ)/J≤(D N)^(-(7*B N+1)) := reserve.2.1
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (one.trans bound) (by positivity)).trans
  have D0 : 0<D N := zero_lt_one.trans_le geo.1
  calc
    _ ≤ (D N)*(D N)^(-(7*B N+1)) := mul_le_mul_of_nonneg_right const (rpow_nonneg D0.le _)
    _ = _ := by nth_rw 1 [←rpow_one (D N)];rw [←rpow_add D0];congr 1;ring

end NativeLateMainWeightedTail
