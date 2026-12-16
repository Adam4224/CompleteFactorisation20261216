module

public import LateInternalAlgebraicOdds
public import LateInternalRationalOddsScale
public import MainInternalCleanQuotas
import all MainInternalCleanQuotas

@[expose] public section

/-! Astra 6.2. Literal dyadic main counters at reserve epsilon squared,
with room for both sharp analytic prices at each fixed late index. -/
noncomputable section
namespace LateInternalCounterQuotas
open Filter Real IntegerInputScales FifthWindowCase NativeLateMainSchedule
open MainInternalRationalOddsScale (high)
open scoped Classical Topology
open private inverseFromTime from MainInternalCleanQuotas
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000

def reserveQ (k : ℕ) : ℚ := (1/((2^k:ℕ):ℚ))^2

theorem reserveCast (k : ℕ) : (reserveQ k:ℝ)=LateAuxiliarySchedule.reserve k := by
  simp [reserveQ,LateAuxiliarySchedule.reserve,LateAuxiliarySchedule.epsilon]

theorem reservePos (k : ℕ) : 0<reserveQ k := by
  unfold reserveQ
  exact sq_pos_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by decide))))

def slack (k : ℕ) : ℝ := (83/100:ℝ)*(reserveQ k:ℝ)/8

theorem slackPos (k : ℕ) : 0<slack k :=
  div_pos (mul_pos (by norm_num) (by exact_mod_cast reservePos k)) (by norm_num)

def algHi (k : ℕ) : ℚ := 61/150+reserveQ k
def algLo (k : ℕ) : ℚ := (69/20)/3+reserveQ k
def rawHi (k : ℕ) : ℚ := FifthPrintedRawQuota.high (reserveQ k)
def rawLo (k : ℕ) : ℚ := algLo k+1/(3*FifthPrintedRawQuota.delta^2*1024)+reserveQ k

def alg (k N e : ℕ) : ℕ := MainInternalCleanQuotas.quota N (if high N e then algHi k else algLo k)
def raw (k N e : ℕ) : ℕ := MainInternalCleanQuotas.quota N (if high N e then rawHi k else rawLo k)

private theorem hiComparison (k : ℕ) :
    (83/100:ℝ)*(61/50)/3+LateInternalRationalOddsScale.highRatio/3+
      2*((83/100:ℝ)*(reserveQ k:ℝ))≤(83/100:ℝ)*(rawHi k:ℝ) := by
  have m : (FifthPrintedRawQuota.internalLoss:ℝ)≤
      max (FifthPrintedRawQuota.internalLoss:ℝ) (FifthPrintedRawQuota.sourceLoss:ℝ) := le_max_left _ _
  unfold rawHi FifthPrintedRawQuota.high LateInternalRationalOddsScale.highRatio
  push_cast
  norm_num [FifthPrintedRawQuota.delta,FifthPrintedRawQuota.theta]
  linarith only [m]

private theorem loComparison (k : ℕ) :
    (83/100:ℝ)*(69/20)/3+LateInternalRationalOddsScale.lowRatio/3+
      2*((83/100:ℝ)*(reserveQ k:ℝ))=(83/100:ℝ)*(rawLo k:ℝ) := by
  unfold rawLo algLo LateInternalRationalOddsScale.lowRatio FifthPrintedRawQuota.delta
  push_cast
  ring

theorem price (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀e : ℕ,
    exp (LateInternalAlgebraicOdds.loss N e (slack k)*H N)≤(alg k N e:ℝ) ∧
    exp ((LateInternalAlgebraicOdds.loss N e (slack k)+
      (LateInternalRationalOddsScale.ratio N e/3+slack k))*H N)≤(raw k N e:ℝ) := by
  have rp : 0<(reserveQ k:ℝ) := by exact_mod_cast reservePos k
  have ah : 0<algHi k := add_pos (by norm_num) (reservePos k)
  have al : 0<algLo k := add_pos (by norm_num) (reservePos k)
  have rh : 0<rawHi k := by
    have point := hiComparison k
    have d : 0<LateInternalRationalOddsScale.highRatio := by norm_num
      [LateInternalRationalOddsScale.highRatio,FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.alpha,
        FifthPrintedRawQuota.shrink,FifthPrintedRawQuota.theta,FifthPrintedRawQuota.delta,FifthPrintedRawQuota.kappa]
    exact_mod_cast (show 0<(rawHi k:ℝ) by linarith only [point,d,rp])
  have rl : 0<rawLo k := add_pos (add_pos al (by norm_num [FifthPrintedRawQuota.delta])) (reservePos k)
  have powAH := inverseFromTime (algHi k) ah ((83/100:ℝ)*(61/50)/3+slack k) (by
    norm_num [algHi,slack];linarith only [rp])
  have powAL := inverseFromTime (algLo k) al ((83/100:ℝ)*(69/20)/3+slack k) (by
    norm_num [algLo,slack];linarith only [rp])
  have powRH := inverseFromTime (rawHi k) rh
    ((83/100:ℝ)*(61/50)/3+slack k+(LateInternalRationalOddsScale.highRatio/3+slack k))
    (by dsimp only [slack];linarith only [hiComparison k,rp])
  have powRL := inverseFromTime (rawLo k) rl
    ((83/100:ℝ)*(69/20)/3+slack k+(LateInternalRationalOddsScale.lowRatio/3+slack k))
    (by dsimp only [slack];linarith only [loComparison k,rp])
  filter_upwards [powAH,powAL,powRH,powRL] with N ap aq rp rq
  intro e
  by_cases g : high N e
  · have thetaEq : theta N e=61/50 := if_pos g
    simpa only [alg,raw,if_pos g,thetaEq,MainInternalCleanQuotas.quota,
      LateInternalAlgebraicOdds.loss,LateInternalRationalOddsScale.ratio] using And.intro ap rp
  · have thetaEq : theta N e=69/20 := if_neg g
    simpa only [alg,raw,if_neg g,thetaEq,MainInternalCleanQuotas.quota,
      LateInternalAlgebraicOdds.loss,LateInternalRationalOddsScale.ratio] using And.intro aq rq

end LateInternalCounterQuotas
