module

public import MainRoutedEarlyResidual
public import PhysicalLateAuxiliaryErrors

@[expose] public section

/-! Astra 6.2. Paying the integrated late main residual and the denominator stop at the printed scale. -/
noncomputable section
namespace PhysicalLateMainPrices
open Filter Real IntegerInputScales
open MainRoutedEarlyResidual (closePrice)
open OriginalMainProxyConcentration (error)
open scoped Topology
def C : ℝ:=240+3*closePrice
def tailPrice : ℝ:=10+65536*(16*C)
def extra (N : ℕ) : ℝ:=3*(4848*(error N)^2+16*C*(D N)^(-7*B N))+12*(D N)^(-7*B N)
theorem Cpos : 0<C:=by norm_num [C,closePrice]

theorem budget (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,
    extra N≤ε/16 ∧ (16*tailPrice)*(D N)^(-7*B N)≤(D N)^(-6*B N):=by
  obtain ⟨err,tail,_⟩:=PhysicalLateAuxiliaryErrors.decay 12
  have small : Tendsto extra atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using!
      (((err.const_mul 4848).add (tail.const_mul (16*C))).const_mul 3).add (tail.const_mul 12)
  filter_upwards [small.eventually (gt_mem_nhds (show (0:ℝ)<ε/16 by positivity)),
    Dtop.eventually_ge_atTop (16*tailPrice),geometry,IntegerInputScales.schedule 2] with N h d geo par
  refine ⟨h.le,?_⟩
  have dp:=zero_lt_one.trans_le geo.1
  calc
    _ ≤ D N*(D N)^(-7*B N) := mul_le_mul_of_nonneg_right d (rpow_nonneg dp.le _)
    _ = (D N)^(1+-7*B N):=by
      conv_lhs => arg 1;rw [←rpow_one (D N)]
      exact (rpow_add dp _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [par.2.2.2.2.1])

theorem factorResidual {m b c η R : ℝ} (mb : 0≤m*b) (scaled : b*m/4≤c)
    (η0 : 0≤η) (raw : R≤C*η*(m*b)^2) : R≤16*C*η*c^2 := by
  have h:=pow_le_pow_left₀ mb (show m*b≤4*c by linarith only [scaled, mul_comm b m]) 2
  have hh:=mul_le_mul_of_nonneg_left h (mul_nonneg Cpos.le η0)
  exact raw.trans (hh.trans_eq (by ring))

theorem costs {N : ℕ} {c m ε X V T P R S F G : ℝ}
    (cp : 0<c) (mass : (1:ℝ)/8≤m) (ep : 0<ε)
    (energy : X≤3*(P+R+S)+4*c^2*V) (bad : V≤3*(D N)^(-7*B N))
    (proxy : P≤4848*(error N)^2*c^2) (res : R≤16*C*(D N)^(-7*B N)*c^2)
    (density : S/(m*c^2)≤ε/6) (small : extra N≤ε/16)
    (tail : T≤F+G+(65536/c^2)*R+V)
    (rat : F≤(D N)^(-7*B N)) (prox : G≤6*(D N)^(-7*B N)) :
    X/(m*c^2)≤ε ∧ T≤tailPrice*(D N)^(-7*B N):=by
  have mp : 0<m:=(by norm_num : (0:ℝ)<1/8).trans_le mass
  let η:=(D N)^(-7*B N)
  have cn:=sq_nonneg c
  have cs:=sq_pos_of_pos cp
  have ds:=(div_le_iff₀ (mul_pos mp cs)).mp density
  have b:=mul_le_mul_of_nonneg_left bad (mul_nonneg (by norm_num : (0:ℝ)≤4) cn)
  have paid:=mul_le_mul_of_nonneg_right small cn
  unfold extra at paid
  have priced:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mass ep.le) cn
  constructor
  · apply (div_le_iff₀ (mul_pos mp cs)).mpr
    linarith only [energy,b,proxy,res,ds,paid,priced]
  · have h:=mul_le_mul_of_nonneg_left res (div_nonneg (by norm_num : (0:ℝ)≤65536) cn)
    have eq : (65536/c^2)*(16*C*η*c^2)=(65536*(16*C))*η:=by
      field_simp [cp.ne'] <;> ring
    change (65536/c^2)*R≤(65536/c^2)*(16*C*η*c^2) at h
    rw [eq] at h
    unfold tailPrice
    dsimp only [η] at h
    linarith only [tail,rat,prox,h,bad]
end PhysicalLateMainPrices
#print axioms PhysicalLateMainPrices.costs
