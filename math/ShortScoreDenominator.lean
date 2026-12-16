module

public import IntegerInputScales
public import UnitCellPattern

@[expose] public section

/-! Astra 6.2. Rounded cutoff and sieve order for the ordinary score in the
shortened descent. The count is taken in the original integer cell. -/
noncomputable section
namespace ShortScoreDenominator
open Filter Real IntegerInputScales RoundedScoreCutoffs ScaleUnitSieve
open scoped Topology

def R (N : ℕ) : ℝ := (D N)^(13/100:ℝ)
def W (N : ℕ) : ℝ := (D N)^(2/3:ℝ)*lam N
def z (N : ℕ) : ℕ := up (1000*R N)
def logU (N : ℕ) (ρ : ℝ) : ℝ := (4*ρ+100)*(H N+R N)*log (2*(z N:ℝ))
def U (N : ℕ) (ρ : ℝ) : ℕ := up (logU N ρ)
def order (N : ℕ) (ρ : ℝ) : ℕ := ⌈(4*ρ+101)*H N⌉₊
def κ (N : ℕ) (ρ : ℝ) : ℝ := 3*ρ*H N+100*R N

private def capCost : ℝ := 120+10000*SmoothEuler.tiltConstant 1
private def widthCost (ρ : ℝ) : ℝ := 3*ρ+3+1002*((4*ρ+103)+2*(4*ρ+100))

private theorem scales (ρ c : ℝ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    1≤R N ∧ 1≤H N ∧ R N≤H N ∧ capCost*R N≤H N ∧
    widthCost ρ*(H N*R N)≤c*W N := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<61/300)).comp Dtop
  filter_upwards [geometry,grows.eventually_ge_atTop (max (max 1 capCost) (widthCost ρ/c))] with N geo large
  have d1 := geo.1
  have l1 := geo.2.1
  have dp := zero_lt_one.trans_le d1
  let G := (D N)^(61/300:ℝ)
  have g1 : 1≤G := (le_max_left 1 capCost).trans ((le_max_left _ _).trans large)
  have gCap : capCost≤G := (le_max_right 1 capCost).trans ((le_max_left _ _).trans large)
  have gWidth : widthCost ρ/c≤G := (le_max_right _ _).trans large
  have r1 : 1≤R N := one_le_rpow d1 (by norm_num)
  have r0 := zero_le_one.trans r1
  have powerH : G*R N=(D N)^(1/3:ℝ) := by
    dsimp [G,R]
    rw [←rpow_add dp]
    norm_num
  have powerW : G*(H N*R N)=W N := by
    unfold H W
    rw [show G*((D N)^(1/3:ℝ)*lam N*R N)=(G*R N)*(D N)^(1/3:ℝ)*lam N by ring,
      powerH,←rpow_add dp]
    norm_num
  have gp : (D N)^(1/3:ℝ)≤H N := by
    rw [H]
    exact le_mul_of_one_le_right (rpow_nonneg dp.le _) l1
  have rH : R N≤H N := by
    rw [←one_mul (R N)]
    exact (mul_le_mul_of_nonneg_right g1 r0).trans (powerH.le.trans gp)
  have capH : capCost*R N≤H N := (mul_le_mul_of_nonneg_right gCap r0).trans (powerH.le.trans gp)
  have cWidth := (div_le_iff₀ cp).mp gWidth
  have width := mul_le_mul_of_nonneg_right cWidth (mul_nonneg (zero_le_one.trans (r1.trans rH)) r0)
  rw [mul_comm G c,mul_assoc,powerW] at width
  exact ⟨r1,r1.trans rH,rH,capH,width⟩

private theorem limits (N : ℕ) (ρ : ℝ) (ρ0 : 0≤ρ)
    (r1 : 1≤R N) (h1 : 1≤H N) (rh : R N≤H N) (cash : capCost*R N≤H N) :
    let C := UniformPattern.cap (tau (z N)) 1
    0<z N ∧ 0<U N ρ ∧ 0<order N ρ ∧ 0<tau (z N) ∧ tau (z N)≤1/2 ∧
      tau (z N)*log (2*(z N:ℝ))≤1 ∧ 1≤C ∧
      exp 1*log C≤(order N ρ:ℝ)*exp (-1) ∧ κ N ρ+H N+log (16*C)≤(order N ρ:ℝ) ∧
      κ N ρ+H N+log (16*C)+((order N ρ:ℝ)+1)*log (1+(z N:ℝ))+log (U N ρ:ℝ)
        ≤widthCost ρ*(H N*R N) := by
  intro C
  let Q := log (2*(z N:ℝ))
  let T := SmoothEuler.tiltConstant 1
  have r0 := zero_le_one.trans r1
  have h0 := zero_le_one.trans h1
  have T0 : 0≤T := div_nonneg (exp_pos _).le baselinePos.le
  obtain ⟨zp,zlo,zhi⟩ := ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤1000) r0)
  change 0<z N at zp
  change 1000*R N≤log (z N:ℝ) at zlo
  change log (z N:ℝ)≤1000*R N+log 2 at zhi
  have z1 : (1:ℝ)≤z N := by exact_mod_cast zp
  have zpos := zero_lt_one.trans_le z1
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l2hi := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have Qeq : Q=log 2+log (z N:ℝ) := log_mul (by norm_num) zpos.ne'
  have Q2 : 2≤Q := by linarith only [Qeq,l2,zlo,r1]
  have Qp : 0<Q := by linarith only [Q2]
  have Qb : Q≤1002*R N := by linarith only [Qeq,zhi,l2hi,r1]
  have meshLog : log (1+(z N:ℝ))≤1002*R N :=
    (log_le_log (by positivity) (by linarith only [z1] : 1+(z N:ℝ)≤2*z N)).trans Qb
  have Cform : C=(1+Q)^T := by simp [C,UniformPattern.cap,tau,Q,T]
  have C1 : 1≤C := by rw [Cform];exact one_le_rpow (by linarith only [Qp]) T0
  have lc : log C≤1002*T*R N := by
    rw [Cform,log_rpow (by linarith only [Qp] : 0<1+Q)]
    have lg := log_le_sub_one_of_pos (by linarith only [Qp] : 0<1+Q)
    calc
      _≤T*Q := mul_le_mul_of_nonneg_left (by linarith only [lg]) T0
      _≤_ := by linarith only [mul_le_mul_of_nonneg_left Qb T0]
  have l16 : log (16*C)≤(15+1002*T)*R N := by
    rw [log_mul (by norm_num) (zero_lt_one.trans_le C1).ne']
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),lc,r1]
  have klow : (4*ρ+101)*H N≤(order N ρ:ℝ) := Nat.le_ceil _
  have kpos : 0<order N ρ := Nat.cast_pos.mp
    ((mul_pos (by linarith only [ρ0]) (lt_of_lt_of_le zero_lt_one h1)).trans_le klow)
  have khi : (order N ρ:ℝ)+1≤(4*ρ+103)*H N := by
    have hi := Nat.ceil_lt_add_one (mul_nonneg (by linarith only [ρ0] : 0≤4*ρ+101) h0)
    change (order N ρ:ℝ)<_ at hi
    linarith only [hi,h1,show (4*ρ+103)*H N=(4*ρ+101)*H N+2*H N by ring]
  have Ubase : 0≤logU N ρ := mul_nonneg (mul_nonneg (by linarith only [ρ0]) (add_nonneg h0 r0)) Qp.le
  obtain ⟨Up,_Ulo,Uhi⟩ := ceilLog Ubase
  have Ul : log (U N ρ:ℝ)≤(4*ρ+100)*(2*H N)*(1002*R N)+1 := by
    have f0 : 0≤4*ρ+100 := by linarith only [ρ0]
    have part := mul_le_mul_of_nonneg_left (by linarith only [rh] : H N+R N≤2*H N) f0
    have full := mul_le_mul part Qb Qp.le (mul_nonneg f0 (by positivity : 0≤2*H N))
    change log (U N ρ:ℝ)≤(4*ρ+100)*(H N+R N)*Q+log 2 at Uhi
    linarith only [Uhi,full,l2hi]
  have HtoK : H N≤(order N ρ:ℝ) :=
    (le_mul_of_one_le_left h0 (by linarith only [ρ0])).trans klow
  have ord : exp 1*log C≤(order N ρ:ℝ)*exp (-1) := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (le_div_iff₀ (exp_pos 1)).mpr
    have e3 : exp 1≤3 := (lt_trans exp_one_lt_d9 (by norm_num)).le
    have a := mul_le_mul e3 lc (log_nonneg C1) (by norm_num : (0:ℝ)≤3)
    have b := mul_le_mul a e3 (exp_pos 1).le (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) T0) r0))
    have k : 9*(1002*T*R N)≤capCost*R N := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by change _≤120+10000*T;linarith only [T0]) r0
    linarith only [b,k,cash,HtoK]
  have payH : κ N ρ+H N+log (16*C)≤(3*ρ+2)*H N := by
    have cover : (115+1002*T)*R N≤capCost*R N :=
      mul_le_mul_of_nonneg_right (by change _≤120+10000*T;linarith only [T0]) r0
    dsimp only [κ]
    linarith only [l16,cover,cash,show (3*ρ+2)*H N=3*ρ*H N+2*H N by ring]
  have pay := payH.trans ((mul_le_mul_of_nonneg_right (by linarith only [ρ0] : 3*ρ+2≤4*ρ+101) h0).trans klow)
  refine ⟨zp,Up,kpos,one_div_pos.mpr Qp,one_div_le_one_div_of_le (by norm_num) Q2,
    (one_div_mul_cancel Qp.ne').le,C1,ord,pay,?_⟩
  have right := mul_nonneg (by linarith only [ρ0] : 0≤4*ρ+103) h0
  have step := mul_le_mul khi meshLog (log_nonneg (by linarith only [z1])) right
  have hr : H N≤H N*R N := le_mul_of_one_le_right h0 r1
  have payHR := mul_le_mul_of_nonneg_left hr (by linarith only [ρ0] : 0≤3*ρ+2)
  calc
    _≤(3*ρ+2)*(H N*R N)+((4*ρ+103)*H N)*(1002*R N)+
        ((4*ρ+100)*(2*H N)*(1002*R N)+1) := by linarith only [payH,payHR,step,Ul]
    _≤widthCost ρ*(H N*R N) := by dsimp only [widthCost];linarith only [h1,hr]

theorem pricesStrong (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ m len : ℕ, 0<m → 0<len → c*W N≤log ((len:ℝ)/m) →
    let ε := UniformPattern.error (z N) (order N ρ) m (U N ρ) len (tau (z N)) 1
    0<tau (z N) ∧ tau (z N)≤1/2 ∧ tau (z N)*log (2*(z N:ℝ))≤1 ∧
    ε≤3*exp (-(κ N ρ+H N))/16 ∧ 2*(ε+(m:ℝ)/len)≤exp (-(κ N ρ+H N))/2 := by
  filter_upwards [scales ρ c cp] with N geo
  obtain ⟨r1,h1,rh,cash,mesh⟩ := geo
  obtain ⟨_zp,Up,kp,tp,ts,sc,C1,ord,pay,width⟩ := limits N ρ ρ0 r1 h1 rh cash
  intro m len mp lp size ε
  obtain ⟨_edge,err,both⟩ := PhasePatternBudget.prices (z N) (order N ρ) m (U N ρ) len (tau (z N)) 1
    (κ N ρ+H N) kp mp Up lp C1 ord pay (width.trans (mesh.trans size))
  exact ⟨tp,ts,sc,err,both⟩

theorem prices (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ m len : ℕ, 0<m → 0<len → c*W N≤log ((len:ℝ)/m) →
    let ε := UniformPattern.error (z N) (order N ρ) m (U N ρ) len (tau (z N)) 1
    0<tau (z N) ∧ tau (z N)≤1/2 ∧ tau (z N)*log (2*(z N:ℝ))≤1 ∧
    ε≤3*exp (-κ N ρ)/16 ∧ 2*(ε+(m:ℝ)/len)≤exp (-κ N ρ)/2 := by
  filter_upwards [pricesStrong ρ c ρ0 cp,scales ρ c cp] with N price geo
  have expo : exp (-(κ N ρ+H N))≤exp (-κ N ρ) := exp_le_exp.mpr (by linarith only [geo.2.1])
  intro m len mp lp width ε
  obtain ⟨tp,ts,sc,err,both⟩ := price m len mp lp width
  refine ⟨tp,ts,sc,err.trans ?_,both.trans ?_⟩ <;> linarith only [expo]

theorem phase (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ x len m a h s : ℕ, 0<m → 0<len → c*W N≤log ((len:ℝ)/m) →
    let Q := DeterminantExceptions.modulus (z N) h
    s∣Q → s≤U N ρ →
    let M := ((len:ℝ)/m)*PatternFrequency.phaseDensity m a Q s
    |((PatternArithmetic.withContent x len m a Q s).card:ℝ)-M|≤M*(3*exp (-(κ N ρ+H N))/16) := by
  filter_upwards [pricesStrong ρ c ρ0 cp] with N price
  intro x len m a h s mp lp width Q sq su M
  obtain ⟨tp,ts,sc,err,_both⟩ := price m len mp lp width
  have estimate := UniformPattern.full x len m a (z N) h s (U N ρ) (order N ρ) mp lp sq su tp ts sc
  refine estimate.trans (mul_le_mul_of_nonneg_left err (mul_nonneg (by positivity) ?_))
  unfold PatternFrequency.phaseDensity
  split
  · apply mul_nonneg (by positivity)
    exact (PatternFrequency.densityPositive _ (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le
  · exact le_rfl

theorem unitCell (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ x len h s : ℕ, 0<h → 0<len → c*W N≤log ((len:ℝ)/h) →
    let Q := DeterminantExceptions.modulus (z N) h
    s∣Q → s≤U N ρ →
    let cnt := ((ContentProjection.cell x len h).filter (fun n => n.gcd Q=s)).card
    let M := ((h.totient:ℝ)*(len:ℝ)/h)*UnitCellPattern.probability Q s
    |(cnt:ℝ)-M|≤M*(3*exp (-(κ N ρ+H N))/16) := by
  filter_upwards [pricesStrong ρ c ρ0 cp] with N price
  intro x len h s hp lp width Q sq su cnt M
  obtain ⟨tp,ts,sc,err,_both⟩ := price h len hp lp width
  have estimate := UnitCellPattern.rawDenominator x len h (z N) s (U N ρ) (order N ρ) hp lp sq su tp ts sc
  refine estimate.trans (mul_le_mul_of_nonneg_left err (mul_nonneg (by positivity) ?_))
  unfold UnitCellPattern.probability
  exact mul_nonneg (by positivity)
    (PatternFrequency.densityPositive _ (fun _ hq => Nat.prime_of_mem_primeFactors hq)).le

/-- A retained nonnegative score has the same relative precision when
comparing an individual progression to the pooled phases of its content. -/
theorem proxyTransfer (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (x len m a h : ℕ) (v : ℕ → ℝ), 0<m → 0<len → c*W N≤log ((len:ℝ)/m) →
    (∀ s, 0≤v s) → (∀ s, U N ρ<s → v s=0) →
    let Q := DeterminantExceptions.modulus (z N) h
    let f := fun n : ℕ => v (n.gcd Q)
    let P := PhasePooling.average (PhasePooling.pool x len m (a.gcd m)) f
    |PhasePooling.average (ProgressionSieve.progression x len m a) f-P|
      ≤2*exp (-(κ N ρ+H N))*P := by
  filter_upwards [pricesStrong ρ c ρ0 cp,scales ρ c cp] with N price geo
  intro x len m a h v mp lp width vz support Q f P
  let t := exp (-(κ N ρ+H N))
  let E := UniformPattern.error (z N) (order N ρ) m (U N ρ) len (tau (z N)) 1
  let ε := 2*(E+(m:ℝ)/len)
  obtain ⟨tp,ts,sc,_err,both⟩ := price m len mp lp width
  have lt : ε≤t/2 := both
  have t1 : t≤1 := exp_le_one_iff.mpr (by
    have a := mul_nonneg ρ0 (zero_le_one.trans geo.2.1)
    dsimp only [κ]
    linarith only [geo.1,geo.2.1,a])
  have E0 : 0≤E := by
    have cf := UniformPattern.costs (z N) ∅ (Finset.empty_subset _) tp ts sc
    have logC : 0≤log (UniformPattern.cap (tau (z N)) 1) := by simpa only [Finset.sum_empty] using cf.2.1
    have C0 : 0≤UniformPattern.cap (tau (z N)) 1 := by unfold UniformPattern.cap;positivity
    dsimp only [E,UniformPattern.error]
    positivity
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have half : (m:ℝ)/len≤1/2 := by change 2*(E+(m:ℝ)/len)≤t/2 at both;linarith only [both,t1,E0]
  have wide : 2*m≤len := by
    have h := (div_le_iff₀ lr).mp half
    exact_mod_cast (show (2:ℝ)*m≤len by linarith only [h])
  have epsHalf : ε≤1/2 := by linarith only [lt,t1]
  have epsLt : ε<1 := lt_of_le_of_lt epsHalf (by norm_num)
  have eq := PhasePooling.proxyTransfer x len m a (z N) h (U N ρ) (order N ρ) mp wide v vz support tp ts sc epsLt
  have P0 : 0≤P := by
    dsimp only [P,PhasePooling.average]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => vz _)) (Nat.cast_nonneg _)
  have ratio : 2*ε/(1-ε)≤2*t := by
    apply (div_le_iff₀ (by linarith only [epsHalf] : 0<1-ε)).mpr
    have t0 : 0≤t := (exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left epsHalf t0
    nlinarith only [lt,hmul]
  exact eq.trans (mul_le_mul_of_nonneg_right ratio P0)

theorem vanishingReserve : Tendsto (fun N => exp (-H N)) atTop (𝓝 0) := by
  have power := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have growth : Tendsto H atTop atTop := tendsto_atTop.mpr (fun b => by
    filter_upwards [geometry,power.eventually_ge_atTop b] with N geo low
    exact low.trans (le_mul_of_one_le_right (rpow_nonneg (zero_le_one.trans geo.1) _) geo.2.1))
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp growth)

end ShortScoreDenominator
#print axioms ShortScoreDenominator.pricesStrong
#print axioms ShortScoreDenominator.prices
#print axioms ShortScoreDenominator.phase
#print axioms ShortScoreDenominator.unitCell
#print axioms ShortScoreDenominator.proxyTransfer
#print axioms ShortScoreDenominator.vanishingReserve
