module

public import PhysicalSignedPhase
public import ShortScoreDenominator

@[expose] public section

/-! Astra 6.2. The ordinary and clipped-score phase discrepancies on the
original fifth-source interval, with their actual pooled normalizations. -/

noncomputable section
namespace FifthPhaseDiscrepancy
open Filter Real Finset IntegerInputScales ShortScoreDenominator PhasePooling
open scoped Topology BigOperators Classical

private theorem averageBound (P : Finset ℕ) (f : ℕ → ℝ) {A : ℝ} (A0 : 0≤A)
    (hf : ∀ n, 0≤f n ∧ f n≤A) : 0≤average P f ∧ average P f≤A := by
  constructor
  · exact div_nonneg (sum_nonneg fun n _ => (hf n).1) (Nat.cast_nonneg _)
  · by_cases empty : (P.card:ℝ)=0
    · simpa only [average,empty,div_zero] using A0
    · have pp : 0<(P.card:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm empty)
      rw [average,div_le_iff₀ pp]
      calc
        _ ≤ ∑ _n∈P,A := sum_le_sum fun n _ => (hf n).2
        _ = _ := by simp [mul_comm]

private theorem wideFromGuards (x len m : ℕ) (xp : 0<x) (lg : 2≤log (x:ℝ))
    (smallM : (m:ℝ)≤(x:ℝ)^(1/8:ℝ)) (largeLen : (x:ℝ)^(15/16:ℝ)≤len) : 2*m≤len := by
  have xPos : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have gain : (2:ℝ)≤(x:ℝ)^(13/16:ℝ) := by
    rw [rpow_def_of_pos xPos]
    apply (log_le_iff_le_exp (by norm_num)).mp
    linarith only [lg,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have result : (2:ℝ)*m≤len := by
    calc
      _ ≤ 2*(x:ℝ)^(1/8:ℝ) := mul_le_mul_of_nonneg_left smallM (by norm_num)
      _ ≤ (x:ℝ)^(13/16:ℝ)*(x:ℝ)^(1/8:ℝ) := mul_le_mul_of_nonneg_right gain (rpow_nonneg xPos.le _)
      _ = (x:ℝ)^(15/16:ℝ) := by rw [←rpow_add xPos];norm_num
      _ ≤ _ := largeLen
  exact_mod_cast result

private theorem ordinaryPrice (C : ℝ) (C0 : 0≤C) (y x len m a : ℕ)
    (mp : 0<m) (lp : 0<len) (largeX : 2≤log (x:ℝ)) (short : len≤x)
    (smallM : (m:ℝ)≤(x:ℝ)^(1/8:ℝ)) (largeLen : (x:ℝ)^(15/16:ℝ)≤len)
    (raw :
      let P := ProgressionSieve.progression (x+1) len m a
      let S := pool (x+1) len m (a.gcd m)
      let φ : ℝ := (m/(a.gcd m)).totient
      |(∑ n∈P,ScalarPopulations.ordinary y n)-(∑ n∈S,ScalarPopulations.ordinary y n)/φ|
        ≤PhysicalSignedPhase.discrepancy (PhysicalSignedPhase.Test.ordinary (y := y)) C m x len) :
    let P := ProgressionSieve.progression (x+1) len m a
    let S := pool (x+1) len m (a.gcd m)
    |average P (ScalarPopulations.ordinary y)-average S (ScalarPopulations.ordinary y)|
      ≤8*(C+1)*(x:ℝ)^(-(1/4):ℝ) := by
  intro P S
  let o := PhysicalSignedPhase.Test.ordinary (y := y)
  let E := PhysicalSignedPhase.discrepancy o C m x len
  have xp := lp.trans_le short
  have xPos : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have x1 : (1:ℝ)≤x := by exact_mod_cast xp
  have mPos : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have lPos : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have wide := wideFromGuards x len m xp largeX smallM largeLen
  have size : ((len:ℝ)/m)/2≤(P.card:ℝ) := (SignedPhases.cardinality (x+1) len m a mp wide).1
  have principal := PhysicalPhases.principal (x+1) len m a mp wide o.read (E := E) raw
  change |average P o.read-average S o.read|≤(E+2*|average S o.read|)/(P.card:ℝ) at principal
  have mean := averageBound S o.read zero_le_one o.unit
  have meanAbs : |average S o.read|≤1 := by simpa only [abs_of_nonneg mean.1] using mean.2
  have E0 : 0≤E := by
    change 0≤2*(C*(m:ℝ)^SmoothPrefixTransfer.loss)*((x+len:ℕ):ℝ)^(1/2+SmoothPrefixTransfer.loss)*1
    positivity
  have mX : (m:ℝ)≤x := smallM.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le x1 (show (1/8:ℝ)≤1 by norm_num))
  have mPow : (m:ℝ)^(1/32:ℝ)≤(x:ℝ)^(1/32:ℝ) := rpow_le_rpow mPos.le mX (by norm_num)
  have endX : ((x+len:ℕ):ℝ)≤2*x := by
    have cast : (len:ℝ)≤x := by exact_mod_cast short
    push_cast
    linarith only [cast]
  have endPow : ((x+len:ℕ):ℝ)^(17/32:ℝ)≤2*(x:ℝ)^(17/32:ℝ) := by
    apply (rpow_le_rpow (Nat.cast_nonneg _) endX (by norm_num)).trans
    rw [mul_rpow (by norm_num : (0:ℝ)≤2) xPos.le]
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg xPos.le _)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show (17/32:ℝ)≤1 by norm_num)
  have Ebound : E≤4*C*(x:ℝ)^(9/16:ℝ) := by
    change 2*(C*(m:ℝ)^SmoothPrefixTransfer.loss)*((x+len:ℕ):ℝ)^(1/2+SmoothPrefixTransfer.loss)*1≤_
    norm_num [SmoothPrefixTransfer.loss]
    rw [Nat.cast_add] at endPow
    calc
      _ ≤ (2*(C*(x:ℝ)^(1/32:ℝ)))*(2*(x:ℝ)^(17/32:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mPow C0) (by norm_num))
          endPow (by positivity) (by positivity)
      _ = 4*C*((x:ℝ)^(1/32:ℝ)*(x:ℝ)^(17/32:ℝ)) := by ring
      _ = _ := by rw [←rpow_add xPos];norm_num
  have numerator : E+2≤(4*C+2)*(x:ℝ)^(9/16:ℝ) := by
    linarith only [Ebound,one_le_rpow x1 (show (0:ℝ)≤9/16 by norm_num),
      show (4*C+2)*(x:ℝ)^(9/16:ℝ)=4*C*(x:ℝ)^(9/16:ℝ)+2*(x:ℝ)^(9/16:ℝ) by ring]
  have ratio : (m:ℝ)/len≤(x:ℝ)^(-(13/16):ℝ) := by
    calc
      _ ≤ (x:ℝ)^(1/8:ℝ)/len := div_le_div_of_nonneg_right smallM lPos.le
      _ ≤ (x:ℝ)^(1/8:ℝ)/(x:ℝ)^(15/16:ℝ) := div_le_div_of_nonneg_left
        (rpow_nonneg xPos.le _) (rpow_pos_of_pos xPos _) largeLen
      _ = _ := by rw [←rpow_sub xPos];norm_num
  have denomPos := half_pos (div_pos lPos mPos)
  change |average P o.read-average S o.read|≤_
  calc
    _ ≤ (E+2*|average S o.read|)/(P.card:ℝ) := principal
    _ ≤ (E+2)/(P.card:ℝ) := div_le_div_of_nonneg_right (by linarith only [meanAbs]) (Nat.cast_nonneg _)
    _ ≤ (E+2)/(((len:ℝ)/m)/2) := div_le_div_of_nonneg_left (by positivity) denomPos size
    _ = (E+2)*(2*((m:ℝ)/len)) := by rw [div_div_eq_mul_div,div_div_eq_mul_div];ring
    _ ≤ ((4*C+2)*(x:ℝ)^(9/16:ℝ))*(2*(x:ℝ)^(-(13/16):ℝ)) :=
      mul_le_mul numerator (mul_le_mul_of_nonneg_left ratio (by norm_num)) (by positivity) (by positivity)
    _ = (8*C+4)*((x:ℝ)^(9/16:ℝ)*(x:ℝ)^(-(13/16):ℝ)) := by ring
    _ ≤ _ := by
      rw [←rpow_add xPos]
      norm_num
      exact mul_le_mul_of_nonneg_right (by linarith only [C0]) (rpow_nonneg xPos.le _)

private theorem scaleReserve (K : ℝ) (K0 : 0≤K) : ∀ᶠ N : ℕ in atTop,
    1≤R N ∧ R N≤H N ∧ K+2048*H N+80*R N≤log (N:ℝ)/256 := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp Dtop
  filter_upwards [geometry,grows.eventually_ge_atTop (256*(2128+K))] with N g big
  have D0 := zero_le_one.trans g.1
  have dp := zero_lt_one.trans_le g.1
  have r1 : 1≤R N := one_le_rpow g.1 (by norm_num)
  have rH : R N≤H N := by
    unfold H R
    exact (rpow_le_rpow_of_exponent_le g.1 (by norm_num)).trans
      (le_mul_of_one_le_right (rpow_nonneg D0 _) g.2.1)
  have h1 := r1.trans rH
  have identity : (D N)^(2/3:ℝ)*H N=log (N:ℝ) := by
    unfold H
    rw [←mul_assoc,←rpow_add dp]
    norm_num
    exact div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one g.2.1).ne'
  change 256*(2128+K)≤(D N)^(2/3:ℝ) at big
  have pay := mul_le_mul_of_nonneg_right big (zero_le_one.trans h1)
  rw [identity] at pay
  have Kto := le_mul_of_one_le_right K0 h1
  exact ⟨r1,rH,by nlinarith only [pay,rH,Kto]⟩

/-- The nonprincipal discrepancy and the exact principal-count correction
on the physical interval `(x, x+len]`. -/
theorem ordinary (grh : CharacterAbel.GRH) : ∀ᶠ N : ℕ in atTop,
    ∀ (y x len m a : ℕ) (d : ℝ), 0<m → 0<len → len≤x →
    log (N:ℝ)/64≤log (x:ℝ) → (m:ℝ)≤(x:ℝ)^(1/8:ℝ) → (x:ℝ)^(15/16:ℝ)≤len →
    exp (-(2048*H N))≤d →
    let P := ProgressionSieve.progression (x+1) len m a
    let S := pool (x+1) len m (a.gcd m)
    |average P (ScalarPopulations.ordinary y)-average S (ScalarPopulations.ordinary y)|
      ≤(d/2)*exp (-(80*R N)) := by
  obtain ⟨C,C0,phase⟩ := PhysicalSignedPhase.rawPhase grh
  let K := log (16*(C+1))
  have K0 : 0≤K := log_nonneg (by linarith only [C0] : (1:ℝ)≤16*(C+1))
  have logTop : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [scaleReserve K K0,logTop.eventually_ge_atTop 128] with N reserve near
  intro y x len m a d mp lp short logLower smallM largeLen dLower P S
  have xa : 2≤log (x:ℝ) := by linarith only [logLower,near]
  have raw := phase y x len m a PhysicalSignedPhase.Test.ordinary mp
  have price := ordinaryPrice C C0 y x len m a mp lp xa short smallM largeLen raw
  have xp : 0<(x:ℝ) := Nat.cast_pos.mpr (lp.trans_le short)
  have constant : 0<16*(C+1) := by linarith only [C0]
  have squeezing : 16*(C+1)*(x:ℝ)^(-(1/4):ℝ)≤exp (-(2048*H N))*exp (-(80*R N)) := by
    rw [rpow_def_of_pos xp,← exp_log constant,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    change K+log (x:ℝ)*(-(1/4):ℝ)≤-(2048*H N)+ -(80*R N)
    linarith only [reserve.2.2,logLower]
  have scaled := squeezing.trans (mul_le_mul_of_nonneg_right dLower (exp_pos _).le)
  exact price.trans (by linarith only [scaled])

def clippedOrdinary (N : ℕ) (ρ : ℝ) (y x len h : ℕ) (d : ℝ) (n : ℕ) : ℝ :=
  PhysicalSignedPhase.proxy (PhysicalSignedPhase.Test.ordinary (y := y)) x len h (z N) (U N ρ)
    d (n.gcd (DeterminantExceptions.modulus (z N) h))

/-- The clipped ordinary proxy uses the very same integer cell and shift. -/
theorem proxy (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (y x len m a h : ℕ) (d : ℝ), 0<m → 0<len → c*W N≤log ((len:ℝ)/m) → 0≤d →
    let P := ProgressionSieve.progression (x+1) len m a
    let S := pool (x+1) len m (a.gcd m)
    let v := clippedOrdinary N ρ y x len h d
    |average P v-average S v|≤(d/2)*exp (-(80*R N)) := by
  filter_upwards [ShortScoreDenominator.proxyTransfer ρ c ρ0 cp,scaleReserve 0 le_rfl] with N transfer scale
  intro y x len m a h d mp lp width d0 P S v
  let o := PhysicalSignedPhase.Test.ordinary (y := y)
  let w := PhysicalSignedPhase.proxy o x len h (z N) (U N ρ) d
  have positive : ∀s,0≤w s := PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ d0
  have support : ∀s,U N ρ<s → w s=0 := PhysicalSignedPhase.proxyOutside _ _ _ _ _ _ d0
  have raw := transfer (x+1) len m a h w mp lp width positive support
  change |average P v-average S v|≤2*exp (-(ShortScoreDenominator.κ N ρ+H N))*average S v at raw
  have bounded (n) : 0≤v n ∧ v n≤2*d :=
    ⟨positive _,min_le_right _ _⟩
  have mean := (averageBound S v (mul_nonneg (by norm_num) d0) bounded).2
  have r1 := scale.1
  have h1 := r1.trans scale.2.1
  have pay : 8*exp (-(ShortScoreDenominator.κ N ρ+H N))≤exp (-(80*R N)) := by
    rw [show (8:ℝ)=exp (log 8) from (exp_log (by norm_num)).symm,←exp_add]
    apply exp_le_exp.mpr
    unfold ShortScoreDenominator.κ
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),r1,h1,
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) ρ0) (zero_le_one.trans h1)]
  have factor : 0≤2*exp (-(ShortScoreDenominator.κ N ρ+H N)) := by positivity
  calc
    _ ≤ 2*exp (-(ShortScoreDenominator.κ N ρ+H N))*(2*d) := raw.trans (mul_le_mul_of_nonneg_left mean factor)
    _ = (d/2)*(8*exp (-(ShortScoreDenominator.κ N ρ+H N))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pay (by positivity)

/-- All three discrepancies on the same shifted phase, including the
ordinary-minus-proxy test used by the fifth-source determinant estimate. -/
theorem actual (grh : CharacterAbel.GRH) (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (y x len m a h : ℕ) (d : ℝ), 0<h → 0<m → 0<len → len≤x →
    log (N:ℝ)/64≤log (x:ℝ) → (m:ℝ)≤(x:ℝ)^(1/8:ℝ) → (x:ℝ)^(15/16:ℝ)≤len →
    c*W N≤log ((len:ℝ)/m) → exp (-(2048*H N))≤d →
    let P := ProgressionSieve.progression (x+1) len m a
    let S := pool (x+1) len m (a.gcd m)
    let f := ScalarPopulations.ordinary y
    let v := clippedOrdinary N ρ y x len h d
    let w := fun n => f n-v n
    |average P f-average S f|≤(d/2)*exp (-(80*R N)) ∧
    |average P v-average S v|≤(d/2)*exp (-(80*R N)) ∧
    |average P w-average S w|≤d*exp (-(80*R N)) := by
  filter_upwards [ordinary grh,proxy ρ c ρ0 cp] with N raw mod
  intro y x len m a h d _hp mp lp short lx sm ll width lo P S f v w
  have fb := raw y x len m a d mp lp short lx sm ll lo
  have vb := mod y x len m a h d mp lp width ((exp_pos _).le.trans lo)
  refine ⟨fb,vb,?_⟩
  change |average P (fun n => f n-v n)-average S (fun n => f n-v n)|≤_
  rw [PhysicalPhases.averageSub,PhysicalPhases.averageSub,
    show average P f-average P v-(average S f-average S v)=
      (average P f-average S f)-(average P v-average S v) by ring]
  exact (abs_sub _ _).trans ((add_le_add fb vb).trans_eq (by ring))

/-- In the physical cell, pooling the released phase uses exactly the
conditional content mean for the prime powers of `k` outside `h`. -/
theorem physical (grh : CharacterAbel.GRH) (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (y x len h k K b a : ℕ) (d : ℝ), 0<h → 0<k → 0<len → len≤x →
    k=K*b → h.Coprime K → PhysicalPhases.supportedOn b h → h.Coprime a →
    log (N:ℝ)/64≤log (x:ℝ) → ((h*k:ℕ):ℝ)≤(x:ℝ)^(1/8:ℝ) → (x:ℝ)^(15/16:ℝ)≤len →
    c*W N≤log ((len:ℝ)/(h*k:ℕ)) → exp (-(2048*H N))≤d →
    let P := ProgressionSieve.progression (x+1) len (h*k) a
    let w := fun n => ScalarPopulations.ordinary y n-clippedOrdinary N ρ y x len h d n
    let ref := ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd K) w (a.gcd K)
    |average P w-ref|≤d*exp (-(80*R N)) := by
  filter_upwards [actual grh ρ c ρ0 cp] with N phase
  intro y x len h k K b a d hp kp lp short split hk supp unit logX small large width density P w ref
  have est := (phase y x len (h*k) a h d hp (Nat.mul_pos hp kp) lp short logX small large width density).2.2
  change |average P w-average (pool (x+1) len (h*k) (a.gcd (h*k))) w|≤_ at est
  rw [PhysicalPhases.content split supp unit,
    PhysicalPhases.poolIsFibre x len h k K b (a.gcd K) split hk supp (Nat.gcd_dvd_right _ _)] at est
  exact est

end FifthPhaseDiscrepancy

#print axioms FifthPhaseDiscrepancy.ordinary
#print axioms FifthPhaseDiscrepancy.proxy
#print axioms FifthPhaseDiscrepancy.actual
#print axioms FifthPhaseDiscrepancy.physical
