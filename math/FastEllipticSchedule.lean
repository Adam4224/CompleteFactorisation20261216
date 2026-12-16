module

public import FastEllipticPublished

@[expose] public section

/-! Astra 6.2. The rounded widths and confidence for the actual fast
split test on a clean numerical residual. -/
noncomputable section
namespace FastEllipticSchedule
open FastEllipticBranch FastEllipticPublished
open Real Filter
open scoped Classical Topology

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

abbrev bits := GuardedCantorRecognition.cutoffBits

def width (y : ℕ) : ℕ := 2^(SmallPart.ceilDiv (7071*bits y) 10000)

def trials (a y L : ℕ) : ℕ :=
  (a.size+y.size+1)^2*L*2^(SmallPart.ceilDiv (500021213*bits y) 707100000)

private theorem ceilDivMul {a d : ℕ} (positive : 0<d) : a≤SmallPart.ceilDiv a d*d := by
  have residue := Nat.mod_lt (a+d-1) positive
  have e := Nat.mod_add_div (a+d-1) d
  unfold SmallPart.ceilDiv
  rw [Nat.mul_comm]
  omega

private theorem ratioCeil (m k : ℕ) {d : ℕ} (positive : 0<d) :
    (m:ℝ)/d*k ≤ (SmallPart.ceilDiv (m*k) d:ℝ) := by
  have castIneq : (m:ℝ)*k≤(SmallPart.ceilDiv (m*k) d:ℝ)*d := by
    exact_mod_cast ceilDivMul (a:=m*k) positive
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by exact_mod_cast positive)).mpr castIneq

private theorem timeBound {p y : ℕ} (p4 : 4≤p) (py : p≤y) :
    time p≤(bits y:ℝ)*log 2 :=
  GuardedCantorRecognition.timeLeCutoff p4 py

theorem widthCovers {p y : ℕ} (p4 : 4≤p) (py : p≤y) : NumericalPrimeBands.cutoff p≤width y := by
  unfold NumericalPrimeBands.cutoff width
  apply Nat.ceil_le.mpr
  have t := mul_le_mul_of_nonneg_left (timeBound p4 py) (show 0≤alpha by norm_num [alpha,NumericalPrimeBands.alpha])
  have r := mul_le_mul_of_nonneg_right (ratioCeil 7071 (bits y) (by decide : 0<10000))
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  have logLe : alpha*time p≤(SmallPart.ceilDiv (7071*bits y) 10000:ℝ)*log 2 := by
    rw [←mul_assoc] at t
    exact t.trans r
  have expLe := exp_le_exp.mpr logLe
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at expLe
  exact_mod_cast expLe

private theorem trialPower {y : ℕ} (y4 : 4≤y) :
    exp ((beta+3*slack)*time y) ≤ ((2^(SmallPart.ceilDiv (500021213*bits y) 707100000):ℕ):ℝ) := by
  have t := mul_le_mul_of_nonneg_left (timeBound y4 le_rfl)
    (show 0≤beta+3*slack by norm_num [beta,slack,NumericalPrimeBands.beta,NumericalPrimeBands.slack])
  have r := mul_le_mul_of_nonneg_right (ratioCeil 500021213 (bits y) (by decide : 0<707100000))
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  have rate : beta+3*slack=(500021213:ℝ)/707100000 := by norm_num [beta,slack,NumericalPrimeBands.beta,NumericalPrimeBands.slack]
  rw [←mul_assoc,rate] at t
  have expLe := exp_le_exp.mpr (t.trans r)
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at expLe
  rw [rate]
  exact_mod_cast expLe

private theorem logFour {p : ℕ} (p4 : 4≤p) : 1≤log (p:ℝ) := by
  have le4 : (4:ℝ)≤p := by exact_mod_cast p4
  have lower := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at lower
  have bound := log_le_log (by norm_num : (0:ℝ)<4) le4
  rw [show (4:ℝ)=2^2 by norm_num,log_pow] at bound
  norm_num at lower bound
  linarith only [lower,bound]

private theorem timeMono {p y : ℕ} (p4 : 4≤p) (py : p≤y) : time p≤time y := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have l := log_le_log pp (show (p:ℝ)≤y by exact_mod_cast py)
  have pos : 0<log (p:ℝ) := zero_lt_one.trans_le (logFour p4)
  exact sqrt_le_sqrt (mul_le_mul l (log_le_log pos l) (log_nonneg (logFour p4)) (pos.le.trans l))

private theorem logTop : Tendsto (fun p : ℕ => log (p:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem timeTop : Tendsto time atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [logTop.eventually_ge_atTop (max (r^2) (exp 1))] with p hp
  have v : 0≤log (p:ℝ) := (exp_pos 1).le.trans ((le_max_right _ _).trans hp)
  have lg : 1≤log (log (p:ℝ)) := by
    have e := log_le_log (exp_pos 1) ((le_max_right (r^2) (exp 1)).trans hp)
    simpa only [log_exp] using e
  by_cases nonneg : 0≤r
  · apply (Real.le_sqrt nonneg (mul_nonneg v (by linarith only [lg]))).mpr
    exact ((le_max_left _ _).trans hp).trans (by simpa using mul_le_mul_of_nonneg_left lg v)
  · exact (le_of_not_ge nonneg).trans (sqrt_nonneg _)

theorem enoughEventually : ∀ᶠ p : ℕ in atTop,6≤expectedOrders p := by
  filter_upwards [logTop.eventually_ge_atTop 16,
    logTop.eventually RecognitionTarget.freqEventually,
    (tendsto_log_atTop.comp logTop).eventually_ge_atTop 8] with p pv cube log8
  let v := log (p:ℝ)
  have vp : 0<v := by linarith only [pv]
  have pp : 0<(p:ℝ) := by
    by_cases pz : p=0
    · norm_num [pz] at pv
    · exact_mod_cast Nat.pos_of_ne_zero pz
  change 8≤log v at log8
  have lv : 0≤log v := by linarith only [log8]
  have s64 : 64≤(log v)^2 := by nlinarith only [sq_nonneg (log v-8), log8]
  have cv : 64*log v≤v := by
    calc
      _ ≤ (log v)^2*log v := mul_le_mul_of_nonneg_right s64 lv
      _ = (log v)^3 := by ring
      _ ≤ v := cube
  have sub : time p≤v/8 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left cv vp.le]
  have rate : (beta+slack)*time p≤v/8 :=
    (mul_le_of_le_one_left (sqrt_nonneg _) (by norm_num [beta,slack,NumericalPrimeBands.beta,NumericalPrimeBands.slack])).trans sub
  unfold expectedOrders
  rw [←exp_log (sqrt_pos.mpr pp),log_sqrt pp.le,←exp_add]
  have e := exp_le_exp.mpr (show 3*v/8≤v/2-((beta+slack)*time p) by linarith only [rate])
  have low : (6:ℝ)≤3*v/8+1 := by linarith only [pv]
  exact low.trans ((add_one_le_exp _).trans e)

private theorem logLeBits {y : ℕ} (y0 : 0<y) : log (y:ℝ)≤y.size := by
  have py : 0<(y:ℝ) := by exact_mod_cast y0
  have le : (y:ℝ)≤(2:ℝ)^y.size := by exact_mod_cast (Nat.lt_size_self y).le
  have l := log_le_log py le
  rw [log_pow] at l
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact l.trans (mul_le_of_le_one_right (by positivity) (by norm_num at t; exact t))

private theorem confidenceEventually {c : ℝ} (c0 : 0<c) :
    ∀ᶠ y : ℕ in atTop,128≤c^2/16*exp (2*slack*time y) := by
  have s : 0<2*slack := by norm_num [slack,NumericalPrimeBands.slack]
  filter_upwards [timeTop.eventually_ge_atTop (log (2048/c^2)/(2*slack))] with y hy
  have e := exp_le_exp.mpr ((div_le_iff₀ s).mp hy)
  rw [exp_log (by positivity : 0<(2048:ℝ)/c^2)] at e
  have total := mul_le_mul_of_nonneg_left e (by positivity : 0≤c^2/16)
  convert total using 1
  · field_simp [c0.ne']
    ring
  · congr 2
    ring

private theorem paidTrials {c : ℝ} {a p y L : ℕ} (p4 : 4≤p) (py : p≤y)
    (confidence : 128≤c^2/16*exp (2*slack*time y)) :
    128*(L:ℝ) ≤ (trials a y L:ℝ)*(c^2/16*exp (-((beta+slack)*time p))/log (y:ℝ)) := by
  have y4 := p4.trans py
  have yp : 0<log (y:ℝ) := zero_lt_one.trans_le (logFour y4)
  have yl := logLeBits (show 0<y by omega)
  have b : (1:ℝ)≤(a.size:ℝ)+y.size+1 := by
    exact le_add_of_nonneg_left (by positivity)
  have ys : log (y:ℝ)≤((a.size:ℝ)+y.size+1)^2 := by
    apply yl.trans
    nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤(a.size:ℝ)+y.size+1 by positivity),
      show 0≤(a.size:ℝ) by positivity]
  have ratio : (1:ℝ)≤((a.size:ℝ)+y.size+1)^2/log (y:ℝ) :=
    (le_div_iff₀ yp).mpr (by simpa using ys)
  have rp : exp (-((beta+slack)*time y))≤exp (-((beta+slack)*time p)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (timeMono p4 py) (by norm_num [beta,slack,NumericalPrimeBands.beta,NumericalPrimeBands.slack])))
  have pp := trialPower y4
  let power : ℕ := 2^(SmallPart.ceilDiv (500021213*bits y) 707100000)
  have confScaled : (128:ℝ)*(L:ℝ)≤c^2/16*exp (2*slack*time y)*L :=
    mul_le_mul_of_nonneg_right confidence (Nat.cast_nonneg L)
  have power0 : 0≤(power:ℝ) := Nat.cast_nonneg power
  have ec0 : 0≤exp (-((beta+slack)*time p)) := (exp_pos _).le
  have ey0 : 0≤exp (-((beta+slack)*time y)) := (exp_pos _).le
  have scale0 : 0≤(L:ℝ)*(c^2/16) :=
    mul_nonneg (Nat.cast_nonneg L) (div_nonneg (sq_nonneg c) (by norm_num))
  have price0 := mul_nonneg scale0 (mul_nonneg power0 ec0)
  calc
    (128:ℝ)*(L:ℝ) ≤ c^2/16*exp (2*slack*time y)*L := confScaled
    _ = (L:ℝ)*(c^2/16)*(exp ((beta+3*slack)*time y)*exp (-((beta+slack)*time y))) := by
      rw [←exp_add,show (beta+3*slack)*time y + -((beta+slack)*time y)=2*slack*time y by ring]
      ring
    _ ≤ (L:ℝ)*(c^2/16)*((power:ℝ)*exp (-((beta+slack)*time p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul pp rp ey0 power0) scale0
    _ ≤ (L:ℝ)*(c^2/16)*((power:ℝ)*exp (-((beta+slack)*time p)))*
        (((a.size:ℝ)+y.size+1)^2/log (y:ℝ)) := le_mul_of_one_le_right price0 ratio
    _ = _ := by
      have shape : trials a y L = (a.size+y.size+1)^2*L*power := rfl
      rw [shape]
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      ring

/-- Uniform confidence for the actual numerical branch with a good prime
in range and a distinct prime above three. Only the two published local
triple counts are external curve-count premises. -/
theorem cleanBranchFailure {c : ℝ} (c0 : 0<c) (published : PublishedTriples c) :
    ∃ P Y : ℕ, ∀ (a p q y B L : ℕ) [NeZero a] [NeZero p] [NeZero q]
      [Fact p.Prime] [Fact q.Prime], P≤p → Y≤y → 3<p → 3<q → 0<B → p≤y →
      p*q∣a → p.Coprime q → ¬NumericalPrimeBands.bad p →
      ∀ (primeTest : ℕ→Bool), (∀ r,primeTest r=decide r.Prime) →
      failureProbability a primeTest y (width y) (B^4) (trials a y L) ≤ exp (-128*(L:ℝ)) := by
  obtain ⟨P,orders⟩ := eventually_atTop.mp enoughEventually
  obtain ⟨Y,confidence⟩ := eventually_atTop.mp (confidenceEventually c0)
  refine ⟨P,Y,?_⟩
  intro a p q y B L _ _ _ _ _ hp hy p3 q3 B0 py div cop good primeTest correct
  have p4 : 4≤p := by omega
  let s := B^4-1
  have bitCap : s+1=B^4 := Nat.sub_add_cancel (Nat.one_le_pow _ _ B0)
  have lower := goodSplitProbability c0 published div cop p3 q3 primeTest correct y (width y) s py
    (widthCovers p4 py) good (orders p hp)
  rw [bitCap] at lower
  have rate : 0≤c^2/16*exp (-((beta+slack)*time p))/log (y:ℝ) :=
    div_nonneg (by positivity) ((logFour (p4.trans py)).trans' zero_le_one)
  exact (amplified primeTest y (width y) (B^4) (trials a y L) rate lower).trans
    (exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg (paidTrials p4 py (confidence y hy))))

#print axioms cleanBranchFailure

end FastEllipticSchedule
end
