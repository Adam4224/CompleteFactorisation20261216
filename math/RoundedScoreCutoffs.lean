module

public import SignedEnergyOnCell

@[expose] public section

/-! Astra 6.2. Exact integer cutoffs for both different score tails.
The large score pays for the inverse square density on restoration. -/
noncomputable section
namespace RoundedScoreCutoffs
open Filter Finset Real ScaleUnitSieve
open scoped Topology Classical

def up (t : ℝ) := ⌈exp t⌉₊
def down (t : ℝ) := ⌊exp t⌋₊
def highLog (ρ H a : ℝ) (z : ℕ) := (2*ρ+20)*(H+a/8)*log (2*(z:ℝ))
def overhead (z : ℕ) := log 4+SmoothEuler.tiltConstant 1*log (1+1/tau z)

theorem ceilLog {t : ℝ} (tz : 0≤t) : 0<up t ∧ t≤log (up t:ℝ) ∧ log (up t:ℝ)≤t+log 2 := by
  have ep := exp_pos t
  have le : exp t≤(up t:ℝ) := Nat.le_ceil _
  have hp := ep.trans_le le
  have hi := Nat.ceil_lt_add_one ep.le
  have h2 : (up t:ℝ)≤exp t*2 := by change (⌈exp t⌉₊:ℝ)≤_;linarith only [hi,one_le_exp tz]
  refine ⟨Nat.cast_pos.mp hp,(log_exp t).symm.le.trans (log_le_log ep le),?_⟩
  have endB := log_le_log hp h2
  rwa [log_mul ep.ne' (by norm_num),log_exp] at endB

theorem floorLog {t : ℝ} (two : log 2≤t) : 0<down t ∧ t-log 2≤log (down t:ℝ) ∧ log (down t:ℝ)≤t := by
  have ep := exp_pos t
  have eg : (2:ℝ)≤exp t := (log_le_iff_le_exp (by norm_num)).mp two
  have hi : (down t:ℝ)≤exp t := Nat.floor_le ep.le
  have shift := Nat.lt_floor_add_one (exp t)
  have hl : exp t/2≤(down t:ℝ) := by change _≤(⌊exp t⌋₊:ℝ);linarith only [eg,shift]
  have dp := (half_pos ep).trans_le hl
  have lo := log_le_log (half_pos ep) hl
  rw [log_div ep.ne' (by norm_num),log_exp] at lo
  exact ⟨Nat.cast_pos.mp dp,lo,(log_le_log dp hi).trans_eq (log_exp _)⟩

theorem endpoint (h len z s : ℕ) {r : ℝ} (hp : 0<h) (lp : 0<len) (zp : 0<z) (sp : 0<s)
    (width : log 4+r+log z+log s≤log ((len:ℝ)/h)) :
    (s:ℝ)*z*((h:ℝ)/len)≤exp (-r)/4 := by
  have H : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have L : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have Z : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have S : 0<(s:ℝ) := Nat.cast_pos.mpr sp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (mul_pos S Z).ne' (div_pos H L).ne',log_mul S.ne' Z.ne',log_div H.ne' L.ne',
    log_div (exp_pos _).ne' (by norm_num),log_exp,log_div L.ne' H.ne'] at *
  linarith only [width]

theorem actual {L H a ρ G : ℝ} {h len : ℕ} (hp : 0<h) (lp : 0<len) (az : 0≤a) (Hz : 0≤H)
    (ρz : 0≤ρ) (g0 : 0≤G) (largeL : log 2≤L^16) :
    let z := up a
    let Q := log (2*(z:ℝ))
    let v := down (L^16)
    let F := highLog ρ H a z
    let U := up F
    (a+2*G+overhead z)*Q≤L^16-log 2 →
    a+overhead z≤20*H →
    log 4+a+max (2*G) (2*(ρ*H))+log (z:ℝ)+max (L^16) (F+log 2)≤log ((len:ℝ)/h) →
    0<z ∧ 0<v ∧ 0<U ∧ 1/(z:ℝ)≤exp (-a) ∧ (h:ℝ)/len≤exp (-a) ∧
    ∀s : ℕ,∀r : ℝ,(s=v ∧ r=a+2*G) ∨ (s=U ∧ r=a+2*(ρ*H)) →
      r+log 4+SmoothEuler.tiltConstant 1*log (1+1/tau z)≤tau z*log s ∧
      (s:ℝ)*z*((h:ℝ)/len)≤exp (-r)/4 := by
  intro z Q v F U small large width
  obtain ⟨zp,zlo,zhi⟩ := ceilLog az
  obtain ⟨vp,vlo,vhi⟩ := floorLog largeL
  have z1 : (1:ℝ)≤z := by exact_mod_cast zp
  have qp : 0<Q := log_pos (by nlinarith only [z1] : 1<2*(z:ℝ))
  have fz : 0≤F := mul_nonneg (mul_nonneg (by linarith only [ρz]) (by linarith only [Hz,az])) qp.le
  obtain ⟨Up,Ulo,Uhi⟩ := ceilLog fz
  have lp' : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have hp' : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have q : 1/(z:ℝ)≤exp (-a) := by rw [exp_neg,←one_div];exact one_div_le_one_div_of_le (exp_pos _) (Nat.le_ceil _)
  have hlg := log_nonneg z1
  have k := le_max_left (2*G) (2*(ρ*H))
  have j := le_max_left (L^16) (F+log 2)
  have g4 := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  have n0 : 0≤L^16 := by positivity
  have w : a≤log ((len:ℝ)/h) := by linarith only [width,k,j,g0,g4,hlg,n0]
  have hq : (h:ℝ)/len≤exp (-a) := by
    apply (log_le_iff_le_exp (div_pos hp' lp')).mp
    rw [log_div hp'.ne' lp'.ne',log_div lp'.ne' hp'.ne'] at *
    linarith only [w]
  refine ⟨zp,vp,Up,q,hq,?_⟩
  intro s r pair
  have move (s : ℕ) (r : ℝ) (pay : (r+overhead z)*Q≤log s) :
      r+log 4+SmoothEuler.tiltConstant 1*log (1+1/tau z)≤tau z*log s := by
    rw [tau,one_div_mul_eq_div];apply (le_div_iff₀ qp).mpr
    simpa only [overhead,add_assoc,tau,Q] using pay
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨move _ _ (small.trans vlo),endpoint h len z _ hp lp zp vp (by linarith only [width,k,j,vhi])⟩
  · have prod := mul_nonneg (ρz) az
    have lo : a+2*(ρ*H)+overhead z≤(2*ρ+20)*(H+a/8) := by nlinarith only [large,prod,az]
    exact ⟨move _ _ ((mul_le_mul_of_nonneg_right lo qp.le).trans Ulo),endpoint h len z _ hp lp zp Up
      (by linarith only [width,le_max_right (2*G) (2*(ρ*H)),le_max_right (L^16) (F+log 2),Uhi])⟩

end RoundedScoreCutoffs
#print axioms RoundedScoreCutoffs.actual
