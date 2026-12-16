module

public import IntegerInputScales

@[expose] public section

/-! Astra 6.2. The full determinant phase and the unit-only phase on
the same physical interval, at one integer input and the two literal
sieve orders. -/
noncomputable section
namespace IntegerPhaseDenominator
open Real Filter RoundedScoreCutoffs IntegerInputScales ScaleUnitSieve
open scoped Topology

def a (N : ℕ) := 8*B N*log (D N)
def z (N : ℕ) := up (a N)
def U (N : ℕ) (ρ : ℝ) := up (highLog ρ (H N) (a N) (z N))
def ko (N : ℕ) (Y : ℝ) := PrintedPhaseOrder.order Y (lam N) (B N) (L N)
def ν (N : ℕ) := ⌈(L N)^2⌉₊
def r (N : ℕ) (ρ : ℝ) := 2*ρ*H N+13*B N*log (D N)

theorem actual (ρ : ℝ) (ρz : 0≤ρ) : ∀ᶠ N : ℕ in atTop,∀(Y u : ℝ) (h m len : ℕ),
    0<h → h≤m → 0<len → 8≤u → u≤D N → TiltedPrimeBand.L u≤L N →
    16*H N≤Y*L N → Y*(L N)^24+H N*(L N)^8≤log ((len:ℝ)/m) →
    let z' := z N;let U' := U N ρ;let k := ko N Y;let κ := r N ρ
    0<z' ∧ 0<U' ∧ 0<tau z' ∧ tau z'≤1/2 ∧ tau z'*log (2*(z':ℝ))≤1 ∧
    (TiltedPrimeBand.L u)^2≤(k:ℝ) ∧ (TiltedPrimeBand.L u)^2≤(ν N:ℝ) ∧
    (1+(z':ℝ))^(k+1)*((h:ℝ)*U'/len)≤1/u ∧ UniformPattern.error z' k h U' len (tau z') 1≤1/2 ∧
    0≤2*(UniformPattern.error z' k m U' len (tau z') 1+(m:ℝ)/len) ∧
    2*(UniformPattern.error z' k m U' len (tau z') 1+(m:ℝ)/len)≤exp (-κ)/2 ∧ (m:ℝ)/len≤exp (-κ) := by
  filter_upwards [IntegerInputScales.schedule ρ] with N sc
  obtain ⟨Dg,Lg,lam1,lam2,B1,Bhi,Hhi,az,ρhi,tilt⟩ := sc
  intro Y u h m len hp hm lp u8 uD ul Ylo mesh z' U' k κ
  have D1 : 1≤D N := by linarith only [Dg]
  have ℒ1 : 1≤L N := by linarith only [Lg]
  have lz := zero_le_one.trans ℒ1
  have Hz := (pow_nonneg lz 16).trans Hhi
  have aa : 0≤a N := mul_nonneg (by linarith only [B1]) (log_nonneg D1)
  have zp := (ceilLog aa).1
  have z1 : (1:ℝ)≤z' := by exact_mod_cast zp
  have Qp : 0<log (2*(z':ℝ)) := log_pos (by linarith only [z1])
  have Upos := (ceilLog (show 0≤highLog ρ (H N) (a N) z' from
    mul_nonneg (mul_nonneg (by linarith only [ρz]) (by linarith only [aa,Hz])) Qp.le)).1
  have up : 0<u := by linarith only [u8]
  have dD := log_nonneg D1
  have ltwo : (1/2:ℝ)≤log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  have d4 : (2:ℝ)^4≤D N := by linarith only [Dg]
  have DL := log_le_log (by positivity) d4
  rw [log_pow] at DL
  norm_num only [Nat.cast_ofNat] at DL
  have al := mul_le_mul_of_nonneg_right B1 dD
  have za := (ceilLog aa).2.1
  have Q2 : 2≤log (2*(z':ℝ)) := by
    rw [log_mul (by norm_num) (zero_lt_one.trans_le z1).ne']
    change 8*B N*log (D N)≤log (z':ℝ) at za
    nlinarith only [za,al,DL,ltwo]
  have mp := hp.trans_le hm
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have frac : (len:ℝ)/m≤(len:ℝ)/h := div_le_div_of_nonneg_left lr.le hr (Nat.cast_le.mpr hm)
  have sw := PrintedPhaseOrder.schedule Y (lam N) (B N) (L N) (D N) (H N) ρ m len mp lp Lg lam1 lam2 B1 Bhi D1 Hhi Ylo az ρz ρhi tilt mesh
  have sh := PrintedPhaseOrder.schedule Y (lam N) (B N) (L N) (D N) (H N) ρ h len hp lp Lg lam1 lam2 B1 Bhi D1 Hhi Ylo az ρz ρhi tilt
    (mesh.trans (log_le_log (div_pos lr mr) frac))
  have uq : 0≤TiltedPrimeBand.L u := log_nonneg (by linarith only [u8] : 1≤8*u)
  have ul2 := pow_le_pow_left₀ uq ul 2
  have hs := (le_self_pow₀ ℒ1 (by decide : 16≠0)).trans Hhi
  have hsl := mul_le_mul_of_nonneg_right hs lz
  have order : (TiltedPrimeBand.L u)^2≤(k:ℝ) := by
    have kl : 4*(H N*L N)≤(k:ℝ) := sw.2.2.2
    nlinarith only [kl,ul2,hsl,mul_nonneg Hz lz]
  have rc : log u≤κ := by
    change _≤2*ρ*H N+13*B N*log (D N)
    nlinarith only [log_le_log up uD,al,mul_nonneg ρz Hz,dD]
  have floor : exp (-κ)≤1/u := by
    rw [exp_neg,←one_div];apply one_div_le_one_div_of_le up
    exact (log_le_iff_le_exp up).mp rc
  have e0 : 0≤UniformPattern.error z' k m U' len (tau z') 1 := by
    have cp : 1≤UniformPattern.cap (tau z') 1 := by
      dsimp only [UniformPattern.cap,tau];rw [one_div_one_div]
      exact Real.one_le_rpow (by linarith only [Qp]) (div_nonneg (exp_pos _).le baselinePos.le)
    have lg := log_nonneg cp
    dsimp only [UniformPattern.error];positivity
  have denB : 2*(UniformPattern.error z' k m U' len (tau z') 1+(m:ℝ)/len)≤exp (-κ)/2 := sw.1
  have fz := (div_pos mr lr).le
  refine ⟨zp,Upos,one_div_pos.mpr Qp,one_div_le_one_div_of_le (by norm_num) Q2,
    (one_div_mul_cancel Qp.ne').le,order,ul2.trans (Nat.le_ceil _),?_,sh.2.2.1,by positivity,denB,?_⟩
  · apply sh.2.1.trans
    exact (div_le_self (exp_pos (-κ)).le (by norm_num : (1:ℝ)≤16)).trans floor
  · linarith only [e0,denB,fz]
end IntegerPhaseDenominator
#print axioms IntegerPhaseDenominator.actual
