module

public import TiltedCentre
public import TiltedPhysicalBand

@[expose] public section

/-! Astra 6.2. Uniform central error with moving saddle, shift and Gaussian
width. The cubic imaginary term is squared before integrating. -/
noncomputable section
namespace TiltedCentralScale
open Real TiltedMoments TiltedCentre TiltedEuler DyadicSaddle
open scoped Classical BigOperators

def k3 := 36+12^3*constant 2
def k4 := 12^4*constant 3
def errorConst := 2*k4+k3^2+144

theorem cumulantNonneg (y k : ℕ) (β : ℝ) : 0≤cumulant y k β := by
  apply Finset.sum_nonneg;intro p _
  apply mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)
  apply tsum_nonneg;intro j
  exact mul_nonneg (div_nonneg (pow_nonneg (Real.exp_pos _).le _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem scaledBound (y k : ℕ) {β u B v : ℝ} (bp : 1/2≤β) (up : 0<u)
    (sad : pressure y β=u*Real.log y) (wave : Real.log y*|v|≤B) :
    cumulant y k β*|v|^(k+1)≤constant k*u*B^(k+1) := by
  have cp := constantNonneg k
  have hp := cumulantBound y k bp
  rw [sad] at hp
  have p := mul_le_mul_of_nonneg_right hp (pow_nonneg (abs_nonneg v) (k+1))
  have pw := pow_le_pow_left₀ (mul_nonneg (Real.log_natCast_nonneg _) (abs_nonneg v)) wave (k+1)
  apply p.trans
  have endp := mul_le_mul_of_nonneg_left pw (mul_nonneg cp up.le)
  rw [mul_pow,pow_succ (Real.log y)] at endp
  convert endp using 1;ring

theorem centre (y : ℕ) {β u L σ z h v : ℝ} (bp : 1/2≤β) (up : 0<u) (yl : 1≤Real.log y)
    (lp : 1≤L) (sp : 0<σ) (var : σ^2=curvature y β) (steep : u*(Real.log y)^2/128≤σ^2)
    (sad : pressure y β=u*Real.log y) (shift : |z|≤Real.log y*L^5+2) (hz : 0≤h) (ho : h≤1)
    (zone : |v|≤L/σ) (small : k4*L^4≤u) :
    |integrand y β (u*Real.log y) z h v-Real.exp (-(σ^2)*v^2/2)|≤
      Real.exp (-(σ^2)*v^2/2)*(errorConst*L^12/u) := by
  let Y := Real.log y
  let s := Real.sqrt u
  let B := 12*L/s
  have sz : 0<s := Real.sqrt_pos.mpr up
  have s2 : s^2=u := Real.sq_sqrt up.le
  have k4z : 0≤k4 := by dsimp only [k4];have := constantNonneg 3;positivity
  have sl : s*Y≤12*σ := by
    have squares : (s*Y)^2≤(12*σ)^2 := by
      rw [mul_pow s Y,s2];change u*Y^2/128≤σ^2 at steep
      nlinarith only [steep,sq_nonneg σ]
    by_contra! bad
    nlinarith only [squares,mul_self_lt_mul_self (show 0≤12*σ by positivity) bad]
  have w : Y*|v|≤B := by
    apply (le_div_iff₀ sz).mpr
    have am := (le_div_iff₀ sp).mp zone
    nlinarith only [mul_le_mul_of_nonneg_right sl (abs_nonneg v),am]
  have p3 := scaledBound y 2 bp up sad w
  have p4 := scaledBound y 3 bp up sad w
  have eq3 : constant 2*u*B^3=(12^3*constant 2)*L^3/s := by
    rw [←s2];dsimp only [B];field_simp [sz.ne'] <;> ring
  have eq4 : constant 3*u*B^4=k4*L^4/u := by
    rw [←s2];dsimp only [B,k4];field_simp [sz.ne'] <;> ring
  change cumulant y 2 β*|v|^3≤_ at p3
  change cumulant y 3 β*|v|^4≤_ at p4
  rw [eq3] at p3;rw [eq4] at p4
  have ltiny : cumulant y 3 β*|v|^4/24≤1 := by
    have h1 := (div_le_iff₀ up).mpr (by simpa using small : k4*L^4≤1*u)
    linarith only [p4,h1]
  have zsize : |z|≤3*Y*L^5 := by
    have one : 1≤Y*L^5 := one_le_mul_of_one_le_of_one_le yl (one_le_pow₀ (n := 5) lp)
    linarith only [shift,one]
  have zv : |z*v|≤36*L^6/s := by
    rw [abs_mul];have p := mul_le_mul_of_nonneg_right zsize (abs_nonneg v)
    have cmp := mul_le_mul_of_nonneg_left w (show 0≤3*L^5 by positivity)
    apply p.trans
    calc
      _ = (3*L^5)*(Y*|v|) := by ring
      _ ≤ 3*L^5*B := cmp
      _ = _ := by dsimp only [B];ring
  have pow36 : L^3≤L^6 := pow_le_pow_right₀ lp (by decide : 3≤6)
  have p3' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pow36 (show 0≤12^3*constant 2 by have := constantNonneg 2;positivity)) sz.le
  have theta : |z*v-cumulant y 2 β*v^3/6|≤ k3*L^6/s := by
    have triangle := abs_sub (z*v) (cumulant y 2 β*v^3/6)
    rw [abs_div,abs_mul (cumulant y 2 β) (v^3),abs_of_nonneg (cumulantNonneg _ _ _),abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)] at triangle
    have non := mul_nonneg (cumulantNonneg y 2 β) (pow_nonneg (abs_nonneg v) 3)
    apply (triangle.trans (add_le_add zv ((div_le_self non (by norm_num)).trans (p3.trans p3')))).trans_eq
    dsimp only [k3];ring
  have p2 := pow_le_pow_left₀ (abs_nonneg _) theta 2
  rw [sq_abs,div_pow,mul_pow,s2] at p2
  have vsmall : |v|≤12*L/s := (le_mul_of_one_le_left (abs_nonneg v) yl).trans w
  have hv := (mul_le_mul_of_nonneg_right ho (abs_nonneg v)).trans_eq (one_mul _)
  have hs : |h*v|≤12*L/s := by rw [abs_mul,abs_of_nonneg hz];exact hv.trans vsmall
  have hp := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,div_pow,mul_pow (12:ℝ) L,s2] at hp
  have p12 : L^4≤L^12 := pow_le_pow_right₀ lp (by decide : 4≤12)
  have p212 : L^2≤L^12 := pow_le_pow_right₀ lp (by decide : 2≤12)
  have pp4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p12 k4z) up.le
  have pp2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p212 (by norm_num : (0:ℝ)≤144)) up.le
  have kernel := TiltedCentre.point y (show 0<β by linarith only [bp]) z h v ltiny
  rw [sad,←var] at kernel
  apply kernel.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [←pow_mul L 6 2] at p2
  norm_num1 at p2 hp
  have fourth : cumulant y 3 β*|v|^4/24≤k4*L^12/u :=
    (div_le_self (mul_nonneg (cumulantNonneg y 3 β) (pow_nonneg (abs_nonneg _) _)) (by norm_num)).trans (p4.trans pp4)
  have third := (div_le_self (sq_nonneg (z*v-cumulant y 2 β*v^3/6)) (by norm_num : (1:ℝ)≤2)).trans p2
  have noise := (div_le_self (sq_nonneg (h*v)) (by norm_num : (1:ℝ)≤2)).trans (hp.trans pp2)
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left fourth (by norm_num : (0:ℝ)≤2)) third) noise).trans_eq
  unfold errorConst;ring

end TiltedCentralScale
#print axioms TiltedCentralScale.centre
