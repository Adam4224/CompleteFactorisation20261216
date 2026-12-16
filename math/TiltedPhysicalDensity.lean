module

public import TiltedLimits
public import TiltedTailBudget

@[expose] public section

/-! Astra 6.2. The relative local density at the physical saddle from
ordinary RH. The estimates are uniform over widths, shifts and dyadic cutoffs. -/
noncomputable section
namespace TiltedPhysicalDensity
open Real Filter DyadicSaddle TiltedPrimeBand TiltedLimits TiltedEuler TiltedMoments TiltedFourier
open scoped Classical Topology

def scale (s : ℝ) := 1/(Real.sqrt (2*Real.pi)*s)
def budget (u : ℝ) := (TiltedCentralScale.errorConst+42)*(L u)^12/u

theorem varianceBound (y : ℕ) {β u s : ℝ} (bp : 1/2≤β) (up : 1≤u)
    (Yle : Real.log y≤u^4) (cut : constant 1≤u) (var : s^2=curvature y β)
    (sad : pressure y β=u*Real.log y) : s≤u^5 := by
  have u0 : 0<u := zero_lt_one.trans_le up
  have bpos : 0<β := by linarith only [bp]
  have b := cumulantBound y 1 bp
  rw [(sumMoments y bpos).2,sad,pow_one,←var] at b
  let Y := Real.log y
  have yz : 0≤Y := Real.log_natCast_nonneg _
  have b' : s^2≤constant 1*(u*Y^2) := by change s^2≤constant 1*Y*(u*Y) at b;linarith only [b,show constant 1*Y*(u*Y)=constant 1*(u*Y^2) by ring]
  have low := b'.trans (mul_le_mul_of_nonneg_right cut (mul_nonneg u0.le (sq_nonneg Y)))
  have upto := pow_le_pow_left₀ yz Yle 2
  have top := mul_le_mul_of_nonneg_left upto (sq_nonneg u)
  by_contra! bad
  have larger := mul_self_lt_mul_self (pow_nonneg u0.le 5) bad
  nlinarith only [larger,top,low]

theorem rescale {s u L E g : ℝ} (sp : 0<s) (up : 0<u) (lp : 1≤L)
    (eq : E=TiltedCentralScale.errorConst*L^12/u)
    (est : |2*Real.pi*g-Real.sqrt (Real.pi/(s^2/2))|≤Real.sqrt (Real.pi/(s^2/2))*(E+42/u)) :
    |g-scale s|≤scale s*((TiltedCentralScale.errorConst+42)*L^12/u) := by
  have κ : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have sq := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
  have ref : 2*Real.pi*scale s=Real.sqrt (2*Real.pi)/s := by
    let k := Real.sqrt (2*Real.pi)
    change 2*Real.pi*(1/(k*s))=k/s
    calc
      _ = k^2*(1/(k*s)) := by rw [show k^2=2*Real.pi from sq]
      _ = _ := by field_simp [show k≠0 from κ.ne',sp.ne'] <;> ring
  rw [TiltedTailBudget.prefactor sp,←ref,←mul_sub,abs_mul,abs_of_pos (show 0<2*Real.pi by positivity)] at est
  have first := (le_of_mul_le_mul_left (est.trans_eq (mul_assoc _ _ _)) (by positivity : 0<2*Real.pi))
  have grow := one_le_pow₀ (n := 12) lp
  have cost := mul_le_mul_of_nonneg_right grow (show 0≤42/u by positivity)
  apply first.trans
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (mul_nonneg κ.le sp.le))
  rw [eq];linarith only [cost,show (TiltedCentralScale.errorConst+42)*L^12/u=
    TiltedCentralScale.errorConst*L^12/u+42/u*L^12 by ring]

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (β z h : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let s := Real.sqrt (curvature y β)
      u≤Y → Y≤u^4 → 1/2≤β → β≤1 → pressure y β=u*Y →
      |z|≤Y*(L u)^5+2 → Real.exp (-2*eta u)≤h → h≤1 →
      |density y β (h^2/2) (u*Y-z)-scale s|≤scale s*budget u := by
  filter_upwards [TiltedLimits.setup,TiltedPhysicalBand.fromRH rh] with u setup band
  obtain ⟨ul,Ll,sm4,ms,hscale,a32,log7,_,c1,smallL⟩ := setup
  have up : 0<u := by linarith only [ul]
  have u1 : 1≤u := by linarith only [ul]
  have l1 : 1≤L u := by linarith only [Ll]
  have lp := zero_lt_one.trans_le l1
  intro e β z h wide y Y s uy yu bp bo sad shift hlow ho
  have hp : 0<h := (Real.exp_pos _).trans_le hlow
  have yp : 0<Y := up.trans_le uy
  have bpos : 0<β := by linarith only [bp]
  have aa := steep e wide u β ul bp bo sad
  have lower := aa.2
  change u*Y^2/128≤curvature y β at lower
  have cv : 0<curvature y β := (show 0<u*Y^2/128 by positivity).trans_le lower
  have sp : 0<s := Real.sqrt_pos.mpr cv
  have var : s^2=curvature y β := Real.sq_sqrt cv.le
  have sv : s≤u^5 := varianceBound y bp u1 yu (by linarith only [c1]) var sad
  have bound : u*s≤Real.exp (alpha u) := by
    have su := mul_le_mul_of_nonneg_left sv up.le
    have logpos := Real.log_nonneg u1
    have top := Real.exp_le_exp.mpr (by linarith only [logpos,log7] : (6:ℝ)*Real.log u≤alpha u)
    rw [show (6:ℝ)*Real.log u=(6:ℕ)*Real.log u by norm_num,Real.exp_nat_mul,Real.exp_log up] at top
    exact su.trans ((by ring : u*u^5=u^6).le.trans top)
  let A := s^2/2
  let c := s^2/(8*Real.pi^2)
  let W := L u/s
  let V := 1/Y
  let T := Real.exp (alpha u)
  let E := TiltedCentralScale.errorConst*(L u)^12/u
  let M := Real.exp (-u/(8589934592*(L u)^3))
  have cc : 0≤TiltedCentralScale.errorConst := by
    dsimp only [TiltedCentralScale.errorConst,TiltedCentralScale.k4];have := constantNonneg 3;positivity
  have wv : W≤V := by
    rw [←var] at lower
    have sq12 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤12) lp.le) smallL 2
    rw [Real.sq_sqrt up.le] at sq12
    have mult := mul_le_mul_of_nonneg_right sq12 (sq_nonneg Y)
    have small : L u*Y≤s := by
      by_contra! bad
      have larger := mul_self_lt_mul_self sp.le bad
      nlinarith only [larger,lower,mult,sq_nonneg s]
    exact (div_le_div_iff₀ sp yp).mpr (by simpa only [one_mul] using small)
  have vt : V≤T := by
    apply (one_div_le_one_div_of_le zero_lt_one (u1.trans uy)).trans
    simpa only [div_one] using Real.one_le_exp (by linarith only [a32] : 0≤alpha u)
  have tv : T≤Real.exp Y := Real.exp_le_exp.mpr ((by
    dsimp only [alpha];simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le u1 (by norm_num : (3/4:ℝ)≤1) : alpha u≤u).trans uy)
  have mid : M≤Real.exp (-2*alpha u) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_mul,neg_le_neg_iff,le_div_iff₀ (by positivity : 0<8589934592*(L u)^3)]
    dsimp only [midK] at ms;linarith only [ms,show 2*alpha u*(8589934592*(L u)^3)=2*8589934592*(L u)^3*alpha u by ring]
  have H := TiltedIntegral.assembled y bpos hp (u*Y) z
    (show 0<A by dsimp only [A];positivity) (show 0<c by dsimp only [c];positivity)
    (show 0≤W by dsimp only [W];positivity) wv vt (show 0≤E by dsimp only [E];positivity) (Real.exp_pos _).le
    (fun v vW => by
      have h₀ := TiltedCentralScale.centre y bp up (u1.trans uy) l1 sp var (lower.trans_eq var.symm) sad shift hp.le ho vW sm4
      rw [mul_comm E]
      simpa only [A,E,damping,show ∀v : ℝ,-(s^2/2)*v^2= -(s^2)*v^2/2 from fun v => by ring] using h₀)
    (fun v _ vV => by
      have range : |v| * Y≤Real.pi := ((le_div_iff₀ yp).mp vV).trans (by linarith only [Real.pi_gt_three])
      have inner := TiltedFrequencies.small y bp range
      rw [←var] at inner
      apply inner.trans_eq
      change Real.exp (-(v^2*s^2)/(8*Real.pi^2))=Real.exp (-(s^2/(8*Real.pi^2))*v^2)
      congr 1;ring)
    (fun v vV vT => band e β v wide uy bp bo sad ((div_le_iff₀ yp).mp vV.le) (vT.trans tv))
  let logL : Real.log u≤L u := by rw [L,Real.log_mul (by norm_num) up.ne'];linarith only [Real.log_nonneg (by norm_num : (1:ℝ)≤8)]
  have hfit : Real.exp (-(alpha u)/4)≤h := (Real.exp_le_exp.mpr (by linarith only [hscale] : -(alpha u)/4≤ -2*eta u)).trans hlow
  exact rescale sp up l1 rfl (H.trans (TiltedTailBudget.total up sp hp Ll logL a32 bound hfit mid))

end TiltedPhysicalDensity
#print axioms TiltedPhysicalDensity.fromRH
