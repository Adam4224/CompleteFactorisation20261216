module

public import TiltedPrefix

@[expose] public section

/-! Astra 6.2. Prefix normalization at the physical saddle, derived from
ordinary RH and the exact floor counts. -/
noncomputable section
namespace TiltedPhysicalPrefix
open Real Filter DyadicSaddle SmoothRatios TiltedPrimeBand TiltedLimits TiltedPhysicalDensity
open TiltedLocalCount TiltedIntervalMass TiltedPrefix TiltedUnweight
open scoped Classical Topology

theorem saddleAt (e : ℕ) (wide : 64≤e) {u : ℝ} (ul : 2048≤u) (slow : 256*L u≤u) :
    let y : ℕ := 2^e
    let Y := Real.log y
    let β := saddle e (u*Y)
    u≤Y → 3/4≤β ∧ β≤1 ∧ pressure y β=u*Y := by
  intro y Y β uy
  have up : 0<u := by linarith only [ul]
  have yp : 0<Y := up.trans_le uy
  have scales := (dyadicScales e wide).1
  change Y/32≤Real.log (band e) at scales
  have h : Real.log (8*u)≤ (1-3/4)*Real.log (band e) := by
    change 256*Real.log (8*u)≤u at slow
    linarith only [slow,uy,scales,show 0≤Real.log (8*u) from Real.log_nonneg (by linarith only [ul])]
  have hh := Real.exp_le_exp.mpr h
  rw [Real.exp_log (show 0<8*u by positivity)] at hh
  have cap : 8*(u*Y/Y)≤tilt (band e) (3/4) := by rwa [mul_div_cancel_right₀ _ yp.ne']
  have p := parameter e wide (u*Y) (mul_le_mul_of_nonneg_right ul yp.le) cap
  exact ⟨p.1.1,p.1.2,p.2⟩

theorem shifted (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (β r z : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let t := u*Y-z
      let s := Real.sqrt (curvature y β)
      u≤Y → Y≤u^4 → 1/2≤β → β≤1 → pressure y β=u*Y → |z|≤Y*(L u)^5/2 →
      Real.exp (-(eta u))≤r → r≤1/u →
      |Ψ y (Real.exp t)-target y β s t|≤target y β s t*tolerance u := by
  filter_upwards [TiltedLocalCount.fromRH rh,TiltedLimits.setup] with u localCount setup
  obtain ⟨ul,Ll,_,_,_,_,_,log4,c1,_⟩ := setup
  have up : 0<u := by linarith only [ul]
  have u1 : 1≤u := by linarith only [ul]
  have lp : 1≤L u := by linarith only [Ll]
  intro e β r z wide y Y t s uy yu bp bo sad shift r0 r1
  have Yp := up.trans_le uy
  have bpos : 0<β := by linarith only [bp]
  have cv : 0<curvature y β := (show 0<u*Y^2/128 by positivity).trans_le (steep e wide u β ul bp bo sad).2
  have sp : 0<s := Real.sqrt_pos.mpr cv
  have sv := varianceBound y bp u1 yu (by linarith only [c1]) (Real.sq_sqrt cv.le) sad
  let w := Real.log (1+r)
  let k := ⌈16*Real.log u/w⌉₊
  let J := (k:ℝ)*w
  let l := t-J
  have wp := (widths (by linarith only [ul] : 2≤u) log4 r0 r1).1
  have wu : w≤1/u := (widths (by linarith only [ul] : 2≤u) log4 r0 r1).2.1.trans r1
  have wo := wu.trans ((div_le_iff₀ up).mpr (by simpa using u1) : 1/u≤1)
  have lu := Real.log_nonneg u1
  have cut : 16*Real.log u≤J := (div_le_iff₀ wp).mp (Nat.le_ceil _)
  have high : J≤16*Real.log u+w := by
    have a := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) lu) wp.le)
    have m := mul_le_mul_of_nonneg_right a.le wp.le
    rw [add_mul,div_mul_cancel₀ _ wp.ne',one_mul] at m;exact m
  have cover : J≤Y*(L u)^5/2 := by
    have logle := Real.log_le_sub_one_of_pos up
    have pow := le_trans Ll (by simpa using pow_le_pow_right₀ lp (by decide : 1≤5))
    have room := mul_le_mul_of_nonneg_left pow Yp.le
    linarith only [high,wo,logle,uy,room,Yp]
  have all (j : ℕ) (jk : j<k) :
      let a := t-((j:ℝ)+1)*w
      |count y a (a+w)-reference y β a w s|≤reference y β a w s*error u := by
    have js : (j:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt jk)
    have zz : 0≤((j:ℝ)+1)*w := by positivity
    have reach := (mul_le_mul_of_nonneg_right js wp.le).trans cover
    have dist := (abs_add_le z (((j:ℝ)+1)*w)).trans (add_le_add shift ((abs_of_nonneg zz).le.trans reach))
    have h := localCount e β r (z+((j:ℝ)+1)*w) wide uy yu bp bo sad (by linarith only [dist]) r0 r1
    have id : u*Y-(z+((j:ℝ)+1)*w)=t-((j:ℝ)+1)*w := by dsimp only [t];ring
    rwa [id] at h
  have main := blocks y bpos bo sp wp u1 wu k all
  have low := lowEnd y (t:=t) bp bo sp ul sv cut
  let A := target y β s t
  let B := target y β s l
  have bz : 0≤B := (targetPos y bpos sp l).le
  have ez : 0≤error u+2/u := add_nonneg (errorNonneg up) (by positivity)
  change |(Ψ y (Real.exp t)-Ψ y (Real.exp l))-(A-B)|≤(A-B)*(error u+2/u) at main
  change |Ψ y (Real.exp l)-B|≤A/u at low
  have aa := (abs_add_le ((Ψ y (Real.exp t)-Ψ y (Real.exp l))-(A-B)) (Ψ y (Real.exp l)-B)).trans
    (add_le_add main low)
  have id : ((Ψ y (Real.exp t)-Ψ y (Real.exp l))-(A-B))+(Ψ y (Real.exp l)-B)=Ψ y (Real.exp t)-A := by ring
  rw [id] at aa
  apply aa.trans
  have p := mul_le_mul_of_nonneg_right (sub_le_self A bz) ez
  unfold tolerance;change _≤A*(error u+3/u)
  linarith only [p,show A*(error u+2/u)+A/u=A*(error u+3/u) by ring]


theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (β r : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let t := u*Y
      let s := Real.sqrt (curvature y β)
      u≤Y → Y≤u^4 → 1/2≤β → β≤1 → pressure y β=t →
      Real.exp (-(eta u))≤r → r≤1/u →
      |Ψ y (Real.exp t)-target y β s t|≤target y β s t*tolerance u := by
  filter_upwards [shifted rh,eventually_ge_atTop (2048:ℝ)] with u est big
  intro e β r wide y Y t s uy yu bp bo sad r0 r1
  have yp : 0≤Y := by linarith only [uy,big]
  have lp : 0≤L u := Real.log_nonneg (by linarith only [big] : (1:ℝ)≤8*u)
  have shift : |(0:ℝ)|≤Y*(L u)^5/2 := by rw [abs_zero];exact div_nonneg (mul_nonneg yp (pow_nonneg lp _)) (by norm_num)
  simpa only [sub_zero] using est e β r 0 wide uy yu bp bo sad shift r0 r1

end TiltedPhysicalPrefix
#print axioms TiltedPhysicalPrefix.saddleAt
#print axioms TiltedPhysicalPrefix.fromRH
