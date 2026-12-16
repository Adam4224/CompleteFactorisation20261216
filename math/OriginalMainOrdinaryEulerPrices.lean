module

public import OrdinaryUnitWindowMobius
public import Mathlib.Data.Nat.Size
public import OriginalMainOrdinaryTailPrices

@[expose] public section

/-! Astra 6.2. Uniform finite Euler prices for the ordinary main saddle,
including all prime divisors of the physical row step. -/
noncomputable section
namespace OriginalMainOrdinaryEulerPrices

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open scoped Classical BigOperators Topology

def primeCut (N : ℕ) : ℕ := ⌈(2+log (N:ℝ))^2⌉₊

theorem expLinear {x : ℝ} (x0 : 0≤x) (x1 : x≤1/2) :
    exp x-1≤2*x := by
  have p : 0<1-x := by linarith only [x1]
  have a := log_le_sub_one_of_pos p
  have b : x≤log (1-x)⁻¹ := by rw [log_inv];linarith only [a]
  have v := exp_le_exp.mpr b
  rw [exp_log (inv_pos.mpr p)] at v
  have z : (1-x)⁻¹-1=x/(1-x) := by field_simp [p.ne'] <;> ring
  have t : x/(1-x)≤2*x := (div_le_iff₀ p).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left x1 x0])
  rw [←z] at t
  linarith only [v,t]

theorem prices : ∀ᶠ N : ℕ in atTop,∀(y h : ℕ) (u Y β : ℝ),0<h → h≤N →
    rootScale N/10≤u → u≤3*rootScale N → H N≤2*Y →
    3/4≤β → β≤1 → (1-β)*Y≤32*TiltedPrimeBand.L u →
    let Z := h.primeFactors.filter (fun p => p≤y)
    (∑p∈Z,((p:ℝ)^(-β)-1/(p:ℝ)))≤1/4 ∧
    PhysicalSmoothWindow.precision u*exp (5*(∑p∈Z,(p:ℝ)^(-β)))≤1/4 := by
  let C := PhysicalSmoothWindow.constant*exp 5*(85:ℝ)^30
  obtain ⟨t₁,price₁⟩ := eventually_atTop.mp (TiltedLimits.polylog 100000000 2 (by norm_num : (0:ℝ)<1/2))
  obtain ⟨t₂,price₂⟩ := eventually_atTop.mp (TiltedLimits.polylog (4*C) 42 (by norm_num : (0:ℝ)<1/2))
  filter_upwards [geometry,lamTop.eventually_ge_atTop 3,scaleTop.eventually_ge_atTop
    (10*max 8 (max t₁ t₂)),InputDegreeScale.logTop.eventually_ge_atTop 90000] with N geo lam3 scale wide
  intro y h u Y β hp hN uL uU HY βL β1 βgap Z
  let A := primeCut N
  let x := rootScale N
  let t := log (N:ℝ)
  let ℓ := TiltedPrimeBand.L u
  let l := log (2*(A:ℝ))
  let b := exp ((1-β)*l)-1
  have tp : 0<t := (by norm_num : (0:ℝ)<90000).trans_le wide
  have xp : 0<x := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have x3 : x^3=D N := by
    dsimp only [x,rootScale]
    rw [←rpow_natCast,←rpow_mul (zero_le_one.trans geo.1)]
    norm_num
  have mu : max 8 (max t₁ t₂)≤u := by linarith only [scale,uL]
  have u8 := (le_max_left _ _).trans mu
  have up : 0<u := (by norm_num : (0:ℝ)<8).trans_le u8
  have u1 : 1≤u := (by norm_num : (1:ℝ)≤8).trans u8
  have ℓ1 : 1≤ℓ := (le_log_iff_exp_le (show 0<8*u by positivity)).mpr
    ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ)≤3)).trans (by linarith only [u8]))
  have lowA : t^2≤(A:ℝ) := by
    have q := Nat.le_ceil ((2+t)^2)
    change _≤(A:ℝ) at q
    exact (by nlinarith only [tp] : t^2≤(2+t)^2).trans q
  have Ap : 0<A := Nat.cast_pos.mp ((sq_pos_of_pos tp).trans_le lowA)
  have hiA : (A:ℝ)≤5*t^2 := by
    have ceil := Nat.ceil_lt_add_one (sq_nonneg (2+t))
    change (A:ℝ)<(2+t)^2+1 at ceil
    have t2 : 2≤t := (by norm_num : (2:ℝ)≤90000).trans wide
    nlinarith only [ceil,t2,sq_nonneg (t-2)]
  have l0 : 0≤l := log_nonneg (by
    have p : (1:ℝ)≤A := Nat.one_le_cast.mpr Ap
    linarith only [p])
  have logLam : l≤6*lam N := by
    have z := log_le_log (mul_pos (by norm_num) (Nat.cast_pos.mpr Ap : (0:ℝ)<A))
      (mul_le_mul_of_nonneg_left hiA (by norm_num : (0:ℝ)≤2))
    rw [show 2*(5*t^2)=10*t^2 by ring,log_mul (by norm_num) (pow_ne_zero _ tp.ne'),log_pow,Nat.cast_ofNat] at z
    change l≤log 10+2*lam N at z
    linarith only [z,lam3,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have lx : log x≤2*ℓ := by
    have z := log_le_log xp (show x≤10*u by dsimp only [x];linarith only [uL])
    rw [show 10*u=(5/4:ℝ)*(8*u) by ring,log_mul (by norm_num) (by positivity : (8*u)≠0)] at z
    change log x≤log (5/4)+ℓ at z
    linarith only [z,ℓ1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]
  have lN : L N≤7*ℓ := by
    change log (2*D N)≤7*ℓ
    rw [←x3,log_mul (by norm_num) (pow_ne_zero _ xp.ne'),log_pow,Nat.cast_ofNat]
    linarith only [lx,ℓ1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lℓ : 1+l≤85*ℓ := by linarith only [logLam,geo.2.2.1,lN,ℓ1]
  change (1-β)*Y≤32*ℓ at βgap
  have g0 : 0≤1-β := sub_nonneg.mpr β1
  have gH : (1-β)*H N≤64*ℓ := by
    have z := mul_le_mul_of_nonneg_left HY g0
    linarith only [z,βgap]
  have z0 : 0≤(1-β)*l := mul_nonneg g0 l0
  have zU : (1-β)*l≤1152*ℓ/u := by
    have p := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logLam g0) xp.le
    have eq : x*((1-β)*(6*lam N))=6*((1-β)*H N) := by change _=6*((1-β)*(x*lam N));ring
    rw [eq] at p
    apply (le_div_iff₀ up).mpr
    have q := mul_le_mul_of_nonneg_left (show u≤3*x from uU) z0
    nlinarith only [q,p,gH]
  have a := price₁ u ((le_max_left t₁ t₂).trans ((le_max_right _ _).trans mu))
  have below : u^(1/2:ℝ)≤u :=
    (rpow_le_rpow_of_exponent_le u1 (show (1/2:ℝ)≤1 by norm_num)).trans_eq (rpow_one u)
  have zsmall : (1-β)*l≤1/2 := by
    have k : 1152*ℓ≤100000000*ℓ^2/1000 := by nlinarith only [ℓ1,sq_nonneg (ℓ-1)]
    apply zU.trans
    apply (div_le_iff₀ up).mpr
    nlinarith only [a,k,below]
  have logfee : log (1+l)≤85*ℓ := by
    have p := log_le_sub_one_of_pos (show 0<1+l by linarith only [l0])
    linarith only [p,lℓ]
  have log0 : 0≤log (1+l) := log_nonneg (by linarith only [l0])
  have e3 : exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have dev : b*(exp 1*log (1+l))≤1/100 := by
    have first : b≤2*((1-β)*l) := expLinear z0 zsmall
    have k := mul_le_mul first (mul_le_mul e3 logfee log0 (by norm_num)) (mul_nonneg (exp_pos _).le log0)
      (mul_nonneg (by norm_num) z0)
    have second := mul_le_mul_of_nonneg_right zU (show 0≤2*(3*(85*ℓ)) by positivity)
    have z : (100000000*ℓ^2)/u≤1 := (div_le_one up).mpr (a.trans below)
    have id : (1152*ℓ/u)*(2*(3*(85*ℓ)))=(587520*ℓ^2)/u := by ring
    rw [id] at second
    have r : (587520:ℝ)*ℓ^2/u≤(100000000*ℓ^2/u)/100 := by
      have p := mul_le_mul_of_nonneg_right (by norm_num : (587520:ℝ)≤100000000/100) (sq_nonneg ℓ)
      exact (div_le_div_of_nonneg_right p up.le).trans_eq (by ring)
    calc
      _ ≤ _ := k
      _ = ((1-β)*l)*(2*(3*(85*ℓ))) := by ring
      _ ≤ _ := second
      _ ≤ _ := r
      _ ≤ 1/100 := div_le_div_of_nonneg_right z (by norm_num)
  have high : (h.size:ℝ)*(A:ℝ)^(-β)≤1/100 := by
    have Np : 0<N := hp.trans_le hN
    have q := (Nat.cast_le.mpr (Nat.size_le_size hN) : (h.size:ℝ)≤N.size).trans (logSize Np)
    have b3 : (h.size:ℝ)≤3*t := by linarith only [q,wide]
    have a1 : (1:ℝ)≤A := Nat.one_le_cast.mpr Ap
    have p := (rpow_le_rpow_of_exponent_le a1 (by linarith only [βL] : -β≤ -(3/4:ℝ))).trans
      (rpow_le_rpow_of_nonpos (sq_pos_of_pos tp) lowA (by norm_num : -(3/4:ℝ)≤0))
    have sq : (t^2)^(-(3/4:ℝ))=t^(-(3/2:ℝ)) := by
      rw [←rpow_natCast,←rpow_mul tp.le]
      norm_num
    rw [sq] at p
    have z := mul_le_mul b3 p (rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by norm_num) tp.le)
    have id : 3*t*t^(-(3/2:ℝ))=3*(t^(-(1/2:ℝ))) := by
      rw [mul_assoc]
      nth_rw 1 [←rpow_one t]
      rw [←rpow_add tp]
      norm_num
    rw [id,OrdinaryUnitWindowMobius.halfPower tp,mul_one_div] at z
    apply z.trans
    apply (div_le_iff₀ (sqrt_pos.mpr tp)).mpr
    have q : (300:ℝ)≤sqrt t := (le_sqrt (by norm_num) tp.le).mpr (by norm_num;exact wide)
    linarith only [q]
  have Lp : 0≤ℓ := zero_le_one.trans ℓ1
  have small := OrdinaryUnitWindowMobius.tiltDeviation y h A hp Ap (by linarith only [βL]) β1
  refine ⟨small.trans (by change b*(exp 1*log (1+l))+(h.size:ℝ)*(A:ℝ)^(-β)≤1/4;linarith only [dev,high]),?_⟩
  have exp2 : exp ((1-β)*l)≤2 := by
    have z := expLinear z0 zsmall
    linarith only [z,zsmall]
  have P := OrdinaryUnitWindowMobius.sumTilt y h A hp Ap (by linarith only [βL]) β1
  change (∑p∈Z,(p:ℝ)^(-β))≤exp ((1-β)*l)*(exp 1*log (1+l))+(h.size:ℝ)*(A:ℝ)^(-β) at P
  have P' : (∑p∈Z,(p:ℝ)^(-β))≤6*log (1+l)+1 := by
    have z := mul_le_mul exp2 (mul_le_mul_of_nonneg_right e3 log0)
      (mul_nonneg (exp_pos _).le log0) (by norm_num : (0:ℝ)≤2)
    nlinarith only [P,z,high]
  have expP : exp (5*(∑p∈Z,(p:ℝ)^(-β)))≤exp 5*(85*ℓ)^30 := by
    have q := exp_le_exp.mpr (show 5*(∑p∈Z,(p:ℝ)^(-β))≤5+30*log (1+l) by linarith only [P'])
    rw [exp_add,mul_comm 30,←rpow_def_of_pos (show 0<1+l by linarith only [l0]),
      show (30:ℝ)=((30:ℕ):ℝ) by norm_num,rpow_natCast] at q
    exact q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [l0]) lℓ _) (exp_pos _).le)
  have cu := TiltedMoments.constantNonneg 3
  have C0 : 0≤PhysicalSmoothWindow.constant := by
    unfold PhysicalSmoothWindow.constant TiltedCentralScale.errorConst TiltedCentralScale.k4 TiltedCentralScale.k3
    positivity
  have pr0 : 0≤PhysicalSmoothWindow.precision u := div_nonneg (mul_nonneg C0 (pow_nonneg Lp _)) up.le
  have price := price₂ u ((le_max_right t₁ t₂).trans ((le_max_right _ _).trans mu))
  have price' : 4*C*ℓ^42≤u := price.trans below
  apply (mul_le_mul_of_nonneg_left expP pr0).trans
  change (PhysicalSmoothWindow.constant*ℓ^12/u)*(exp 5*(85*ℓ)^30)≤1/4
  have eq : (PhysicalSmoothWindow.constant*ℓ^12/u)*(exp 5*(85*ℓ)^30)=C*ℓ^42/u := by dsimp only [C];ring
  rw [eq,div_le_iff₀ up]
  nlinarith only [price']

end OriginalMainOrdinaryEulerPrices

#print axioms OriginalMainOrdinaryEulerPrices.prices
