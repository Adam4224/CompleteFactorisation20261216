module

public import MainInternalRational
public import TotientLoss

@[expose] public section

/-! Astra 6.2. The two omitted-divisor prices at the actual rounded cutoff,
uniform for every physical main-field height. -/
noncomputable section
namespace OriginalMainOrdinaryTailPrices

open Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open scoped Classical Topology

def cutoff (N : ℕ) : ℕ := ⌈exp (20*H N)⌉₊

theorem prices : ∀ᶠ N : ℕ in atTop,∀(h x len : ℕ) (d : ℝ),0<h →
    (h.size:ℝ)≤8*workScale N → exp (-H N)≤d →
    ((x+len:ℕ):ℝ)≤(len:ℝ)*exp (H N) →
    let A := cutoff N
    let φ := (h.totient:ℝ)/h
    0<A ∧ (A:ℝ)^(-(1/4:ℝ))*exp (3*sqrt (h.size:ℝ))≤φ/16 ∧
    ((x+len:ℕ):ℝ)*((A:ℝ)^(-(1/2:ℝ))*exp (3*sqrt (h.size:ℝ)))≤(len:ℝ)*d*φ/16 := by
  filter_upwards [geometry,lamTop.eventually_ge_atTop 100,scaleTop.eventually_ge_atTop 256] with N geom
    lamBig scaleBig
  intro h x len d hp bits dp width A φ
  let X := rootScale N
  let H₀ := H N
  let W := workScale N
  have Xp : 0<X := (by norm_num : (0:ℝ)<256).trans_le scaleBig
  have lam1 := geom.2.1
  have lamp := zero_lt_one.trans_le lam1
  have Hid : H₀=X*lam N := rfl
  have WId : W=X*H₀ := rfl
  change (h.size:ℝ)≤8*W at bits
  have Hp : 0<H₀ := mul_pos Xp lamp
  have Hx : X≤H₀ := le_mul_of_one_le_right Xp.le lam1
  have cap : (h.size:ℝ)≤(H₀/3)^2 := by
    have z := mul_le_mul_of_nonneg_right (show (72:ℝ)≤lam N by linarith only [lamBig])
      (mul_nonneg Xp.le Hp.le)
    rw [WId] at bits
    have z' : lam N*(X*H₀)=H₀^2 := by
      calc
        _ = H₀*(X*lam N) := by ring
        _ = _ := by rw [←Hid,pow_two]
    nlinarith only [bits,z,z']
  have sqrtPrice : 3*sqrt (h.size:ℝ)≤H₀ := by
    have z := (sqrt_le_left (div_nonneg Hp.le (by norm_num))).mpr cap
    linarith only [z]
  have AN : (exp (20*H₀):ℝ)≤A := Nat.le_ceil _
  have Ap : 0<A := Nat.cast_pos.mp ((exp_pos _).trans_le AN)
  have scale (c : ℝ) (c0 : 0≤c) : (A:ℝ)^(-c)≤exp (-c*(20*H₀)) := by
    have e := rpow_le_rpow_of_nonpos (exp_pos (20*H₀)) AN (neg_nonpos.mpr c0)
    rwa [rpow_def_of_pos (exp_pos (20*H₀)),log_exp,mul_comm] at e
  have θ₁ : (A:ℝ)^(-(1/4:ℝ))*exp (3*sqrt (h.size:ℝ))≤exp (-4*H₀) := by
    refine (mul_le_mul (scale (1/4) (by norm_num)) (exp_le_exp.mpr sqrtPrice) (exp_pos _).le (exp_pos _).le).trans_eq ?_
    rw [←exp_add];congr 1;ring
  have θ₂ : (A:ℝ)^(-(1/2:ℝ))*exp (3*sqrt (h.size:ℝ))≤exp (-9*H₀) := by
    refine (mul_le_mul (scale (1/2) (by norm_num)) (exp_le_exp.mpr sqrtPrice) (exp_pos _).le (exp_pos _).le).trans_eq ?_
    rw [←exp_add];congr 1;ring
  have positive : 0<(h.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have φp : 0<φ := div_pos positive (Nat.cast_pos.mpr hp)
  have t : 1≤φ*(h.size:ℝ) := by
    have q := (div_le_iff₀ positive).mp (TotientLoss.ratio h hp)
    dsimp only [φ]
    rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<h),one_mul]
    nlinarith only [q]
  have work := ShortDescent.workIdentity N (zero_lt_one.trans_le geom.1) lamp
  have WH : H₀≤log (N:ℝ) := by
    have x1 : 1≤X := (by norm_num : (1:ℝ)≤256).trans scaleBig
    have w1 : H₀≤W := le_mul_of_one_le_left Hp.le x1
    have w2 := le_mul_of_one_le_left (Hp.le.trans w1) x1
    exact w1.trans (w2.trans_eq work)
  have HH : log H₀≤lam N := log_le_log Hp WH
  have fee : 16*(h.size:ℝ)≤exp H₀ := by
    have xp : 0<128*H₀^2 := mul_pos (by norm_num) (sq_pos_of_pos Hp)
    have q := mul_le_mul_of_nonneg_right Hx Hp.le
    have h : 16*(h.size:ℝ)≤128*H₀^2 := by rw [WId] at bits;nlinarith only [q,bits]
    apply h.trans
    apply (log_le_log_iff xp (exp_pos _)).mp
    rw [log_mul (by norm_num) (pow_ne_zero _ Hp.ne'),log_pow,log_exp,Nat.cast_ofNat]
    have z := mul_le_mul_of_nonneg_right scaleBig lamp.le
    change 256*lam N≤H₀ at z
    linarith only [HH,z,lam1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)]
  have low : exp (-H₀)≤φ/16 := by
    have φ1 := mul_le_mul_of_nonneg_left fee φp.le
    have r : 16≤φ*exp H₀ := by nlinarith only [t,φ1]
    rw [exp_neg,←one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<16),one_mul]
    exact r
  refine ⟨Ap,θ₁.trans ((exp_le_exp.mpr (by linarith only [Hp])).trans low),?_⟩
  have z := mul_le_mul width θ₂ (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
  have much : exp (H₀)*exp (-9*H₀)≤d*(φ/16) := by
    rw [←exp_add]
    have small : exp (H₀+ -9*H₀)≤exp (-H₀)*exp (-H₀) := by
      rw [←exp_add,exp_le_exp]
      linarith only [Hp]
    exact small.trans (mul_le_mul dp low (exp_pos _).le ((exp_pos _).trans_le dp).le)
  exact z.trans ((by ring : (len:ℝ)*exp H₀*exp (-9*H₀)=(len:ℝ)*(exp H₀*exp (-9*H₀))).le.trans
    ((mul_le_mul_of_nonneg_left much (Nat.cast_nonneg _)).trans_eq (by ring)))

theorem height : ∀ᶠ N : ℕ in atTop,∀e h : ℕ,baseBits N≤e → e≤firstBits N →
    0<h → h≤fieldHeight N*MainInternalRational.internalWidth N e →
    (h.size:ℝ)≤8*workScale N := by
  filter_upwards [mainRanges,FifthChildAlgebra.actualRanges,workTop.eventually_ge_atTop 1]
    with N m r big
  intro e h lo hi hp hV
  have Vh := (MainInternalRational.widthRange lo hi).2.trans r.widthHigh
  have hU := hV.trans (Nat.mul_le_mul_left (fieldHeight N) Vh)
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have M0 : 0<(fieldHeight N:ℝ) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hU;omega))
  have V0 : 0<(parentV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q := log_le_log h0 (Nat.cast_le.mpr hU)
  rw [Nat.cast_mul,log_mul M0.ne' V0.ne'] at q
  linarith only [q,m.2.2.2.1,m.2.2.2.2.2.1,logSize hp,big]
end OriginalMainOrdinaryTailPrices

#print axioms OriginalMainOrdinaryTailPrices.prices

#print axioms OriginalMainOrdinaryTailPrices.height
