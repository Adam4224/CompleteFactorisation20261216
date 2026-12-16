module

public import NativePrimeCharacterBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Astra 6.2. A fixed rational ceiling on the analytic price certifies a
literal natural cap in the exact Euler--Jacobi program. -/
noncomputable section
namespace NativePrimeTwistConstant

open Real Finset CharacterPhases EulerCutoff MangoldtStrip MangoldtPerron EulerPrimeShells PerronKernel
open scoped Classical BigOperators
set_option maxHeartbeats 1500000

def k : ℝ := (4*(8:ℝ)^(2*d))*(2/d)
def E : ℝ := k*(DiscStripSource.scale*growthConst)
def A : ℝ := 2*E
def K : ℝ := E*size 1 0
def J : ℝ := 1/(SmoothFromMangoldt.theta^2*Real.log 2)

theorem scalar (n : ℕ) (np : 0<n) :
    ((n+1:ℕ):ℝ)^(left+2*d)≤2*NativePrimeCharacterBound.tauBound n := by
  have nx : (1:ℝ)≤n := by exact_mod_cast np
  have a : ((n+1:ℕ):ℝ)≤2*(n:ℝ) := by push_cast;linarith only [nx]
  have b := Real.rpow_le_rpow (Nat.cast_nonneg (n+1)) a
    (by norm_num [left,d,SmoothPrefixTransfer.eta] : 0≤left+2*d)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)] at b
  have c := Real.rpow_le_rpow_of_exponent_le nx
    (by norm_num [left,d,SmoothPrefixTransfer.eta] : left+2*d≤(3/5:ℝ))
  have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (by norm_num [left,d,SmoothPrefixTransfer.eta] : left+2*d≤1)
  rw [Real.rpow_one] at e
  exact b.trans (mul_le_mul e c (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (by norm_num))

theorem coefficient_complete (rh : CharacterAbel.GRH)
    {m n : ℕ} (mp : 0<m) (np : 0<n) (χ : Character m) (non : χ≠1) (prim : DirichletCharacter.IsPrimitive χ) :
    ‖mangoldtPrefix χ 0 n‖ ≤ A*size m 0*NativePrimeCharacterBound.tauBound n := by
  have discs := ArithmeticStripSource.characters rh mp χ non prim
  let F := CharacterAbel.continued χ
  let c := DiscStripSource.scale
  let W := c*(growthConst*size m 0)
  have Wz : 0≤W := mul_nonneg DiscStripSource.scaleNonneg
    (mul_nonneg growthPos (zero_le_one.trans (sizeOne mp _)))
  have h := shiftedPrefix χ 0 np (G:=DiscStripSource.negativeLogDer F) Wz
    (fun s hs => (DiscStripSource.bounds mp discs s hs).1)
    (fun v => by
      rw [show point 0 v=PerronRamp.slope 2 v by simp [point]]
      exact CharacterAbel.logAtRight mp χ (by rw [PerronRamp.slopeRe];norm_num))
    (fun x hx v => by
      have b := (DiscStripSource.bounds mp discs (PerronRamp.slope x v)
        (by rwa [PerronRamp.slopeRe])).2
      have b' : Real.log ((m:ℝ)*(2+|(PerronRamp.slope x v).im|))≤
          growthConst*size m 0*(weight v)^d := by
        simpa only [PerronRamp.slope,Complex.add_im,Complex.ofReal_im,zero_add,zero_mul,add_zero,
          Complex.mul_im,Complex.I_im,Complex.ofReal_re,mul_one,Complex.I_re] using logShift mp 0 v
      exact b.trans ((mul_le_mul_of_nonneg_left b' DiscStripSource.scaleNonneg).trans_eq
        (mul_assoc _ _ _).symm))
  have kp : 0≤k := by unfold k; have hd := dpos; positivity
  change _≤k*W*((n+1:ℕ):ℝ)^(left+2*d) at h
  exact h.trans ((mul_le_mul_of_nonneg_left (scalar n np) (mul_nonneg kp Wz)).trans_eq
    (by dsimp only [A,E,W,c];ring))

theorem budgets :
    0≤J ∧ 0≤K ∧ 0≤A ∧ 2*K+J+3+A≤(10:ℝ)^20 := by
  have kp : 0≤k := by unfold k; have hd := dpos; positivity
  have ez : 0≤E := mul_nonneg kp (mul_nonneg DiscStripSource.scaleNonneg growthPos)
  have kz : 0≤K := mul_nonneg ez (zero_le_one.trans (sizeOne (m:=1) (by norm_num) 0))
  have az : 0≤A := by dsimp only [A]; positivity
  have jz : 0≤J := by dsimp only [J]; positivity
  refine ⟨jz,kz,az,?_⟩
  have kmax : k≤65536 := by
    have q := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8)
      (by norm_num [d,SmoothPrefixTransfer.eta] : 2*d≤1)
    rw [Real.rpow_one] at q
    unfold k
    norm_num [d,SmoothPrefixTransfer.eta] at *
    linarith only [q]
  have cm : DiscStripSource.scale≤(504000000:ℝ) := by
    norm_num [DiscStripSource.scale,d,SmoothPrefixTransfer.eta]
  have gm : growthConst≤1032 := by
    have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    unfold growthConst
    norm_num [d,SmoothPrefixTransfer.eta] at *
    linarith only [l]
  have lm : size 1 0≤3 := by
    simp only [size,Nat.cast_one,abs_zero,add_zero,one_mul]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have jmax : J≤524288 := by
    have ll : (1/2:ℝ)≤Real.log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    unfold J
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos (by norm_num [SmoothFromMangoldt.theta,SmoothPrefixTransfer.eta])) (Real.log_pos (by norm_num)))).mpr
    norm_num [SmoothFromMangoldt.theta,SmoothPrefixTransfer.eta]
    linarith only [ll]
  have em : E≤(65536:ℝ)*(504000000*1032) := by
    exact mul_le_mul kmax (mul_le_mul cm gm growthPos (by norm_num))
      (mul_nonneg DiscStripSource.scaleNonneg growthPos) (by norm_num)
  have km : K≤((65536:ℝ)*(504000000*1032))*3 :=
    mul_le_mul em lm (zero_le_one.trans (sizeOne (m:=1) (by norm_num) 0)) (by norm_num)
  have am : A≤2*((65536:ℝ)*(504000000*1032)) := mul_le_mul_of_nonneg_left em (by norm_num)
  linarith only [jmax,km,am]

end NativePrimeTwistConstant
