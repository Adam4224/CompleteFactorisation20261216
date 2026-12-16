module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The actual integer and real coefficient box in LPP II,
§10, Proposition 2.4(b). -/
noncomputable section
namespace LPPWeilBox
open Polynomial
open scoped Polynomial

def traceEnd (p : ℕ) : ℤ := 2 * ⌊((14 / 27 : ℝ) * Real.sqrt p - 1) / 2⌋ + 1

def middleEnd (p : ℕ) : ℤ := ⌈-(p : ℝ) / 3⌉

def middleStart (p : ℕ) : ℤ := middleEnd p - 2 * p - 1

def InBox (p : ℕ) (a b : ℤ) : Prop :=
  -(traceEnd p) ≤ a ∧ a ≤ traceEnd p ∧ Odd a ∧ middleStart p ≤ b ∧ b ≤ middleEnd p

def weilPolynomial (p : ℕ) (a b : ℤ) : ℤ[X] :=
  (X^2 + C (p : ℤ))^2 - C a * X * (X^2 + C (p : ℤ)) + C b * X^2

def orderValue (p : ℕ) (a b : ℤ) : ℤ := ((p : ℤ)+1)^2 - a * (p+1) + b

def deltaOne (a b : ℤ) : ℤ := a^2 - 4*b

def deltaTwo (p : ℕ) (a b : ℤ) : ℤ := (b + 4*p)^2 - 4*p*a^2

theorem rootScale_ge {p : ℕ} (large : 8100 ≤ p) : (90 : ℝ) ≤ Real.sqrt p := by
  convert Real.sqrt_le_sqrt (show (8100 : ℝ) ≤ p by exact_mod_cast large) using 1
  have h := Real.sq_sqrt (show 0 ≤ (8100 : ℝ) by norm_num)
  have h0 := Real.sqrt_nonneg (8100 : ℝ)
  nlinarith

theorem traceEndBounds (p : ℕ) :
    (14/27 : ℝ)*Real.sqrt p - 2 < (traceEnd p : ℝ) ∧
      (traceEnd p : ℝ) ≤ (14/27 : ℝ)*Real.sqrt p := by
  let x := ((14/27 : ℝ)*Real.sqrt p-1)/2
  have f := Int.floor_le x
  have g := Int.lt_floor_add_one x
  simp only [traceEnd, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  change _ < 2 * (⌊x⌋ : ℝ)+1 ∧ 2*(⌊x⌋ : ℝ)+1 ≤ _
  dsimp only [x] at f g
  constructor <;> linarith only [f,g]

theorem traceEndOdd (p : ℕ) : Odd (traceEnd p) :=
  ⟨_,rfl⟩

theorem middleEndBounds (p : ℕ) :
    -(p : ℝ)/3 ≤ (middleEnd p : ℝ) ∧ (middleEnd p : ℝ) < -(p : ℝ)/3+1 :=
  ⟨Int.le_ceil _,Int.ceil_lt_add_one _⟩

theorem boxReal {p : ℕ} {a b : ℤ} (h : InBox p a b) :
    |(a : ℝ)| ≤ (14/27 : ℝ)*Real.sqrt p ∧
      -(7/3 : ℝ)*p-1 ≤ (b : ℝ) ∧ (b : ℝ) < -(p : ℝ)/3+1 := by
  rcases h with ⟨al,au,_odd,bl,bu⟩
  have al' : -(traceEnd p : ℝ) ≤ (a : ℝ) := by exact_mod_cast al
  have au' : (a : ℝ) ≤ traceEnd p := by exact_mod_cast au
  have bl' : (middleStart p : ℝ) ≤ b := by exact_mod_cast bl
  have bu' : (b : ℝ) ≤ middleEnd p := by exact_mod_cast bu
  simp only [middleStart, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at bl'
  have e := (traceEndBounds p).2
  have m := middleEndBounds p
  exact ⟨abs_le.mpr ⟨by linarith only [al',e],au'.trans e⟩,by linarith only [bl',m.1],
    bu'.trans_lt m.2⟩

private def discr (u v : ℝ) : ℝ := (u-4*v)*((v+4)^2-4*u)
private def umax : ℝ := (14/27)^2
private def vmin : ℝ := -7/3-1/8100
private def vmax : ℝ := -1/3+1/8100

private theorem discrAlongU {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ umax) :
    min (discr 0 v) (discr umax v) ≤ discr u v := by
  have U0 : 0 < umax := by norm_num [umax]
  let t := u/umax
  have t0 : 0 ≤ t := div_nonneg hu0 U0.le
  have t1 : t ≤ 1 := (div_le_one U0).mpr hu
  have interp : t*umax = u := div_mul_cancel₀ _ U0.ne'
  have chord := mul_nonneg (mul_nonneg t0 (sub_nonneg.mpr t1)) (sq_nonneg umax)
  have eq :
      discr u v = (1-t)*discr 0 v + t*discr umax v + 4*(t*(1-t)*umax^2) := by
    rw [← interp]
    unfold discr
    ring
  have lo := mul_le_mul_of_nonneg_left (min_le_left (discr 0 v) (discr umax v))
    (sub_nonneg.mpr t1)
  have hi := mul_le_mul_of_nonneg_left (min_le_right (discr 0 v) (discr umax v)) t0
  rw [eq]
  nlinarith only [lo,hi,chord]

private theorem discrAlongV {u v : ℝ} (hu : u ≤ umax) (hv0 : vmin ≤ v)
    (hv1 : v ≤ vmax) :
    min (discr u vmin) (discr u vmax) ≤ discr u v := by
  let w := vmax-vmin
  have w0 : 0 < w := by norm_num [w,vmax,vmin]
  let t := (v-vmin)/w
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hv0) w0.le
  have t1 : t ≤ 1 := (div_le_one w0).mpr (sub_le_sub_right hv1 _)
  have interp : vmin+t*w = v := by
    rw [show t*w = v-vmin from div_mul_cancel₀ _ w0.ne']
    ring
  have ep : vmin+w = vmax := by dsimp [w]; ring
  have factor0 : 0 ≤ 32-u+4*(3*vmin+(1+t)*w) := by
    have plus := mul_nonneg (by linarith only [t0] : 0 ≤ 1+t) w0.le
    have base : 0 ≤ 32-u+4*(3*vmin) := by
      norm_num [vmin,umax] at hu ⊢
      linarith only [hu]
    convert add_nonneg base (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) plus) using 1
    ring
  have chord := mul_nonneg (mul_nonneg (mul_nonneg t0 (sub_nonneg.mpr t1))
    (sq_nonneg w)) factor0
  have eq :
      discr u v = (1-t)*discr u vmin + t*discr u vmax +
        t*(1-t)*w^2*(32-u+4*(3*vmin+(1+t)*w)) := by
    conv_lhs => rw [← interp]
    conv_rhs => rw [← ep]
    unfold discr
    ring
  have lo := mul_le_mul_of_nonneg_left (min_le_left (discr u vmin) (discr u vmax))
    (sub_nonneg.mpr t1)
  have hi := mul_le_mul_of_nonneg_left (min_le_right (discr u vmin) (discr u vmax)) t0
  rw [eq]
  nlinarith only [lo,hi,chord]

theorem normalizedDiscriminant {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ (14/27)^2)
    (hv0 : -7/3-1/8100 ≤ v) (hv1 : v ≤ -1/3+1/8100) :
    16 ≤ (u-4*v)*((v+4)^2-4*u) := by
  change 16 ≤ discr u v
  have low : 16 ≤ discr 0 v :=
    (le_min (by norm_num [discr,vmin]) (by norm_num [discr,vmax])).trans
      (discrAlongV (by norm_num [umax]) hv0 hv1)
  have high : 16 ≤ discr umax v :=
    (le_min (by norm_num [discr,umax,vmin]) (by norm_num [discr,umax,vmax])).trans
      (discrAlongV le_rfl hv0 hv1)
  exact (le_min low high).trans (discrAlongU hu0 hu)

theorem discriminantProduct {p : ℕ} {a b : ℤ} (large : 8100 ≤ p) (h : InBox p a b) :
    (16 : ℝ)*(p : ℝ)^3 ≤ (deltaOne a b : ℝ) * (deltaTwo p a b : ℝ) := by
  have pbig : (8100 : ℝ) ≤ p := by exact_mod_cast large
  have P : (0 : ℝ) < p := by linarith only [pbig]
  have s2 := Real.sq_sqrt P.le
  obtain ⟨aBd,bLo,bHi⟩ := boxReal h
  have sqBd := mul_le_mul aBd aBd (abs_nonneg (a : ℝ))
    ((abs_nonneg (a : ℝ)).trans aBd)
  have a2 : (a : ℝ)^2 ≤ (14/27)^2*p := by
    rw [← s2, ← mul_pow]
    simpa only [← pow_two, sq_abs] using sqBd
  have u0 : 0 ≤ (a : ℝ)^2/p := div_nonneg (sq_nonneg _) P.le
  have u1 := (div_le_iff₀ P).mpr a2
  have v0 : -7/3-1/8100 ≤ (b : ℝ)/p := by
    refine (le_div_iff₀ P).mpr ?_
    have h1 := mul_le_mul_of_nonneg_right pbig (show (0 : ℝ) ≤ 1/8100 by norm_num)
    linarith only [bLo,h1]
  have v1 : (b : ℝ)/p ≤ -1/3+1/8100 := by
    refine (div_le_iff₀ P).mpr ?_
    have h1 := mul_le_mul_of_nonneg_right pbig (show (0 : ℝ) ≤ 1/8100 by norm_num)
    linarith only [bHi,h1]
  have normal := normalizedDiscriminant u0 u1 v0 v1
  refine (mul_le_mul_of_nonneg_right normal (pow_nonneg P.le 3)).trans_eq ?_
  simp only [deltaOne,deltaTwo,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_natCast]
  field_simp [P.ne']

theorem evalOne (p : ℕ) (a b : ℤ) : (weilPolynomial p a b).eval 1 = orderValue p a b := by
  simp [weilPolynomial,orderValue]
  ring

end LPPWeilBox
#print axioms LPPWeilBox.discriminantProduct
