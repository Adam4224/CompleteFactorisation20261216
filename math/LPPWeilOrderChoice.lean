module

public import LPPWeilBox
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Astra 6.2. The exact order index and complex Weil roots of the
integer box in LPP II, §10. -/
noncomputable section
namespace LPPWeilOrderChoice
open LPPWeilBox Polynomial
open scoped Polynomial

def orderMin (p : ℕ) : ℤ := orderValue p (traceEnd p) (middleStart p)

def orderMax (p : ℕ) : ℤ := orderValue p (-traceEnd p) (middleEnd p)

theorem traceEndPositive {p : ℕ} (large : 8100 ≤ p) : 1 ≤ traceEnd p := by
  have real : (1 : ℝ) ≤ traceEnd p := by
    linarith only [rootScale_ge large,(traceEndBounds p).1]
  exact_mod_cast real

theorem endpoints {p : ℕ} (large : 8100 ≤ p) :
    (orderMin p : ℝ) ≤ (p : ℝ)^2-p*Real.sqrt p/2 ∧
      (p : ℝ)^2+p*Real.sqrt p/2 ≤ orderMax p := by
  have ps := (rootScale_ge large)
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have t0 : (1 : ℝ) ≤ traceEnd p := by exact_mod_cast traceEndPositive large
  have trace := traceEndBounds p
  have middle := middleEndBounds p
  have h : Real.sqrt p/2 ≤ (traceEnd p : ℝ)+1/3 := by
    linarith only [ps,trace.1]
  have main := mul_le_mul_of_nonneg_left h p0
  have lo : (orderMin p : ℝ) =
      (p:ℝ)^2-(traceEnd p : ℝ)*(p+1)+(middleEnd p : ℝ) := by
    push_cast [orderMin,orderValue,middleStart]
    ring
  have hi : (orderMax p : ℝ) =
      (p:ℝ)^2 + (2+(traceEnd p : ℝ))*p + (traceEnd p : ℝ)+1 +(middleEnd p : ℝ) := by
    push_cast [orderMax,orderValue]
    ring
  rw [lo,hi]
  constructor <;> nlinarith only [main,middle.1,middle.2,t0,p0]

def step (p : ℕ) : ℤ := 2*((p:ℤ)+1)

def orderChoice (p : ℕ) (z : ℤ) : ℤ×ℤ :=
  (traceEnd p - 2*((z - orderMin p)/step p), middleStart p + (z - orderMin p)%step p)

theorem choiceExact {p : ℕ} {z : ℤ} (large : 8100 ≤ p) (lo : orderMin p ≤ z)
    (hi : z ≤ orderMax p) :
    InBox p (orderChoice p z).1 (orderChoice p z).2 ∧
      orderValue p (orderChoice p z).1 (orderChoice p z).2 = z := by
  let s := step p
  let d := z-orderMin p
  let k := d/s
  let r := d%s
  have s0 : 0<s := by dsimp only [s,step]; positivity
  have d0 : 0≤d := sub_nonneg.mpr lo
  have k0 : 0≤k := Int.ediv_nonneg d0 s0.le
  have r0 : 0≤r := Int.emod_nonneg _ s0.ne'
  have rr : r<s := Int.emod_lt_of_pos _ s0
  have div : r+s*k=d := Int.emod_add_mul_ediv d s
  have gap : orderMax p-orderMin p = s*(traceEnd p+1)-1 := by
    dsimp only [orderMin,orderMax,orderValue,middleStart,s,step]
    ring
  have dk : d<s*(traceEnd p+1) := by
    have hm := sub_le_sub_right hi (orderMin p)
    change d≤_ at hm
    omega
  have kmax : k≤traceEnd p := by
    have h : k<traceEnd p+1 :=
      Int.ediv_lt_of_lt_mul s0 (by simpa only [mul_comm] using dk)
    omega
  have rel : middleEnd p-middleStart p = s-1 := by
    dsimp only [middleStart,s,step]
    ring
  change InBox p (traceEnd p-2*k) (middleStart p+r) ∧
    orderValue p (traceEnd p-2*k) (middleStart p+r)=z
  refine ⟨⟨by omega,by omega,?_,by omega,by omega⟩,?_⟩
  · obtain ⟨a,ha⟩ := traceEndOdd p
    exact ⟨a-k,by omega⟩
  · have op : orderValue p (traceEnd p-2*k) (middleStart p+r) =
        orderMin p + (r+s*k) := by
      dsimp only [orderValue,orderMin,s,step]
      ring
    rw [op,div]
    dsimp only [d]
    ring

theorem centralExact {p : ℕ} {z : ℤ} (large : 8100 ≤ p)
    (lo : (p : ℝ)^2-p*Real.sqrt p/2 ≤ (z:ℝ))
    (hi : (z:ℝ) ≤ (p : ℝ)^2+p*Real.sqrt p/2) :
    InBox p (orderChoice p z).1 (orderChoice p z).2 ∧
      (weilPolynomial p (orderChoice p z).1 (orderChoice p z).2).eval 1 = z := by
  rw [evalOne]
  exact choiceExact large (by exact_mod_cast (endpoints large).1.trans lo)
    (by exact_mod_cast hi.trans (endpoints large).2)

private theorem quadraticNorm {z : ℂ} {r P : ℝ} (rBound : r^2 ≤ 4*P)
    (eq : z^2-(r:ℂ)*z+(P:ℂ)=0) : Complex.normSq z=P := by
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.zero_re] at re
  simp only [pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.zero_im] at im
  have im' : z.im*(2*z.re-r)=0 := by linear_combination im
  rw [Complex.normSq_apply]
  rcases mul_eq_zero.mp im' with yi|xr
  · simp only [yi, mul_zero, add_zero,zero_mul,sub_zero] at re ⊢
    nlinarith only [re,rBound,sq_nonneg (z.re-r/2)]
  · nlinarith only [re,xr, congrArg (fun x : ℝ => z.re*x) xr]

theorem complexRootNorm {p : ℕ} {a b : ℤ} (large : 8100 ≤ p)
    (h : InBox p a b) {z : ℂ}
    (hr : (weilPolynomial p a b).eval₂ (Int.castRingHom ℂ) z=0) :
    Complex.normSq z=(p:ℝ) := by
  let P : ℝ := p
  let A : ℝ := a
  let B : ℝ := b
  let d := Real.sqrt (A^2-4*B)
  have pBig : (8100 : ℝ) ≤ P := by
    change (8100:ℝ)≤(p:ℝ)
    exact_mod_cast large
  have p0 : 0 ≤ P := by linarith only [pBig]
  have s0 := Real.sqrt_nonneg P
  have s := Real.sq_sqrt p0
  obtain ⟨aBd,bLo,bHi⟩ := boxReal h
  change |A| ≤ (14/27 : ℝ)*Real.sqrt P at aBd
  change -(7/3 : ℝ)*P-1 ≤ B at bLo
  change B < -P/3+1 at bHi
  have Bneg : B < 0 := by linarith only [bHi,pBig]
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have d2 : d^2=A^2-4*B := Real.sq_sqrt (by nlinarith only [Bneg,sq_nonneg A])
  have sBd := mul_le_mul_of_nonneg_right aBd s0
  have angle : 2 * |A| * Real.sqrt P-4*P ≤ B := by nlinarith only [sBd,s,bLo,pBig]
  have room : 0 ≤ 4*Real.sqrt P - |A| := by linarith only [aBd,s0]
  have dBd : d ≤ 4*Real.sqrt P - |A| := (Real.sqrt_le_left room).mpr (by
    have abs2 : |A|^2=A^2 := sq_abs A
    nlinarith only [angle,abs2,s])
  let r₁ := (A-d)/2
  let r₂ := (A+d)/2
  have rOne : |r₁|≤2*Real.sqrt P := by
    have left := (abs_le.mp (le_rfl : |A|≤|A|)).1
    have right := le_abs_self A
    apply abs_le.mpr
    constructor <;> (dsimp only [r₁]; linarith only [left,right,d0,dBd,abs_nonneg A])
  have rTwo : |r₂|≤2*Real.sqrt P := by
    have left := (abs_le.mp (le_rfl : |A|≤|A|)).1
    have right := le_abs_self A
    apply abs_le.mpr
    constructor <;> (dsimp only [r₂]; linarith only [left,right,d0,dBd,abs_nonneg A])
  have square (r : ℝ) (bound : |r|≤2*Real.sqrt P) : r^2≤4*P := by
    have h := mul_le_mul bound bound (abs_nonneg r)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) s0)
    nlinarith only [h,s,sq_abs r]
  have sum : r₁+r₂=A := by dsimp only [r₁,r₂]; ring
  have product : r₁*r₂=B := by dsimp only [r₁,r₂]; nlinarith only [d2]
  have cs : (r₁:ℂ)+(r₂:ℂ)=(a:ℂ) := by exact_mod_cast sum
  have cp : (r₁:ℂ)*(r₂:ℂ)=(b:ℂ) := by exact_mod_cast product
  have fac :
      (z^2-(r₁:ℂ)*z+(P:ℂ))*(z^2-(r₂:ℂ)*z+(P:ℂ)) = 0 := by
    calc
      _ = (z^2+(P:ℂ))^2-((r₁:ℂ)+(r₂:ℂ))*z*(z^2+(P:ℂ))+
          ((r₁:ℂ)*(r₂:ℂ))*z^2 := by ring
      _ = _ := by
        rw [cs,cp]
        simp only [weilPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X] at hr
        simpa only [Complex.ofReal_natCast, P, Int.coe_castRingHom, Int.cast_natCast] using hr
  rcases mul_eq_zero.mp fac with h₁|h₂
  · exact quadraticNorm (square _ rOne) h₁
  · exact quadraticNorm (square _ rTwo) h₂

end LPPWeilOrderChoice
#print axioms LPPWeilOrderChoice.centralExact
#print axioms LPPWeilOrderChoice.complexRootNorm
