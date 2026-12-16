module

public import PhysicalUnmarkedLaw

@[expose] public section

/-! Astra 6.2. Three contributions to the square error of the normalized physical count. -/
noncomputable section
namespace PhysicalFieldReferenceError
open FiniteExpectation Real
open scoped Classical
set_option maxHeartbeats 800000

theorem good {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) (S C c m b h g : ℝ)
    (Cn : 0≤C) (cp : 0<c) (mp : 0<m) (hp : 0≤h) (hu : h≤1) (gp : 0≤g)
    (lo : C*(c/(1+h))≤S) (hi : S≤C*((1+h)*c))
    (localError : P.mean (fun x=>(Z x-S)^2)≤g*S^2) :
    P.mean (fun x=>(Z x/(m*c)-b)^2)≤((12*g+3*h^2)/m^2)*C^2+3*(C/m-b)^2:=by
  have kp : 0<1+h:=by linarith
  have sp : 0≤S:=(mul_nonneg Cn (div_nonneg cp.le kp.le)).trans lo
  have middle : |S-C*c|≤h*(C*c):=by
    have inv : 1-h≤1/(1+h):=(le_div_iff₀ kp).mpr (by nlinarith only [sq_nonneg h])
    have a:=mul_le_mul_of_nonneg_left inv (mul_nonneg Cn cp.le)
    rw [abs_le]
    constructor
    · linarith only [a,lo,show C*c*(1/(1+h))=C*(c/(1+h)) by ring]
    · linarith only [hi,show C*((1+h)*c)=C*c+h*(C*c) by ring]
  have mid:=pow_le_pow_left₀ (abs_nonneg _) middle 2
  rw [sq_abs] at mid
  have sh : S≤2*(C*c):=by
    have a:=mul_le_mul_of_nonneg_right hu (mul_nonneg Cn cp.le)
    nlinarith only [hi,a]
  have ss:=pow_le_pow_left₀ sp sh 2
  let k:=3/(m*c)^2
  have kp0 : 0≤k:=by dsimp [k];positivity
  have point (x) : (Z x/(m*c)-b)^2≤
      k*(Z x-S)^2+(k*(S-C*c)^2+3*(C/m-b)^2):=by
    let a:=(Z x-S)/(m*c)
    let d:=(S-C*c)/(m*c)
    let u:=C/m-b
    have eq : Z x/(m*c)-b=a+d+u:=by dsimp [a,d,u];field_simp [mp.ne',cp.ne'];ring
    have aa : k*(Z x-S)^2=3*a^2:=by dsimp only [k,a];ring
    have dd : k*(S-C*c)^2=3*d^2:=by dsimp only [k,d];ring
    rw [eq,aa,dd]
    change (a+d+u)^2≤3*a^2+(3*d^2+3*u^2)
    nlinarith only [sq_nonneg (a-d),sq_nonneg (a-u),sq_nonneg (u-d)]
  have integrated:=P.mono (fun x _=>point x)
  rw [P.mean_add,P.mean_scale,P.mean_const] at integrated
  have t:=mul_le_mul_of_nonneg_left (localError.trans (mul_le_mul_of_nonneg_left ss gp)) kp0
  have u:=mul_le_mul_of_nonneg_left mid kp0
  apply integrated.trans
  calc
    _ ≤ k*(g*(2*(C*c))^2)+(k*(h*(C*c))^2+3*(C/m-b)^2):=add_le_add t (add_le_add_left u _)
    _ = _ := by dsimp [k];field_simp [mp.ne',cp.ne'];ring

theorem bad {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) (C c m b : ℝ)
    (cp : 0<c) (mp : 0<m) (bz : 0≤b) (bu : b≤134/100)
    (bounds : ∀x,0≤Z x ∧ Z x≤C) :
    P.mean (fun x=>(Z x/(m*c)-b)^2)≤(2/(m*c)^2)*C^2+4:=by
  let k:=m*c
  have kp : 0<k:=mul_pos mp cp
  have bs:=pow_le_pow_left₀ bz bu 2
  have atPoint (x) : (Z x/k-b)^2≤(2/k^2)*C^2+4:=by
    let y:=Z x/k
    have y0 : 0≤y:=div_nonneg (bounds x).1 kp.le
    have yu : y≤C/k:=div_le_div_of_nonneg_right (bounds x).2 kp.le
    have yy:=pow_le_pow_left₀ y0 yu 2
    rw [show (2/k^2)*C^2=2*(C/k)^2 by ring]
    change (y-b)^2≤_
    nlinarith only [yy,bs,sq_nonneg (y+b)]
  exact (P.mono (g:=fun _=>(2/k^2)*C^2+4) (fun x _=>atPoint x)).trans_eq (P.mean_const _)

end PhysicalFieldReferenceError
#print axioms PhysicalFieldReferenceError.good
#print axioms PhysicalFieldReferenceError.bad
