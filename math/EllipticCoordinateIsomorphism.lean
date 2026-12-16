module

public import EllipticAffinePoleShape

@[expose] public section

/-! Astra 6.2. Every algebra isomorphism of literal short affine
Weierstrass coordinate rings is the expected unit scaling in char > 3. -/
noncomputable section
namespace EllipticCoordinateIsomorphism
open Polynomial EllipticAffinePoleShape GuardedEllipticArithmetic
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial Polynomial.Bivariate
set_option maxHeartbeats 6500000
set_option maxRecDepth 11000

variable {K : Type*} [Field K]

abbrev curve (a b : K) : WeierstrassCurve.Affine K := (model a b).toAffine

def cubic (a b : K) : K[X] := X^3+C a*X+C b

abbrev base (W : WeierstrassCurve.Affine K) : K[X] →+* W.CoordinateRing := algebraMap _ _

lemma write_algebra (W : WeierstrassCurve.Affine K) (P Q : K[X]) :
    write W P Q=base W P+base W Q*y W := by
  simp only [write,Algebra.smul_def,mul_one,map_zero,zero_mul,one_smul,zero_add,map_one,one_mul]

lemma const_base (W : WeierstrassCurve.Affine K) (z : K) :
    base W (C z)=algebraMap K W.CoordinateRing z := by
  rw [IsScalarTower.algebraMap_apply K K[X] W.CoordinateRing]
  rfl

lemma x_base (W : WeierstrassCurve.Affine K) : x W=base W X := by
  change write W X 0=base W X
  rw [write_algebra,map_zero,zero_mul,add_zero]

lemma y_basis (W : WeierstrassCurve.Affine K) : y W=mk W Y := by
  change (0:K[X]) • (1:W.CoordinateRing)+(1:K[X]) • mk W Y=_
  simp only [zero_smul,one_smul,zero_add]

lemma y_square (a b : K) : (y (curve a b))^2=base (curve a b) (cubic a b) := by
  have h:=smul_basis_mul_Y (W' := curve a b) (0:K[X]) (1:K[X])
  change y (curve a b)*mk (curve a b) Y=_ at h
  rw [pow_two]
  conv_lhs => rhs; rw [y_basis]
  calc
    _ = write (curve a b) (cubic a b) 0 := by
      simpa only [write, curve, model, WeierstrassCurve.toAffine, cubic, C_0, zero_mul,
        add_zero, one_mul, mul_zero, sub_zero] using h
    _ = _ := by rw [write_algebra, map_zero, zero_mul, add_zero]

lemma equation (a b : K) :
    (y (curve a b))^2=(x (curve a b))^3+(algebraMap K (curve a b).CoordinateRing a)*x (curve a b)+
      algebraMap K (curve a b).CoordinateRing b := by
  rw [y_square,cubic,map_add,map_add,map_pow,map_mul,const_base,const_base,x_base]

lemma squared_write (a b : K) (P Q : K[X]) :
    (write (curve a b) P Q)^2=write (curve a b) (P^2+Q^2*cubic a b) (2*P*Q) := by
  let W := curve a b
  have expand : (write W P Q)^2=(base W P)^2+(base W Q)^2*(y W)^2+2*(base W P)*(base W Q)*y W := by
    rw [write_algebra]
    ring
  rw [expand,y_square,write_algebra]
  simp only [W,map_add,map_pow,map_mul,map_ofNat]

lemma cubic_write (a b : K) (W : WeierstrassCurve.Affine K) (P : K[X]) :
    (write W P 0)^3+(algebraMap K W.CoordinateRing a)*write W P 0+algebraMap K W.CoordinateRing b=
      write W (P^3+C a*P+C b) 0 := by
  rw [write_algebra W P 0,write_algebra W (P^3+C a*P+C b) 0]
  simp only [map_zero,zero_mul,add_zero,map_add,map_pow,map_mul,const_base]

private lemma expand_right (a b k r : K) :
    (C k*X+C r)^3+C a*(C k*X+C r)+C b=
      C (k^3)*X^3+C (3*k^2*r)*X^2+C (3*k*r^2+a*k)*X+C (r^3+a*r+b) := by
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

private lemma expand_left (a b s : K) :
    (C s)^2*cubic a b=C (s^2)*X^3+C (s^2*a)*X+C (s^2*b) := by
  simp only [cubic,map_add,map_mul,map_pow]
  ring

private lemma compare {a b a' b' k r s : K} (k0 : k≠0) (three : (3:K)≠0)
    (eq : (C s)^2*cubic a' b'=(C k*X+C r)^3+C a*(C k*X+C r)+C b) :
    r=0 ∧ s^2=k^3 ∧ s^2*a'=a*k ∧ s^2*b'=b := by
  rw [expand_left,expand_right] at eq
  have c2 := congrArg (fun P : K[X]=>P.coeff 2) eq
  have c3 := congrArg (fun P : K[X]=>P.coeff 3) eq
  have c1 := congrArg (fun P : K[X]=>P.coeff 1) eq
  have c0 := congrArg (fun P : K[X]=>P.coeff 0) eq
  have dz : (0:K)=3*k^2*r := by
    simpa only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      show (2:ℕ)≠3 by decide,show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,show (1:ℕ)≠2 by decide,
      if_false,if_true,mul_zero,mul_one,zero_add,add_zero] using c2
  have r0 : r=0 := (mul_eq_zero.mp dz.symm).resolve_left (mul_ne_zero three (pow_ne_zero _ k0))
  have top : s^2=k^3 := by
    simpa only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      show (3:ℕ)≠2 by decide,show (3:ℕ)≠1 by decide,show (3:ℕ)≠0 by decide,show (1:ℕ)≠3 by decide,
      if_false,if_true,mul_zero,mul_one,zero_add,add_zero] using c3
  have middle : s^2*a'=a*k := by
    simpa only [r0,zero_pow (by decide : (2:ℕ)≠0),coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      show (1:ℕ)≠3 by decide,show (1:ℕ)≠2 by decide,show (1:ℕ)≠0 by decide,
      if_false,if_true,mul_zero,mul_one,zero_add,add_zero] using c1
  have bottom : s^2*b'=b := by
    simpa only [r0,zero_pow (by decide : (3:ℕ)≠0),coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      show (0:ℕ)≠3 by decide,show (0:ℕ)≠2 by decide,show (0:ℕ)≠1 by decide,
      show (1:ℕ)≠0 by decide,
      if_false,if_true,mul_zero,mul_one,zero_add,add_zero] using c0
  exact ⟨r0,top,middle,bottom⟩

/-- The actual images of the coordinate generators, and the exact relations
between the two short model coefficient pairs. -/
theorem allIsomorphisms {a b a' b' : K} (two : (2:K)≠0) (three : (3:K)≠0)
    (f : (curve a b).CoordinateRing ≃ₐ[K] (curve a' b').CoordinateRing) :
    ∃ u : Kˣ, a=(u:K)^4*a' ∧ b=(u:K)^6*b' ∧
      f (x (curve a b))=algebraMap K (curve a' b').CoordinateRing ((u:K)^2)*x (curve a' b') ∧
      f (y (curve a b))=algebraMap K (curve a' b').CoordinateRing ((u:K)^3)*y (curve a' b') := by
  obtain ⟨k,r,k0,xok⟩:=image_x f
  obtain ⟨h,j,s,s0,yok⟩:=image_y f
  let U : K[X] := C k*X+C r
  let V : K[X] := C h*X+C j
  have e := congrArg f (equation a b)
  simp only [map_pow,map_add,map_mul,AlgEquiv.commutes] at e
  rw [xok,yok,squared_write,cubic_write] at e
  have pair := write_injective _ e
  have right := pair.2
  change 2*V*C s=0 at right
  have twoP : (2:K[X])≠0 := by
    rw [←map_ofNat (Polynomial.C : K→+* K[X])]
    exact fun g=>two (C_eq_zero.mp g)
  have hv : 2*V=0 := (mul_eq_zero.mp right).resolve_right (fun g=>s0 (C_eq_zero.mp g))
  have v0 : V=0 := (mul_eq_zero.mp hv).resolve_left twoP
  have left := pair.1
  change V^2+(C s)^2*cubic a' b'=U^3+C a*U+C b at left
  rw [v0,zero_pow (by decide : (2:ℕ)≠0),zero_add] at left
  obtain ⟨r0,top,mid,bot⟩:=compare k0 three left
  let u : Kˣ := Units.mk0 (s/k) (div_ne_zero s0 k0)
  have square : (u:K)^2=k := by
    change (s/k)^2=k
    rw [div_pow,div_eq_iff (pow_ne_zero _ k0),top]
    ring
  have cub : (u:K)^3=s := by
    rw [pow_succ,square]
    change k*(s/k)=s
    field_simp [k0]
  have aId : a=(u:K)^4*a' := by
    have cancel : (k^2*a')*k=a*k := by rw [←mid,top]; ring
    have same := mul_right_cancel₀ k0 cancel
    rw [show (u:K)^4=((u:K)^2)^2 by ring,square,same]
  have bId : b=(u:K)^6*b' := by rw [show (u:K)^6=((u:K)^3)^2 by ring,cub,bot]
  refine ⟨u,aId,bId,?_ ,?_⟩
  · rw [xok,r0,square,write_algebra,x_base,C_0,add_zero,map_zero,zero_mul,add_zero,map_mul,const_base]
  · change f (y (curve a b))=algebraMap K (curve a' b').CoordinateRing ((u:K)^3)*y (curve a' b')
    rw [yok,show C h*X+C j=0 from v0,cub,write_algebra,map_zero,zero_add,const_base]

end EllipticCoordinateIsomorphism
set_option linter.hashCommand false in
#print axioms EllipticCoordinateIsomorphism.allIsomorphisms
