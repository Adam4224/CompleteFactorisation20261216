module

public import EllipticShortFunctionField
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Astra 6.2. The homogeneous short-Weierstrass biquadratic formulas
give the exact degree of the unordered pair of secant abscissas. Their
three coordinates have no common zero, including at the top coefficient.
The same degree calculation works for constant and infinite abscissas. -/
noncomputable section
namespace BitEllipticKummerDegree
open Polynomial
open scoped Classical Polynomial
set_option maxHeartbeats 13000000
set_option maxRecDepth 22000

variable {K : Type*} [Field K]

/-- A projective rational abscissa in reduced coordinates. -/
structure Abscissa (K : Type*) [Field K] where
  num : K[X]
  den : K[X]
  primitive : ∀ z,¬(num.eval z=0 ∧ den.eval z=0)

def height (P : Abscissa K) : ℕ := max P.num.natDegree P.den.natDegree

def ofRational (r : RatFunc K) : Abscissa K where
  num := r.num
  den := r.denom
  primitive z h := by
    obtain ⟨u,v,e⟩ := r.isCoprime_num_denom
    have ev := congrArg (eval z) e
    simp only [eval_add,eval_mul,eval_one,h.1,h.2,mul_zero,add_zero] at ev
    exact zero_ne_one ev

def infinity : Abscissa K := ⟨1,0,fun _ h => (show (1 : K) ≠ 0 from one_ne_zero) (by simpa only [eval_one] using h.1)⟩

structure Triple (K : Type*) [Field K] where
  den : K[X]
  sum : K[X]
  prod : K[X]

def tripleHeight (T : Triple K) : ℕ := max T.den.natDegree (max T.sum.natDegree T.prod.natDegree)

def Primitive (T : Triple K) : Prop := ∀ z,¬(T.den.eval z=0 ∧ T.sum.eval z=0 ∧ T.prod.eval z=0)

def Symmetric (P Q : Abscissa K) : Triple K :=
  ⟨P.den*Q.den,P.num*Q.den+Q.num*P.den,P.num*Q.num⟩

def Kummer (A B : K) (P Q : Abscissa K) : Triple K :=
  let n := P.num*Q.num
  let d := P.den*Q.den
  let s := P.num*Q.den+Q.num*P.den
  let gap := P.num*Q.den-Q.num*P.den
  ⟨gap^2,C 2*s*(n+C A*d)+C (4*B)*d^2,(n-C A*d)^2-C (4*B)*s*d⟩

private theorem symmetric_live {u v x y : K} (first : ¬(u=0 ∧ v=0)) (second : ¬(x=0 ∧ y=0)) :
    ¬(v*y=0 ∧ u*y+x*v=0 ∧ u*x=0) := by
  intro h
  rcases mul_eq_zero.mp h.1 with v0|y0
  · have u0 : u≠0 := fun e=>first ⟨e,v0⟩
    have ey : u*y=0 := by simpa only [v0,mul_zero,add_zero] using h.2.1
    exact second ⟨(mul_eq_zero.mp h.2.2).resolve_left u0,(mul_eq_zero.mp ey).resolve_left u0⟩
  · have x0 : x≠0 := fun e=>second ⟨e,y0⟩
    have ev : x*v=0 := by simpa only [y0,mul_zero,zero_add] using h.2.1
    exact first ⟨(mul_eq_zero.mp h.2.2).resolve_right x0,(mul_eq_zero.mp ev).resolve_left x0⟩

private theorem kummer_live (A B : K) (two : (2:K)≠0)
    (smooth : ∀ z : K,z^3+A*z+B=0 → 3*z^2+A≠0)
    {u v x y : K} (first : ¬(u=0 ∧ v=0)) (second : ¬(x=0 ∧ y=0)) :
    ¬((u*y-x*v)^2=0 ∧ 2*(u*y+x*v)*(u*x+A*(v*y))+4*B*(v*y)^2=0 ∧
      (u*x-A*(v*y))^2-4*B*(u*y+x*v)*(v*y)=0) := by
  rintro ⟨h₀,h₁,h₂⟩
  have diag : u*y=x*v := sub_eq_zero.mp (sq_eq_zero_iff.mp h₀)
  by_cases v0 : v=0
  · have u0 : u≠0 := fun e=>first ⟨e,v0⟩
    have yz : u*y=0 := by simpa only [v0,mul_zero] using diag
    have y0 := (mul_eq_zero.mp yz).resolve_left u0
    have x0 : x≠0 := fun e=>second ⟨e,y0⟩
    exact pow_ne_zero 2 (mul_ne_zero u0 x0)
      (by simpa only [v0,mul_zero,zero_mul,sub_zero] using h₂)
  have y0 : y≠0 := by
    intro eq
    have ex : x*v=0 := by simpa only [eq,mul_zero] using diag.symm
    exact second ⟨(mul_eq_zero.mp ex).resolve_right v0,eq⟩
  let z := u/v
  have zu : u=z*v := (div_mul_cancel₀ u v0).symm
  have zx : x=z*y := by
    apply mul_right_cancel₀ v0
    rw [←diag]
    linear_combination y*zu
  have factor : 2*(u*y+x*v)*(u*x+A*(v*y))+4*B*(v*y)^2=
      (4*(v*y)^2)*(z^3+A*z+B) := by rw [zu,zx]; ring
  have four : (4:K)≠0 := by
    have e : (4:K)=2*2 := by norm_num
    rw [e]
    exact mul_ne_zero two two
  have f0 : (4:K)*(v*y)^2≠0 := mul_ne_zero four (pow_ne_zero _ (mul_ne_zero v0 y0))
  have atRoot : z^3+A*z+B=0 := (mul_eq_zero.mp (factor.symm.trans h₁)).resolve_left f0
  have last : (u*x-A*(v*y))^2-4*B*(u*y+x*v)*(v*y)=(v*y)^2*((3*z^2+A)^2) := by
    rw [zu,zx]
    linear_combination (-8*z*(v*y)^2)*atRoot
  exact (smooth z atRoot) (sq_eq_zero_iff.mp ((mul_eq_zero.mp (last.symm.trans h₂)).resolve_left
    (pow_ne_zero _ (mul_ne_zero v0 y0))))

theorem symmetric_primitive (P Q : Abscissa K) : Primitive (Symmetric P Q) := by
  intro z
  simpa only [Symmetric,eval_mul,eval_add] using symmetric_live (P.primitive z) (Q.primitive z)

theorem kummer_primitive (A B : K) (two : (2:K)≠0) (smooth : ∀ z : K,z^3+A*z+B=0 → 3*z^2+A≠0)
    (P Q : Abscissa K) : Primitive (Kummer A B P Q) := by
  intro z
  simpa only [Kummer,eval_mul,eval_add,eval_sub,eval_pow,eval_C] using
    kummer_live A B two smooth (P.primitive z) (Q.primitive z)

private theorem degree_num (P : Abscissa K) : P.num.natDegree≤height P := le_max_left _ _
private theorem degree_den (P : Abscissa K) : P.den.natDegree≤height P := le_max_right _ _

private theorem top_live (P : Abscissa K) : ¬(P.num.coeff (height P)=0 ∧ P.den.coeff (height P)=0) := by
  intro h
  by_cases z : height P=0
  · rw [z,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at h
    exact P.primitive 0 h
  by_cases n : P.num.natDegree≤P.den.natDegree
  · have d : height P=P.den.natDegree := max_eq_right n
    have bad : P.den=0 := leadingCoeff_eq_zero.mp (by simpa only [d,coeff_natDegree] using h.2)
    exact z (by rw [d,bad,natDegree_zero])
  · have d : height P=P.num.natDegree := max_eq_left (le_of_not_ge n)
    have bad : P.num=0 := leadingCoeff_eq_zero.mp (by simpa only [d,coeff_natDegree] using h.1)
    exact z (by rw [d,bad,natDegree_zero])

private theorem degree_add {F H : K[X]} {n : ℕ} (hf : F.natDegree≤n) (hh : H.natDegree≤n) :
    (F+H).natDegree≤n := (natDegree_add_le _ _).trans (max_le hf hh)

private theorem degree_sub {F H : K[X]} {n : ℕ} (hf : F.natDegree≤n) (hh : H.natDegree≤n) :
    (F-H).natDegree≤n := (natDegree_sub_le _ _).trans (max_le hf hh)

private theorem degree_mul {F H : K[X]} {n m : ℕ} (hf : F.natDegree≤n) (hh : H.natDegree≤m) :
    (F*H).natDegree≤n+m := natDegree_mul_le.trans (Nat.add_le_add hf hh)

private theorem degree_scale (c : K) {F : K[X]} {n : ℕ} (hf : F.natDegree≤n) :
    (C c*F).natDegree≤n := (natDegree_C_mul_le c F).trans hf

private theorem degree_square {F : K[X]} {n : ℕ} (hf : F.natDegree≤n) :
    (F^2).natDegree≤2*n := by simpa only [pow_two,two_mul] using degree_mul hf hf

private theorem height_of_top (T : Triple K) {n : ℕ} (hd : T.den.natDegree≤n)
    (hs : T.sum.natDegree≤n) (hp : T.prod.natDegree≤n)
    (live : ¬(T.den.coeff n=0 ∧ T.sum.coeff n=0 ∧ T.prod.coeff n=0)) : tripleHeight T=n := by
  apply le_antisymm (max_le hd (max_le hs hp))
  apply le_of_not_gt
  intro e
  have den : T.den.natDegree<n := (le_max_left _ _).trans_lt e
  have sum : T.sum.natDegree<n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt e
  have prod : T.prod.natDegree<n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt e
  exact live ⟨coeff_eq_zero_of_natDegree_lt den,coeff_eq_zero_of_natDegree_lt sum,
    coeff_eq_zero_of_natDegree_lt prod⟩

theorem symmetric_height (P Q : Abscissa K) : tripleHeight (Symmetric P Q)=height P+height Q := by
  let n := height P+height Q
  have den : (P.den*Q.den).natDegree≤n := degree_mul (degree_den P) (degree_den Q)
  have prod : (P.num*Q.num).natDegree≤n := degree_mul (degree_num P) (degree_num Q)
  have cross₁ : (P.num*Q.den).natDegree≤n := degree_mul (degree_num P) (degree_den Q)
  have cross₂ : (Q.num*P.den).natDegree≤n := by rw [mul_comm]; exact degree_mul (degree_den P) (degree_num Q)
  apply height_of_top (Symmetric P Q) den (degree_add cross₁ cross₂) prod
  change ¬((P.den*Q.den).coeff n=(0:K) ∧ (P.num*Q.den+Q.num*P.den).coeff n=(0:K) ∧
    (P.num*Q.num).coeff n=(0:K))
  dsimp only [n]
  rw [coeff_mul_add_eq_of_natDegree_le (degree_den P) (degree_den Q),coeff_add,mul_comm Q.num P.den,
    coeff_mul_add_eq_of_natDegree_le (degree_num P) (degree_den Q),
    coeff_mul_add_eq_of_natDegree_le (degree_den P) (degree_num Q),
    coeff_mul_add_eq_of_natDegree_le (degree_num P) (degree_num Q),
    mul_comm (P.den.coeff (height P)) (Q.num.coeff (height Q))]
  exact symmetric_live (top_live P) (top_live Q)

private theorem coeff_square {F : K[X]} {n : ℕ} (hf : F.natDegree≤n) :
    (F^2).coeff (2*n)=F.coeff n^2 := by
  simpa only [pow_two,two_mul] using coeff_mul_add_eq_of_natDegree_le hf hf

theorem kummer_height (A B : K) (two : (2:K)≠0) (smooth : ∀ z : K,z^3+A*z+B=0 → 3*z^2+A≠0)
    (P Q : Abscissa K) : tripleHeight (Kummer A B P Q)=2*(height P+height Q) := by
  let n := height P+height Q
  let cross₁ := P.num*Q.den
  let cross₂ := P.den*Q.num
  let sameNum := P.num*Q.num
  let sameDen := P.den*Q.den
  let s := cross₁+cross₂
  let d := cross₁-cross₂
  have c₁ : cross₁.natDegree≤n := degree_mul (degree_num P) (degree_den Q)
  have c₂ : cross₂.natDegree≤n := degree_mul (degree_den P) (degree_num Q)
  have hN : sameNum.natDegree≤n := degree_mul (degree_num P) (degree_num Q)
  have hD : sameDen.natDegree≤n := degree_mul (degree_den P) (degree_den Q)
  have hs : s.natDegree≤n := degree_add c₁ c₂
  have hd : d.natDegree≤n := degree_sub c₁ c₂
  have plus := degree_add hN (degree_scale A hD)
  have minus := degree_sub hN (degree_scale A hD)
  have k : Kummer A B P Q=
      ⟨d^2,C 2*(s*(sameNum+C A*sameDen))+C (4*B)*sameDen^2,
        (sameNum-C A*sameDen)^2-C (4*B)*(s*sameDen)⟩ := by
    simp only [Kummer,s,d,cross₁,cross₂,sameNum,sameDen,mul_assoc,mul_comm Q.num P.den]
  rw [k]
  apply height_of_top
  · exact degree_square hd
  · apply degree_add _ (degree_scale _ (degree_square hD))
    simpa only [two_mul] using degree_scale (2:K) (degree_mul hs plus)
  · apply degree_sub (degree_square minus)
    simpa only [two_mul] using degree_scale (4*B) (degree_mul hs hD)
  · change ¬((d^2).coeff (2*n)=(0:K) ∧
      (C 2*(s*(sameNum+C A*sameDen))+C (4*B)*sameDen^2).coeff (2*n)=(0:K) ∧
      ((sameNum-C A*sameDen)^2-C (4*B)*(s*sameDen)).coeff (2*n)=(0:K))
    simp only [coeff_square hd,coeff_add,coeff_sub,coeff_square minus,coeff_C_mul,coeff_square hD]
    rw [show 2*n=n+n by omega,coeff_mul_add_eq_of_natDegree_le hs plus,coeff_mul_add_eq_of_natDegree_le hs hD]
    dsimp only [s,d]
    simp only [coeff_add,coeff_sub,coeff_C_mul]
    dsimp only [n,cross₁,cross₂,sameNum,sameDen]
    rw [coeff_mul_add_eq_of_natDegree_le (degree_num P) (degree_den Q),
      coeff_mul_add_eq_of_natDegree_le (degree_den P) (degree_num Q),
      coeff_mul_add_eq_of_natDegree_le (degree_num P) (degree_num Q),
      coeff_mul_add_eq_of_natDegree_le (degree_den P) (degree_den Q)]
    simpa only [mul_assoc,mul_comm (P.den.coeff (height P)) (Q.num.coeff (height Q))] using
      kummer_live A B two smooth (top_live P) (top_live Q)

end BitEllipticKummerDegree

set_option linter.hashCommand false in
#print axioms BitEllipticKummerDegree.kummer_height
