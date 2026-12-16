module

public import PrivateIdealNorm

@[expose] public section

/-! Astra 6.2. Equality of actual ideal classes supplies a multiplier
admitting a unit denominator at the public modulus. This compares private
roots computed from independently chosen coprime integral representatives. -/
noncomputable section
namespace PrivateRepresentative
open PrivateLocalization RamifiedTranslation
open scoped nonZeroDivisors

section Clearing
variable {R : Type*} [CommRing R] [IsDomain R]
abbrev frac (R : Type*) [CommRing R] [IsDomain R] := FractionalIdeal R⁰ (FractionRing R)

theorem clear {T S : FI R} {I J C : Ideal R} (a : R)
    (ti : (T:frac R)=↑I) (sj : (S:frac R)=↑J) (prod : I*C=Ideal.span {a})
    (same : ClassGroup.mk _ T=ClassGroup.mk _ S) :
    ∃(z : (FractionRing R)ˣ) (x : R),
       T*toPrincipalIdeal R (FractionRing R) z=S ∧
       algebraMap R (FractionRing R) x=(z:FractionRing R)*algebraMap R (FractionRing R) a ∧
       Ideal.span {a}*J=Ideal.span {x}*I := by
  obtain ⟨z,h⟩ := ClassGroup.mk_eq_mk.mp same
  have f := congrArg (fun v : FI R => (v:frac R)) h
  simp only [Units.val_mul,coe_toPrincipalIdeal,ti,sj] at f
  let Z := FractionalIdeal.spanSingleton R⁰ (z:FractionRing R)
  let A := FractionalIdeal.spanSingleton R⁰ (algebraMap R (FractionRing R) a)
  have eq : Z*A=↑(J*C) := by
    change Z*FractionalIdeal.spanSingleton R⁰ (algebraMap R (FractionRing R) a)=_
    rw [←FractionalIdeal.coeIdeal_span_singleton,←prod,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_mul]
    calc
      _ = ((↑I:frac R)*Z)*↑C := by ac_rfl
      _ = _ := by rw [f]
  have mem : (z:FractionRing R)*algebraMap R (FractionRing R) a∈(↑(J*C):frac R) := by
    rw [←eq]
    dsimp only [Z,A]
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨x,_,hx⟩ := (FractionalIdeal.mem_coeIdeal _).mp mem
  refine ⟨z,x,h,hx,?_⟩
  apply FractionalIdeal.coeIdeal_injective (K := FractionRing R)
  change (↑(Ideal.span {a}*J):frac R)=↑(Ideal.span {x}*I)
  rw [FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.coeIdeal_span_singleton,hx,←FractionalIdeal.spanSingleton_mul_spanSingleton,←f]
  ac_rfl

end Clearing

section Local
variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [Nontrivial A]
def integralUnit (e : R→+*A) (x : R) (ux : IsUnit (e x)) : (Local e)ˣ :=
  (IsLocalization.map_units (Local e) (⟨x,ux⟩ : denominators e)).unit
theorem integralVal (e : R→+*A) (x : R) (ux : IsUnit (e x)) :
    (integralUnit e x ux:Local e)=algebraMap R (Local e) x := IsUnit.unit_spec _

theorem compare (e : R→+*A) {T S : FI R} {z : (FractionRing R)ˣ} {x a : R}
    (ux : IsUnit (e x)) (ua : IsUnit (e a)) (h : T*toPrincipalIdeal R (FractionRing R) z=S)
    (clear : algebraMap R (FractionRing R) x=(z:FractionRing R)*algebraMap R (FractionRing R) a) :
    let multiplier := integralUnit e x ux / integralUnit e a ua
    (principal e multiplier)*T=S ∧ observe e (multiplier:Local e)*e a=e x := by
  intro multiplier
  have mul : (multiplier:Local e)*algebraMap R (Local e) a=algebraMap R (Local e) x := by
    rw [←integralVal e a ua,←Units.val_mul,div_mul_cancel,integralVal]
  have field := congrArg (fraction e) mul
  rw [map_mul,fractionIntegral,fractionIntegral,clear] at field
  have equal := mul_right_cancel₀ ((mapsToField e (⟨a,ua⟩ : denominators e)).ne_zero) field
  constructor
  · rw [mul_comm,←h];congr 1
    apply Units.ext
    rw [principalVal,coe_toPrincipalIdeal,equal]
  · simpa only [map_mul,observeIntegral] using congrArg (observe e) mul

end Local

theorem localOfClass {u v : ℕ} [IsDomain (R u v)] [Nontrivial (A u v)]
    {T S : FI (R u v)} {I J : Ideal (R u v)} {n m : ℕ}
    (ti : (T:frac (R u v))=↑I) (sj : (S:frac (R u v))=↑J)
    (left : PrivateIdealNorm.witness I (n:ℤ)) (right : PrivateIdealNorm.witness J (m:ℤ))
    (nu : IsUnit (n:A u v)) (mu : IsUnit (m:A u v)) (same : ClassGroup.mk _ T=ClassGroup.mk _ S) :
    ∃l : (Local (eval u v))ˣ,principal (eval u v) l*T=S ∧
      (observe (eval u v) (l:Local (eval u v)))^2*(n:A u v)=(m:A u v) := by
  let e := eval u v
  have prod : I*PrivateIdealNorm.conjugate I=Ideal.span {(n:R u v)} := by
    simpa only [PrivateIdealNorm.witness,Int.cast_natCast] using left
  obtain ⟨z,x,h,eq,clear⟩ := PrivateRepresentative.clear (n:R u v) ti sj prod same
  have c : Ideal.span {((n:ℤ):R u v)}*J=Ideal.span {x}*I := by simpa only [Int.cast_natCast] using clear
  have norms := PrivateIdealNorm.reductionNorm I J x (Int.natCast_nonneg n) (Int.natCast_nonneg m) left right c
  simp only [Int.cast_natCast] at norms
  have en : e (n:R u v)=(n:A u v) := map_natCast e _
  have unit : IsUnit ((e x)^2*(n:A u v)) := norms ▸ (nu.pow 2).mul mu
  have ux := (isUnit_pow_iff (by decide : 2≠0)).mp (isUnit_of_mul_isUnit_left unit)
  have ua : IsUnit (e (n:R u v)) := en ▸ nu
  obtain ⟨ideals,obs⟩ := compare e ux ua h eq
  rw [en] at obs
  refine ⟨_,ideals,?_⟩
  apply (nu.pow 2).mul_right_cancel
  change _*(n:A u v)^2=(m:A u v)*(n:A u v)^2
  calc
    _ = ((observe e _)*(n:A u v))^2*(n:A u v) := by ring
    _ = _ := by rw [obs,←norms];ring

theorem independent {u v : ℕ} [IsDomain (R u v)] [Nontrivial (A u v)] (dsmall : -3*(u:ℤ)*(v:ℤ)≤ -2)
    {I T S J : FI (R u v)} {n m : ℕ} (x y l : (Local (eval u v))ˣ)
    (start : reduces (eval u v) I T J x) (stop : reduces (eval u v) I S J y)
    (changeRep : principal (eval u v) l*T=S)
    (norms : (observe (eval u v) (l:Local (eval u v)))^2*(n:A u v)=(m:A u v)) :
    root y m=root x n ∨ root y m= -(root x n) := by
  let e := eval u v
  have red : reduces e I S J (x/l^2) := by
    unfold reduces at start ⊢
    rw [←changeRep,mul_pow,map_div,map_pow,←start,div_eq_mul_inv]
    calc
      _ = ((principal e l)^2)⁻¹*(principal e l)^2*(principal e x*(I*T^2)) := by ac_rfl
      _ = _ := by simp [e]
  have signs := orderSigns dsmall e I S J red stop
  have obs : observe e ((x/l^2:(Local e)ˣ):Local e)*(observe e (l:Local e))^2=observe e (x:Local e) := by
    rw [←map_pow,←map_mul,←Units.val_pow_eq_pow_val,←Units.val_mul,div_mul_cancel]
  have eq : root (x/l^2) m=root x n := by
    change observe e _*(m:A u v)=observe e _*(n:A u v)
    rw [←norms,←mul_assoc,obs]
  rcases signs with h|h
  · exact Or.inl (by unfold root at *;rw [h];exact eq)
  · exact Or.inr (by unfold root at *;rw [h,neg_mul];exact congrArg Neg.neg eq)

end PrivateRepresentative
#print axioms PrivateRepresentative.clear
#print axioms PrivateRepresentative.localOfClass
#print axioms PrivateRepresentative.independent
