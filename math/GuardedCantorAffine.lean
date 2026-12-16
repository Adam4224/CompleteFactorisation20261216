module

public import GuardedCantorSpecialize
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-! Astra 6.2. The actual affine quadratic coordinate ring of a
quintic and its elementary reduced-identity criterion. -/
noncomputable section
namespace GuardedCantorAffine
open Polynomial GuardedCantorArithmetic GuardedCantorStep GuardedCantorClasses CantorIdealCore
open scoped Polynomial Classical nonZeroDivisors
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K]

def equation (f : K[X]) : K[X][X] := X^2-C f
abbrev Affine (f : K[X]) := AdjoinRoot (equation f)
def base (f : K[X]) : K[X]→+*Affine f := AdjoinRoot.of (equation f)
def ordinate (f : K[X]) : Affine f := AdjoinRoot.root (equation f)

theorem equationMonic (f : K[X]) : (equation f).Monic := by
  rw [equation,sub_eq_add_neg,←C_neg]
  exact monic_X_pow_add_C (-f) two_ne_zero

theorem equationDegree (f : K[X]) : (equation f).degree=2 := by
  rw [degree_eq_natDegree (equationMonic f).ne_zero,equation,natDegree_X_pow_sub_C]
  rfl

theorem ordinateEquation (f : K[X]) : ordinate f ^2=base f f := by
  apply sub_eq_zero.mp
  have eq := (AdjoinRoot.mk_self (f:=equation f))
  rw [show equation f=X^2-C f from rfl,_root_.map_sub,_root_.map_pow,AdjoinRoot.mk_X,
    AdjoinRoot.mk_C] at eq
  exact eq

def coord (f a b : K[X]) : Affine f := base f a+base f b*ordinate f

private theorem coordMk (f a b : K[X]) :
    coord f a b=AdjoinRoot.mk (equation f) (C a+C b*X) := by
  rw [coord,_root_.map_add,_root_.map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  rfl

private theorem smallDegree (a b : K[X]) :
    (C a+C b*X : K[X][X]).degree<2 := by
  apply lt_of_le_of_lt (degree_le_of_natDegree_le (n:=1) ?_) (by decide)
  have h := natDegree_C_mul_X_pow_le b 1
  exact (natDegree_add_le _ _).trans (max_le (by simp) (by simpa using h))

theorem affineCoordinates (f : K[X]) (z : Affine f) : ∃ a b,z=coord f a b := by
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    let model := equationMonic f
    let R := P %ₘ equation f
    have degR : R.degree<(2:ℕ) := by
      have h := degree_modByMonic_lt P model
      rwa [equationDegree] at h
    obtain ⟨a,b,e⟩ := (show ∃ a b : K[X],R=C a+C b*X from by
      refine ⟨R.coeff 0,R.coeff 1,?_⟩
      have e := CoefficientFibres.packPolynomial 2 R degR
      simpa only [CoefficientFibres.pack,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,
        ←C_mul_X_pow_eq_monomial,pow_zero,mul_one,pow_one] using e.symm)
    refine ⟨a,b,?_⟩
    rw [coordMk,←e]
    exact (AdjoinRoot.mk_leftInverse model (AdjoinRoot.mk (equation f) P)).symm

theorem affineZero (f a b : K[X]) (e : coord f a b=0) : a=0 ∧ b=0 := by
  rw [coordMk] at e
  have raw := congrArg (AdjoinRoot.modByMonicHom (equationMonic f)) e
  rw [AdjoinRoot.modByMonicHom_mk,map_zero,
    (modByMonic_eq_self_iff (equationMonic f)).mpr (by rw [equationDegree]; exact smallDegree _ _)] at raw
  have az := congrArg (fun P : K[X][X] => P.coeff 0) raw
  have bz := congrArg (fun P : K[X][X] => P.coeff 1) raw
  have b0 : (C b*X : K[X][X]).coeff 0=0 := by simp [coeff_C_mul]
  have b1 : (C b*X : K[X][X]).coeff 1=b := by simp [coeff_C_mul]
  exact ⟨by simpa only [coeff_add,coeff_C_zero,b0,add_zero,coeff_zero] using az,
    by simpa only [coeff_add,coeff_C,if_neg one_ne_zero,if_false,b1,zero_add,coeff_zero] using bz⟩

theorem affineEq (f a b c d : K[X]) (h : coord f a b=coord f c d) : a=c ∧ b=d := by
  have d0 : coord f (a-c) (b-d)=0 := by
    unfold coord at *
    simp only [map_sub]
    linear_combination h
  exact ⟨sub_eq_zero.mp (affineZero _ _ _ d0).1,sub_eq_zero.mp (affineZero _ _ _ d0).2⟩

theorem baseInjective (f : K[X]) : Function.Injective (base f) := by
  intro a b h
  exact (affineEq f a 0 b 0 (by simpa [coord] using h)).1

private theorem coordProduct (f a b c d : K[X]) :
    coord f a b*coord f c d=coord f (a*c+b*d*f) (a*d+b*c) := by
  simp only [coord,map_add,_root_.map_mul]
  have e := ordinateEquation f
  linear_combination (base f b)*(base f d)*e

private theorem normDegree (f a b : K[X]) (fd : f.natDegree=5) (bn : b≠0) :
    5≤(a^2-b^2*f).natDegree := by
  have f0 : f≠0 := by intro z; rw [z,natDegree_zero] at fd; omega
  have b2 : (b^2).natDegree=2*b.natDegree := by rw [natDegree_pow]
  have prod : (b^2*f).natDegree=2*b.natDegree+5 := by
    rw [natDegree_mul (pow_ne_zero 2 bn) f0,b2,fd]
  by_cases a0 : a=0
  · rw [a0,zero_pow (by decide),zero_sub,natDegree_neg,prod]
    omega
  have a2 : (a^2).natDegree=2*a.natDegree := by rw [natDegree_pow]
  by_cases h : (a^2).natDegree<(b^2*f).natDegree
  · rw [natDegree_sub_eq_right_of_natDegree_lt h,prod]
    omega
  · have h' : (b^2*f).natDegree<(a^2).natDegree := by omega
    rw [natDegree_sub_eq_left_of_natDegree_lt h']
    omega

private theorem normZero (f a b : K[X]) (fd : f.natDegree=5)
    (zero : a^2-b^2*f=0) : coord f a b=0 := by
  have bn : b=0 := by
    by_contra nz
    have h := normDegree f a b fd nz
    simp [zero] at h
  have an : a=0 := by simpa [bn] using zero
  simp [coord,bn,an]

theorem affineDomain (f : K[X]) (fd : f.natDegree=5) : IsDomain (Affine f) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial (Affine f)).mpr
  refine ⟨⟨?_⟩,AdjoinRoot.nontrivial (equation f) (by rw [equationDegree]; decide)⟩
  intro x y eq
  obtain ⟨a,b,rfl⟩ := affineCoordinates f x
  obtain ⟨c,d,rfl⟩ := affineCoordinates f y
  rw [coordProduct] at eq
  obtain ⟨u,v⟩ := affineZero _ _ _ eq
  have mul : (a^2-b^2*f)*(c^2-d^2*f)=0 := by
    calc
      _ = (a*c+b*d*f)^2-(a*d+b*c)^2*f := by ring
      _ = 0 := by simp [u,v]
  exact (mul_eq_zero.mp mul).imp (normZero _ _ _ fd) (normZero _ _ _ fd)

private theorem coordConstant (f a : K[X]) : coord f a 0=base f a := by simp [coord]

private theorem coordY (f : K[X]) : coord f 0 1=ordinate f := by simp [coord]

private theorem coordAdd (f a b c d : K[X]) :
    coord f a b+coord f c d=coord f (a+c) (b+d) := by
  simp only [coord,map_add]
  ring

private theorem coordSub (f a b c d : K[X]) :
    coord f a b-coord f c d=coord f (a-c) (b-d) := by
  simp only [coord,map_sub]
  ring

private def secondCoefficients (f : K[X]) (I : Ideal (Affine f)) : Ideal K[X] where
  carrier := {b | ∃ a,coord f a b∈I}
  zero_mem' := ⟨0,by simp [coord]⟩
  add_mem' := by
    rintro b d ⟨a,ha⟩ ⟨c,hc⟩
    exact ⟨a+c,coordAdd f a b c d ▸ I.add_mem ha hc⟩
  smul_mem' := by
    rintro a b ⟨c,hc⟩
    have mem := I.mul_mem_left (base f a) hc
    rw [←coordConstant f a,coordProduct] at mem
    exact ⟨a*c,by simpa only [smul_eq_mul,zero_mul,add_zero] using mem⟩

private theorem affineIdealForm (f : K[X]) (fd : f.natDegree=5)
    (I : Ideal (Affine f)) (Inz : I≠⊥) :
    ∃ b u v : K[X], b≠0 ∧ u≠0 ∧ u∣f-v^2 ∧
      I=Ideal.span {base f b}*pair (base f u) (ordinate f-base f v) := by
  let A := I.comap (base f)
  let B := secondCoefficients f I
  obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal A).principal
  obtain ⟨b,hb⟩ := (IsPrincipalIdealRing.principal B).principal
  change A=Ideal.span {a} at ha
  change B=Ideal.span {b} at hb
  have unitsA (t : K[X]) : base f t∈I ↔ a∣t := by
    change t∈A ↔ _
    rw [ha,Ideal.mem_span_singleton]
  have unitsB (t : K[X]) : (∃ c,coord f c t∈I) ↔ b∣t := by
    change t∈B ↔ _
    rw [hb,Ideal.mem_span_singleton]
  have A0 : a≠0 := by
    obtain ⟨x,hx,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Inz
    obtain ⟨t,s,rfl⟩ := affineCoordinates f x
    have mem := I.mul_mem_left (coord f t (-s)) hx
    have norm : coord f t (-s)*coord f t s=base f (t^2-s^2*f) := by
      rw [coordProduct]
      rw [show t*t+(-s)*s*f=t^2-s^2*f by ring,show t*s+(-s)*t=0 by ring,coordConstant]
    rw [norm] at mem
    have div := (unitsA _).mp mem
    intro z
    rw [z,zero_dvd_iff] at div
    exact xn (normZero f t s fd div)
  have ma := (unitsA a).mpr (dvd_refl a)
  obtain ⟨c,mc⟩ := (unitsB b).mpr (dvd_refl b)
  have yA : coord f 0 a∈I := by
    have m := I.mul_mem_left (ordinate f) ma
    rw [←coordY f,←coordConstant f a,coordProduct] at m
    simpa only [zero_mul,mul_zero,zero_add,one_mul,add_zero] using m
  have yC : coord f (b*f) c∈I := by
    have m := I.mul_mem_left (ordinate f) mc
    rw [←coordY f,coordProduct] at m
    simpa only [zero_mul,zero_add,one_mul] using m
  obtain ⟨u,eu⟩ := (unitsB a).mp ⟨0,yA⟩
  obtain ⟨w,ew⟩ := (unitsB c).mp ⟨b*f,yC⟩
  have ud : u≠0 := right_ne_zero_of_mul (eu ▸ A0)
  have bd : b≠0 := left_ne_zero_of_mul (eu ▸ A0)
  have div : u∣f-(-w)^2 := by
    have mw : coord f (w*c) (w*b)∈I := by
      have z := I.mul_mem_left (base f w) mc
      rw [←coordConstant f w,coordProduct] at z
      simpa only [zero_mul,zero_mul,zero_add,add_zero] using z
    have e := I.sub_mem yC mw
    rw [coordSub,show c-w*b=0 by rw [ew]; ring,coordConstant,ew] at e
    obtain ⟨k,ek⟩ := (unitsA _).mp e
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ bd
    linear_combination ek+eu*k
  have H : I=pair (base f a) (coord f c b) := by
    apply le_antisymm
    · intro x mx
      obtain ⟨d,e,rfl⟩ := affineCoordinates f x
      obtain ⟨k,ek⟩ := (unitsB e).mp ⟨d,mx⟩
      have step := I.mul_mem_left (base f k) mc
      rw [←coordConstant f k,coordProduct] at step
      have m := I.sub_mem mx step
      have m' : base f (d-k*c)∈I := by
        rw [show base f (d-k*c)=coord f d e-coord f (k*c+0*b*f) (k*b+0*c) by
          rw [coordSub,ek,mul_comm b k]
          simp [coord]]
        exact m
      obtain ⟨l,el⟩ := (unitsA _).mp m'
      apply Ideal.mem_span_pair.mpr
      refine ⟨base f l,base f k,?_⟩
      rw [←coordConstant f l,←coordConstant f a,←coordConstant f k,coordProduct,coordProduct,coordAdd]
      congr 1
      · linear_combination -el
      · linear_combination -ek
    · exact pairLE _ _ I ma mc
  refine ⟨b,u,-w,bd,ud,div,?_⟩
  rw [H,CantorCurveProduct.scale,eu,ew]
  have e : base f b*(ordinate f-base f (-w))=coord f (b*w) b := by
    simp only [coord,map_neg,_root_.map_mul]
    ring
  rw [←_root_.map_mul,e]

private theorem affineIdealProduct (f : K[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:K[X])) (I : Ideal (Affine f)) (Inz : I≠⊥) :
    ∃ J : Ideal (Affine f), ∃ c≠0, I*J=Ideal.span {c} := by
  obtain ⟨b,u,v,bn,un,⟨Q,eq⟩,form⟩ := affineIdealForm f fd I Inz
  have e : f-v^2=1*Q*u := by rw [eq]; ring
  obtain ⟨_,prod⟩ := CantorReduction.curveReduction (base f) f Q v u 1 (ordinate f)
    sq odd isUnit_one e (ordinateEquation f)
  refine ⟨pair (base f u) (ordinate f+base f v),base f (b*u),?_,?_⟩
  · exact fun z => mul_ne_zero bn un (baseInjective f (z.trans (map_zero _).symm))
  rw [form,mul_assoc,prod,Ideal.span_singleton_mul_span_singleton,_root_.map_mul]

theorem affineDedekind (f : K[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:K[X])) : IsDedekindDomain (Affine f) := by
  letI := affineDomain f fd
  apply (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing (Affine f))).mpr
  intro I Inz
  let A := Affine f
  let F := FractionRing A
  have nz : I.num≠⊥ := fun h => Inz (FractionalIdeal.num_eq_zero_iff.mp h)
  obtain ⟨J,c,cn,eq⟩ := affineIdealProduct f fd sq odd I.num nz
  have ceq := congrArg (fun H : Ideal A => (H : FractionalIdeal A⁰ F)) eq
  simp only [FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_span_singleton] at ceq
  let d := FractionalIdeal.spanSingleton A⁰ (algebraMap A F I.den)
  let e := FractionalIdeal.spanSingleton A⁰ ((algebraMap A F c)⁻¹)
  have denom : d*I=(I.num : FractionalIdeal A⁰ F) :=
    FractionalIdeal.den_mul_self_eq_num' A⁰ F I
  have mapCn : algebraMap A F c≠0 := fun h => cn ((IsFractionRing.injective A F) (h.trans (map_zero _).symm))
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit F).mpr
  apply IsUnit.of_mul_eq_one_right ((J : FractionalIdeal A⁰ F)*d*e)
  calc
    _ = (d*I)*(J : FractionalIdeal A⁰ F)*e := by ac_rfl
    _ = 1 := by
      dsimp only [e]
      rw [denom,ceq,FractionalIdeal.spanSingleton_mul_spanSingleton,
        _root_.mul_inv_cancel₀ mapCn,FractionalIdeal.spanSingleton_one]

private theorem termIdentity (f : K[X]) (fd : f.natDegree=5) (u v a b : K[X])
    (um : u.Monic) (ud : u.natDegree≤2)
    (first : coord f a b∣base f u) (second : coord f a b∣ordinate f-base f v) :
    IsUnit (coord f a b) := by
  obtain ⟨z,zEq⟩ := first
  obtain ⟨e,d,ed⟩ := affineCoordinates f z
  have mulEq : coord f u 0=coord f (a*e+b*d*f) (a*d+b*e) := by
    rw [ed,coordProduct] at zEq
    simpa only [coord,map_zero,zero_mul,add_zero] using zEq
  obtain ⟨eq,cross⟩ := affineEq _ _ _ _ _ mulEq
  have b0 : b=0 := by
    by_contra bn
    have nD := normDegree f a b fd bn
    have hd : a^2-b^2*f∣u^2 := by
      refine ⟨e^2-d^2*f,?_⟩
      linear_combination (u+a*e+b*d*f)*eq-(a*d+b*e)*f*cross
    have d := natDegree_le_of_dvd hd (pow_ne_zero 2 um.ne_zero)
    rw [um.natDegree_pow] at d
    omega
  obtain ⟨z',zEq'⟩ := second
  obtain ⟨e',d',ed'⟩ := affineCoordinates f z'
  rw [ed',coordProduct,b0] at zEq'
  have h : coord f (-v) 1=coord f (a*e') (a*d') := by
    simpa only [coord,map_neg,map_one,one_mul,zero_mul,add_zero,neg_add_eq_sub] using zEq'
  have fact := (affineEq _ _ _ _ _ h).2
  have au : IsUnit a := IsUnit.of_mul_eq_one_right d' ((mul_comm d' a).trans fact.symm)
  rw [b0,coord,map_zero,zero_mul,add_zero]
  exact au.map (base f)

private theorem baseIdealProper (f u v : K[X]) (div : u∣f-v^2)
    (hab : pair (base f u) (ordinate f-base f v)=⊤) : IsUnit u := by
  have mem : (1:Affine f)∈pair (base f u) (ordinate f-base f v) := by
    rw [hab]
    exact Submodule.mem_top
  obtain ⟨s,t,eq⟩ := Ideal.mem_span_pair.mp mem
  obtain ⟨a,b,ab⟩ := affineCoordinates f s
  obtain ⟨c,d,cd⟩ := affineCoordinates f t
  have e : coord f (a*u+c*(-v)+d*1*f) (b*u+c*1+d*(-v))=coord f 1 0 := by
    have first : base f u=coord f u 0 := by simp [coord]
    have second : ordinate f-base f v=coord f (-v) 1 := by simp [coord,neg_add_eq_sub]
    rw [ab,cd,first,second,coordProduct,coordProduct] at eq
    unfold coord at *
    simp only [map_zero,map_one,map_add,_root_.map_mul,zero_mul,add_zero,mul_zero] at eq ⊢
    linear_combination eq
  obtain ⟨left,right⟩ := affineEq _ _ _ _ _ e
  obtain ⟨Q,Qe⟩ := div
  apply IsUnit.of_mul_eq_one_right (a+b*v+d*Q)
  linear_combination left+right*v-d*Qe

theorem classDegreeZero (f : K[X]) (fd : f.natDegree=5)
    [IsDomain (Affine f)] [IsDedekindDomain (Affine f)] (z : Pair K)
    (m : admissible f z) (small : z.u.natDegree≤2) :
    classOf (base f) (baseInjective f) (ordinate f) z m.1.ne_zero=1 ↔ z.u.natDegree=0 := by
  let I := integralPair (base f) (baseInjective f) (ordinate f) z m.1.ne_zero
  change ClassGroup.mk0 I=1 ↔ z.u.natDegree=0
  rw [ClassGroup.mk0_eq_one_iff I.property]
  constructor
  · intro principal
    obtain ⟨g,he⟩ := principal.principal
    change (I : Ideal (Affine f))=Ideal.span {g} at he
    obtain ⟨a,b,zEq⟩ := affineCoordinates f g
    have m₁ : base f z.u∈(I : Ideal (Affine f)) := first _ _
    have m₂ : ordinate f-base f z.v∈(I : Ideal (Affine f)) := second _ _
    have first : g∣base f z.u := Ideal.mem_span_singleton.mp (he ▸ m₁)
    have second : g∣ordinate f-base f z.v := Ideal.mem_span_singleton.mp (he ▸ m₂)
    rw [zEq] at first second
    have gu := termIdentity f fd z.u z.v a b m.1 small first second
    have top : pair (base f z.u) (ordinate f-base f z.v)=⊤ := by
      change (I : Ideal (Affine f))=⊤
      rw [he,zEq,Ideal.span_singleton_eq_top]
      exact gu
    exact natDegree_eq_zero_of_isUnit (baseIdealProper f z.u z.v m.2 top)
  · intro d
    have h : z.u = 1 := by
      have lc : z.u.coeff 0 = 1 := by simpa only [leadingCoeff, d] using m.1.leadingCoeff
      rw [eq_C_of_natDegree_eq_zero d, lc, map_one]
    have top : (I : Ideal (Affine f))=⊤ := by
      change pair (base f z.u) (ordinate f-base f z.v)=⊤
      rw [h,map_one]
      exact (Ideal.eq_top_iff_one _).mpr (first _ _)
    rw [top]
    infer_instance

private theorem monicResidueDiv (f u v : K[X]) (m : u.Monic) (h : u∣f-v^2) :
    u∣f-(v %ₘ u)^2 := by
  have e := modByMonic_add_div v u
  obtain ⟨b,eb⟩ := h
  refine ⟨b+(v /ₘ u)*(v+(v %ₘ u)),?_⟩
  linear_combination eb-(v+(v %ₘ u))*e

private theorem monicResidueClass (f u v : K[X]) [IsDedekindDomain (Affine f)] (m : u.Monic) :
    classOf (base f) (baseInjective f) (ordinate f) ⟨u,v %ₘ u⟩ m.ne_zero=
      classOf (base f) (baseInjective f) (ordinate f) ⟨u,v⟩ m.ne_zero := by
  unfold classOf
  congr 1
  apply Subtype.ext
  change pair (base f u) (ordinate f-base f (v %ₘ u))=
    pair (base f u) (ordinate f-base f v)
  apply CantorReduction.generator _ _ _ _ (-(base f (v /ₘ u)))
  have e := congrArg (base f) (modByMonic_add_div v u)
  simp only [_root_.map_add,_root_.map_mul] at e
  linear_combination e

private theorem scaledPairIdeal (f c u v : K[X]) (cu : IsUnit c) :
    pair (base f (c*u)) (ordinate f-base f v)=pair (base f u) (ordinate f-base f v) := by
  obtain ⟨d,hd⟩ := cu.exists_left_inv
  have e : base f u=base f d*base f (c*u) := by rw [←map_mul,←mul_assoc,hd,one_mul]
  apply le_antisymm
  · apply pairLE
    · rw [map_mul]
      exact (pair (base f u) (ordinate f-base f v)).mul_mem_left _ (first _ _)
    · exact second _ _
  · apply pairLE
    · rw [e]
      exact (pair (base f (c*u)) (ordinate f-base f v)).mul_mem_left _ (first _ _)
    · exact second _ _

private theorem reduceFieldClass (f : K[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:K[X])) [IsDedekindDomain (Affine f)] (a : Pair K) (ha : admissible f a)
    (va : a.v.degree<a.u.degree) (da : 2<a.u.natDegree) :
    ∃ z : Pair K, ∃ hz : admissible f z, z.v.degree<z.u.degree ∧
      z.u.natDegree<a.u.natDegree ∧
      classOf (base f) (baseInjective f) (ordinate f) z hz.1.ne_zero=
      classOf (base f) (baseInjective f) (ordinate f) a ha.1.ne_zero := by
  obtain ⟨q,qe⟩ := ha.2
  have qn : q≠0 := by
    intro z
    rw [z,mul_zero] at qe
    have nn : a.v^2-1^2*f=0 := by linear_combination -qe
    exact one_ne_zero (affineZero f a.v 1 (normZero f a.v 1 fd nn)).2
  let c := q.leadingCoeff
  have cn : c≠0 := fun h => qn (leadingCoeff_eq_zero.mp h)
  let w := C c⁻¹*q
  have wm : w.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ cn)
  have wq : q=C c*w := by
    rw [show w=C c⁻¹*q from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ cn,map_one,one_mul]
  let z : Pair K := ⟨w,(-a.v) %ₘ w⟩
  have rel : f-a.v^2=C c*a.u*w := by rw [qe,wq]; ring
  have zh : admissible f z := by
    refine ⟨wm,monicResidueDiv f w (-a.v) wm ?_⟩
    refine ⟨C c*a.u,?_⟩
    rw [neg_sq,rel]
    ring
  have vb : a.v.natDegree<a.u.natDegree := by
    by_cases n : a.v=0
    · rw [n,natDegree_zero]
      omega
    · exact natDegree_lt_natDegree n va
  have num := natDegree_sub_le f (a.v^2)
  have sqdeg : (a.v^2).natDegree≤2*a.v.natDegree := natDegree_pow_le
  rw [fd,qe,ha.1.natDegree_mul' qn] at num
  have qd : q.natDegree<a.u.natDegree := num.trans_lt (max_lt (by omega) (by omega)) |> Nat.lt_of_add_lt_add_left
  have wd : w.natDegree≤q.natDegree := by
    change (C c⁻¹*q).natDegree≤_
    exact natDegree_mul_le.trans_eq (by rw [natDegree_C,zero_add])
  refine ⟨z,zh,degree_modByMonic_lt _ wm,wd.trans_lt qd,?_⟩
  exact reduceClass (base f) (baseInjective f) (ordinate f) f sq odd (ordinateEquation f)
    a z ha.1 ⟨zh,Or.inr ⟨c,isUnit_iff_ne_zero.mpr cn,rel,rfl⟩⟩

theorem classReducedExists (f : K[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:K[X])) [IsDedekindDomain (Affine f)] (x : ClassGroup (Affine f)) :
    ∃ z : Pair K, ∃ hz : admissible f z, z.reduced ∧
      classOf (base f) (baseInjective f) (ordinate f) z hz.1.ne_zero=x := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  have nz : (I : Ideal (Affine f))≠⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  obtain ⟨b,u,v,bn,un,div,eq⟩ := affineIdealForm f fd I nz
  let c := u.leadingCoeff
  have cn : c≠0 := fun h => un (leadingCoeff_eq_zero.mp h)
  let U := C c⁻¹*u
  have um : U.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ cn)
  have uas : u=C c*U := by
    rw [show U=C c⁻¹*u from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ cn,map_one,one_mul]
  have now : U∣f-v^2 := (dvd_mul_left U (C c)).trans (uas ▸ div)
  have first : classOf (base f) (baseInjective f) (ordinate f) ⟨U,v⟩ um.ne_zero=ClassGroup.mk0 I := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨base f b,1,fun h => bn (baseInjective f (h.trans (map_zero _).symm)),one_ne_zero,?_⟩
    change Ideal.span {base f b}*pair (base f U) (ordinate f-base f v)=Ideal.span {(1:Affine f)}*(I : Ideal (Affine f))
    rw [Ideal.span_singleton_one,Ideal.top_mul,eq,uas,scaledPairIdeal f _ _ _ ((isUnit_iff_ne_zero.mpr cn).map C)]
  let init : Pair K := ⟨U,v %ₘ U⟩
  have good : admissible f init := ⟨um,monicResidueDiv f U v um now⟩
  have smallV : init.v.degree < init.u.degree := degree_modByMonic_lt _ um
  have fit : classOf (base f) (baseInjective f) (ordinate f) init good.1.ne_zero=ClassGroup.mk0 I :=
    (monicResidueClass f U v um).trans first
  have descend (d : ℕ) : ∀ a : Pair K, ∀ ha : admissible f a,
      a.v.degree<a.u.degree → a.u.natDegree=d →
      ∃ z : Pair K, ∃ hz : admissible f z, z.reduced ∧
      classOf (base f) (baseInjective f) (ordinate f) z hz.1.ne_zero=
      classOf (base f) (baseInjective f) (ordinate f) a ha.1.ne_zero := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a ha va da
      by_cases small : a.u.natDegree≤2
      · exact ⟨a,ha,⟨small,va⟩,rfl⟩
      obtain ⟨b,hb,vb,db,eb⟩ := reduceFieldClass f fd sq odd a ha va (lt_of_not_ge small)
      obtain ⟨z,hz,zr,ez⟩ := ih b.u.natDegree (da ▸ db) b hb vb rfl
      exact ⟨z,hz,zr,ez.trans eb⟩
  obtain ⟨z,hz,zr,ez⟩ := descend init.u.natDegree init good smallV rfl
  exact ⟨z,hz,zr,ez.trans fit⟩

private def conjugation (f : K[X]) : Affine f→+*Affine f :=
  AdjoinRoot.lift (base f) (-ordinate f) (by
    simp only [equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,neg_sq,ordinateEquation,sub_self])

private theorem conjugationBase (f a : K[X]) : conjugation f (base f a)=base f a :=
  AdjoinRoot.lift_of _

private theorem conjugationY (f : K[X]) : conjugation f (ordinate f)=-ordinate f :=
  AdjoinRoot.lift_root _

private theorem conjugationCoord (f a b : K[X]) :
    conjugation f (coord f a b)=coord f a (-b) := by
  simp only [coord,map_add,_root_.map_mul,conjugationBase,conjugationY,map_neg,mul_neg,neg_mul]

private theorem conjugationIdeal (f u v : K[X]) :
    Ideal.map (conjugation f) (pair (base f u) (ordinate f-base f v))=
      pair (base f u) (ordinate f+base f v) := by
  have sign : -ordinate f-base f v=-(ordinate f+base f v) := by ring
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply pairLE
    · change conjugation f (base f u)∈pair (base f u) (ordinate f+base f v)
      rw [conjugationBase]
      exact first _ _
    · change conjugation f (ordinate f-base f v)∈pair (base f u) (ordinate f+base f v)
      rw [map_sub,conjugationY,conjugationBase,sign]
      exact (pair (base f u) (ordinate f+base f v)).neg_mem (second _ _)
  · apply pairLE
    · have z := Ideal.mem_map_of_mem (conjugation f) (first (base f u) (ordinate f-base f v))
      rwa [conjugationBase] at z
    · have z := Ideal.mem_map_of_mem (conjugation f) (second (base f u) (ordinate f-base f v))
      rw [map_sub,conjugationY,conjugationBase,sign] at z
      have hz := (Ideal.map (conjugation f) (pair (base f u) (ordinate f-base f v))).neg_mem z
      simpa only [neg_neg] using hz

private theorem conjugationProduct (f u v : K[X]) (sf : Squarefree f) (odd : IsUnit (2:K[X]))
    (dv : u∣f-v^2) :
    pair (base f u) (ordinate f-base f v)*pair (base f u) (ordinate f+base f v)=
      Ideal.span {base f u} := by
  obtain ⟨q,e⟩ := dv
  exact (CantorReduction.curveReduction (base f) f q v u 1 (ordinate f) sf odd isUnit_one
    (by simpa [mul_comm] using e) (ordinateEquation f)).2

private theorem coeffSpanMul (f b u v : K[X]) :
    secondCoefficients f (Ideal.span {base f b}*pair (base f u) (ordinate f-base f v))=
      Ideal.span {b} := by
  apply le_antisymm
  · rintro d ⟨c,hc⟩
    obtain ⟨z,_hz,e⟩ := Ideal.mem_span_singleton_mul.mp hc
    obtain ⟨r,s,rfl⟩ := affineCoordinates f z
    rw [←coordConstant f b,coordProduct] at e
    have t := (affineEq _ _ _ _ _ e).2
    apply Ideal.mem_span_singleton.mpr
    exact ⟨s,by simpa using t.symm⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    refine ⟨-b*v,Ideal.mem_span_singleton_mul.mpr ⟨ordinate f-base f v,second _ _,?_⟩⟩
    rw [show ordinate f-base f v=coord f (-v) 1 by simp [coord,neg_add_eq_sub],
      ←coordConstant f b,coordProduct]
    congr 1 <;> ring

private theorem baseMemPair (f u v h : K[X]) (dv : u∣f-v^2) :
    base f h∈pair (base f u) (ordinate f-base f v) ↔ u∣h := by
  constructor
  · intro m
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp m
    obtain ⟨A,B,rfl⟩ := affineCoordinates f a
    obtain ⟨C,D,rfl⟩ := affineCoordinates f b
    rw [←coordConstant f u,show ordinate f-base f v=coord f (-v) 1 by simp [coord,neg_add_eq_sub],
      coordProduct,coordProduct,coordAdd,←coordConstant f h] at e
    obtain ⟨le,re⟩ := affineEq _ _ _ _ _ e
    obtain ⟨q,eq⟩ := dv
    refine ⟨A+B*v+D*q,?_⟩
    linear_combination -le-v*re+D*eq
  · rintro ⟨c,rfl⟩
    rw [map_mul,mul_comm]
    exact (pair (base f u) (ordinate f-base f v)).mul_mem_left _ (first _ _)

theorem classReducedUnique (f : K[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:K[X])) [IsDedekindDomain (Affine f)] (a b : Pair K)
    (ha : admissible f a) (hb : admissible f b) (ar : a.reduced) (br : b.reduced)
    (h : classOf (base f) (baseInjective f) (ordinate f) a ha.1.ne_zero=
      classOf (base f) (baseInjective f) (ordinate f) b hb.1.ne_zero) : a=b := by
  let ia := integralPair (base f) (baseInjective f) (ordinate f) a ha.1.ne_zero
  let ib := integralPair (base f) (baseInjective f) (ordinate f) b hb.1.ne_zero
  let b' : Pair K := ⟨b.u,-b.v⟩
  let ib' := integralPair (base f) (baseInjective f) (ordinate f) b' hb.1.ne_zero
  let a' : Pair K := ⟨a.u,-a.v⟩
  let ia' := integralPair (base f) (baseInjective f) (ordinate f) a' ha.1.ne_zero
  let A := Affine f
  have pb : (ib : Ideal A)*(ib' : Ideal A)=Ideal.span {base f b.u} := by
    simpa only [ib,ib',b',integralPair,pairIdeal,map_neg,sub_neg_eq_add] using
      conjugationProduct f b.u b.v sq odd hb.2
  have pa : (ia : Ideal A)*(ia' : Ideal A)=Ideal.span {base f a.u} := by
    simpa only [ia,ia',a',integralPair,pairIdeal,map_neg,sub_neg_eq_add] using
      conjugationProduct f a.u a.v sq odd ha.2
  have kb : ClassGroup.mk0 ib=(ClassGroup.mk0 ib')⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,fun g => hb.1.ne_zero (baseInjective f (g.trans (map_zero _).symm)),pb⟩
  obtain ⟨g,_,ge⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp (h.trans kb :
    ClassGroup.mk0 ia=(ClassGroup.mk0 ib')⁻¹)
  change (ia : Ideal A)*(ib' : Ideal A)=Ideal.span {g} at ge
  have ga : (ia' : Ideal A)*(ib : Ideal A)=Ideal.span {conjugation f g} := by
    have e := congrArg (Ideal.map (conjugation f)) ge
    simp only [Ideal.map_mul,Ideal.map_span,Set.image_singleton] at e
    have ca : Ideal.map (conjugation f) (ia : Ideal A)=ia' := by
      simpa only [ia,ia',a',integralPair,pairIdeal,map_neg,sub_neg_eq_add] using conjugationIdeal f a.u a.v
    have cb : Ideal.map (conjugation f) (ib' : Ideal A)=ib := by
      simpa only [ib,ib',b',integralPair,pairIdeal,map_neg,←sub_eq_add_neg] using conjugationIdeal f b.u (-b.v)
    rwa [ca,cb] at e
  have normEq : Ideal.span {g*conjugation f g}=Ideal.span {base f (a.u*b.u)} := by
    rw [←Ideal.span_singleton_mul_span_singleton,←ge,←ga,map_mul,
      ←Ideal.span_singleton_mul_span_singleton,←pa,←pb]
    ac_rfl
  obtain ⟨c,d,gEq⟩ := affineCoordinates f g
  have norm : g*conjugation f g=base f (c^2-d^2*f) := by
    rw [gEq,conjugationCoord,coordProduct,
      show c*(-d)+d*c=0 by ring,coordConstant,show c*c+d*(-d)*f=c^2-d^2*f by ring]
  rw [norm] at normEq
  have inorm : base f (a.u*b.u)∈Ideal.span {base f (c^2-d^2*f)} :=
    normEq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨s,se⟩ := Ideal.mem_span_singleton.mp inorm
  obtain ⟨C,D,rfl⟩ := affineCoordinates f s
  rw [←coordConstant f (a.u*b.u),←coordConstant f (c^2-d^2*f),coordProduct] at se
  have e := (affineEq _ _ _ _ _ se).1
  have dvd : c^2-d^2*f∣a.u*b.u := ⟨C,by simpa only [zero_mul,add_zero] using e⟩
  have d0 : d=0 := by
    by_contra dz
    have lo := normDegree f c d fd dz
    have hi := natDegree_le_of_dvd dvd (mul_ne_zero ha.1.ne_zero hb.1.ne_zero)
    rw [ha.1.natDegree_mul hb.1] at hi
    have da := ar.1
    have db := br.1
    omega
  have g0 : g=base f c := by rw [gEq,d0,coordConstant]
  have scaleEq : Ideal.span {base f b.u}*(ia : Ideal A)=Ideal.span {base f c}*(ib : Ideal A) := by
    rw [←pb,←g0,←ge]
    ac_rfl
  have unscale : Ideal.span {b.u}=Ideal.span {c} := by
    have ce := congrArg (secondCoefficients f) scaleEq
    exact (coeffSpanMul f b.u a.u a.v).symm.trans (ce.trans (coeffSpanMul f c b.u b.v))
  have mapE := congrArg (Ideal.map (base f)) unscale
  simp only [Ideal.map_span,Set.image_singleton] at mapE
  rw [←mapE] at scaleEq
  have nz : (Ideal.span {base f b.u}:Ideal A)≠0 := by
    intro z
    have mem : base f b.u∈Ideal.span {base f b.u} := Ideal.subset_span (Set.mem_singleton _)
    rw [z] at mem
    exact hb.1.ne_zero (baseInjective f (((Ideal.mem_bot).mp mem).trans (map_zero _).symm))
  have same : (ia : Ideal A)=(ib : Ideal A) := mul_left_cancel₀ nz scaleEq
  have ab : a.u∣b.u := by
    apply (baseMemPair f a.u a.v b.u ha.2).mp
    change base f b.u∈(ia : Ideal A)
    rw [same]
    exact first _ _
  have ba : b.u∣a.u := by
    apply (baseMemPair f b.u b.v a.u hb.2).mp
    change base f a.u∈(ib : Ideal A)
    rw [←same]
    exact first _ _
  obtain ⟨q,qe⟩ := ab
  have qm : q.Monic := ha.1.of_mul_monic_left (qe ▸ hb.1)
  have du : a.u=b.u := by
    have h := natDegree_le_of_dvd ba ha.1.ne_zero
    rw [qe,ha.1.natDegree_mul qm] at h
    have q0 : q.natDegree=0 := by omega
    have q1 : q = 1 := by
      have lc : q.coeff 0 = 1 := by simpa only [leadingCoeff, q0] using qm.leadingCoeff
      rw [eq_C_of_natDegree_eq_zero q0, lc, map_one]
    rw [qe,q1,mul_one]
  have vm : base f (a.v-b.v)∈(ib : Ideal A) := by
    rw [map_sub,show base f a.v-base f b.v=(ordinate f-base f b.v)-(ordinate f-base f a.v) by ring]
    exact (ib : Ideal A).sub_mem (second _ _) (same ▸ (show ordinate f-base f a.v∈(ia : Ideal A) from second _ _))
  have vdiv := (baseMemPair f b.u b.v (a.v-b.v) hb.2).mp vm
  have ve := modByMonic_eq_of_dvd_sub hb.1 vdiv
  rw [(modByMonic_eq_self_iff hb.1).mpr (du ▸ ar.2),
    (modByMonic_eq_self_iff hb.1).mpr br.2] at ve
  cases a
  cases b
  cases du
  cases ve
  rfl

def Reduced (f : K[X]) := {z : Pair K // admissible f z ∧ z.reduced}

private theorem pairEq (a b : Pair K) (u : a.u=b.u) (v : a.v=b.v) : a=b := by
  cases a
  cases b
  simp_all

def reducedClassEquivalence (f : K[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:K[X])) [IsDedekindDomain (Affine f)] : Reduced f ≃ ClassGroup (Affine f) :=
  Equiv.ofBijective (fun z => classOf (base f) (baseInjective f) (ordinate f) z.1 z.2.1.1.ne_zero)
    ⟨fun a b eq => Subtype.ext (classReducedUnique f fd sq odd a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 eq),
      fun c => by obtain ⟨z,hz,zr,e⟩ := classReducedExists f fd sq odd c; exact ⟨⟨z,hz,zr⟩,e⟩⟩

theorem reducedFinite [Finite K] (f : K[X]) : Finite (Reduced f) := by
  let encode (z : Reduced f) : (Fin 3→K) × (Fin 2→K) := (fun i => z.1.u.coeff i,fun i => z.1.v.coeff i)
  have tight (z : Reduced f) : z.1.u.degree<(3:ℕ) ∧ z.1.v.degree<(2:ℕ) := by
    have u : z.1.u.degree≤(2:ℕ) := degree_le_of_natDegree_le z.2.2.1
    exact ⟨u.trans_lt (by decide),z.2.2.2.trans_le u⟩
  apply Finite.of_injective encode
  intro a b eq
  apply Subtype.ext
  have u := congrArg Prod.fst eq
  have v := congrArg Prod.snd eq
  have ue := (CoefficientFibres.packPolynomial 3 a.1.u (tight a).1).symm.trans
    ((congrArg CoefficientFibres.pack u).trans (CoefficientFibres.packPolynomial 3 b.1.u (tight b).1))
  have ve := (CoefficientFibres.packPolynomial 2 a.1.v (tight a).2).symm.trans
    ((congrArg CoefficientFibres.pack v).trans (CoefficientFibres.packPolynomial 2 b.1.v (tight b).2))
  exact pairEq _ _ ue ve

theorem affineClassFinite [Finite K] (f : K[X]) (fd : f.natDegree=5) (sq : Squarefree f)
    (odd : IsUnit (2:K[X])) [IsDedekindDomain (Affine f)] : Finite (ClassGroup (Affine f)) := by
  letI := reducedFinite f
  exact Finite.of_equiv (Reduced f) (reducedClassEquivalence f fd sq odd)

open GenusTwoCompositeDraw GuardedCantorSetup GuardedCantorScalar GuardedCantorSpecialize

def model {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (sq : Squarefree f)
    (odd : IsUnit (2:ZMod p)) : GuardedCantorScalar.Curve f (Affine f) :=
  ⟨base f,baseInjective f,ordinate f,ordinateEquation f,sq,by
    have o := odd.map (C : ZMod p→+*(ZMod p)[X])
    simpa only [map_ofNat] using o⟩

theorem selfComponent {p : ℕ} [NeZero p] (x : Tape p) : component (dvd_refl p) x=x := by
  funext i
  change red (dvd_refl p) (x i)=x i
  rw [redVal,ZMod.natCast_zmod_val]

def acceptedInput {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]
    (x : Tape p) (hx : fieldValid x) : GuardedCantorEndpoint.Input p :=
  makeInput x (isUnit_iff_ne_zero.mpr hx.1)

theorem acceptedCurve {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]
    (x : Tape p) (hx : fieldValid x) :
    Squarefree ((acceptedInput x hx).f.map (red (dvd_refl p))) := by
  have e := (scaledSpecialization (dvd_refl p) x (isUnit_iff_ne_zero.mpr hx.1)).1
  rw [selfComponent] at e
  unfold acceptedInput
  rw [e]
  exact scaledSquarefree (isUnit_iff_ne_zero.mpr hx.1) 4 hx.2.1

theorem acceptedDedekind {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]
    (x : Tape p) (hx : fieldValid x) (odd : IsUnit (2:ZMod p)) :
    IsDedekindDomain (Affine ((acceptedInput x hx).f.map (red (dvd_refl p)))) := by
  let a := acceptedInput x hx
  apply affineDedekind _ ((a.monic.natDegree_map _).trans a.degree) (acceptedCurve x hx)
  simpa only [map_ofNat] using odd.map (C : ZMod p→+*(ZMod p)[X])

theorem localFlagClass {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]
    (x : Tape p) (hx : fieldValid x) (odd : IsUnit (2:ZMod p)) (ks : List ℕ)
    [IsDedekindDomain (Affine ((acceptedInput x hx).f.map (red (dvd_refl p))))] :
    localFlag ks x=some (decide ((fieldClass (dvd_refl p)
      (model _ (acceptedCurve x hx) odd)
      (makeInputGoodAt (dvd_refl p) x (isUnit_iff_ne_zero.mpr hx.1)))^ks.prod=1)) := by
  let a := acceptedInput x hx
  let f := a.f.map (red (dvd_refl p))
  let C := model f (acceptedCurve x hx) odd
  have ha : GoodAt (dvd_refl p) a.f a.point :=
    makeInputGoodAt (dvd_refl p) x (isUnit_iff_ne_zero.mpr hx.1)
  have law := stagesSound (dvd_refl p) a.f C a.monic a.degree ks ha
  unfold localFlag
  rw [dif_pos hx]
  change (match stages a.f ks a.point with
    | .ok z => some (decide (z.u.natDegree=0))
    | _ => none) =some (decide ((fieldClass (dvd_refl p) C ha)^ks.prod=1))
  generalize e : stages a.f ks a.point=r at law
  cases r with
  | invalid => exact law.elim
  | factor d =>
    have dp : proper p d := law
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp dp.2.2 with e | e
    · exact (ne_of_gt dp.1 e).elim
    · exact (ne_of_lt dp.2.1 e).elim
  | ok z =>
    obtain ⟨hz,ez⟩ := law
    have fd : f.natDegree=5 := (a.monic.natDegree_map _).trans a.degree
    have zdeg : (z.map (red (dvd_refl p))).u.natDegree=z.u.natDegree :=
      hz.monic.natDegree_map _
    have test := classDegreeZero f fd _ hz.valid (zdeg.trans_le hz.reduced.1)
    change fieldClass (dvd_refl p) C hz=1 ↔ (z.map (red (dvd_refl p))).u.natDegree=0 at test
    rw [ez,zdeg] at test
    by_cases g : z.u.natDegree=0
    · simp [g,test.mpr g]
    · simp [g,mt test.mp g]

def classFlag {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]
    (x : Tape p) (hx : fieldValid x) (odd : IsUnit (2:ZMod p)) (ks : List ℕ) : Bool := by
  letI := acceptedDedekind x hx odd
  exact decide ((fieldClass (dvd_refl p) (model _ (acceptedCurve x hx) odd)
    (makeInputGoodAt (dvd_refl p) x (isUnit_iff_ne_zero.mpr hx.1)))^ks.prod=1)

theorem localFlagClassExact {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]
    (x : Tape p) (hx : fieldValid x) (odd : IsUnit (2:ZMod p)) (ks : List ℕ) :
    localFlag ks x=some (classFlag x hx odd ks) := by
  letI := acceptedDedekind x hx odd
  exact localFlagClass x hx odd ks

#print axioms affineCoordinates
#print axioms baseInjective
#print axioms affineDomain
#print axioms affineDedekind
#print axioms classDegreeZero
#print axioms classReducedExists
#print axioms classReducedUnique
#print axioms reducedClassEquivalence
#print axioms affineClassFinite
#print axioms localFlagClass
#print axioms localFlagClassExact

end GuardedCantorAffine
