module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Astra 6.2. Regularity at the affine preimages rules out a finite
denominator of the descended chord norm. The branch with ordinate zero
uses the simple root of the cubic and cancellation in a domain. -/
noncomputable section
namespace EllipticVeluAffineDescent
open Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 8500000

universe u
variable {K : Type u} [Field K]

/-- The pulled abscissa, ordinate and chord norm in a domain where
evaluation at one affine preimage is defined. -/
structure LocalValue (S P Q D : K[X]) (u v : K) where
  R : Type u
  [comm : CommRing R]
  [domain : IsDomain R]
  ground : K→+*R
  specialize : R→+*K
  constants : ∀ a,specialize (ground a)=a
  x : R
  y : R
  f : R
  x_value : specialize x=u
  y_value : specialize y=v
  y_nonzero : y≠0
  curve : y^2=S.eval₂ ground x
  expression : D.eval₂ ground x*f=P.eval₂ ground x+y*Q.eval₂ ground x

attribute [instance] LocalValue.comm LocalValue.domain

variable {S P Q D : K[X]} {u v : K}

private abbrev pol (L : LocalValue S P Q D u v) : K[X]→+*L.R :=
  eval₂RingHom L.ground L.x

private theorem eval_specialize (L : LocalValue S P Q D u v) (F : K[X]) :
    L.specialize (pol L F)=F.eval u := by
  refine Polynomial.induction_on' F (fun F H f h=>?_) (fun n a=>?_)
  · rw [map_add,map_add,eval_add,f,h]
  · rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,eval_mul,eval_pow,eval_X,eval_C]
    simp only [pol,coe_eval₂RingHom,eval₂_C,eval₂_X,L.constants,L.x_value]

theorem at_root (L : LocalValue S P Q D u v) (root : D.eval u=0) :
    P.eval u+v*Q.eval u=0 := by
  have e := congrArg L.specialize L.expression
  change L.specialize ((pol L D)*L.f)=L.specialize (pol L P+L.y*pol L Q) at e
  rw [map_mul,map_add,map_mul,eval_specialize,eval_specialize,eval_specialize,L.y_value,root,zero_mul] at e
  exact e.symm

theorem at_branch (L : LocalValue S P Q D u 0) (rootD : D.eval u=0)
    (rootS : S.eval u=0) (simple : (derivative S).eval u≠0) : Q.eval u=0 := by
  have rootP : P.eval u=0 := by simpa only [zero_mul,add_zero] using at_root L rootD
  obtain ⟨P₁,pEq⟩ := dvd_iff_isRoot.mpr rootP
  obtain ⟨D₁,dEq⟩ := dvd_iff_isRoot.mpr rootD
  obtain ⟨S₁,sEq⟩ := dvd_iff_isRoot.mpr rootS
  have s₁ : S₁.eval u≠0 := by
    rw [sEq,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at simple
    exact simple
  let m := L.x-L.ground u
  have factored (F R : K[X]) (e : F=(X-C u)*R) : pol L F=m*pol L R := by
    rw [e,map_mul,map_sub]
    simp only [pol,coe_eval₂RingHom,eval₂_X,eval₂_C,m]
  have h := L.expression
  change pol L D*L.f=pol L P+L.y*pol L Q at h
  rw [factored P P₁ pEq,factored D D₁ dEq] at h
  have prod : L.y*pol L Q=m*(pol L D₁*L.f-pol L P₁) := by linear_combination -h
  have c := L.curve
  change L.y^2=pol L S at c
  rw [factored S S₁ sEq] at c
  have cancel : pol L Q*pol L S₁=L.y*(pol L D₁*L.f-pol L P₁) := by
    apply mul_left_cancel₀ L.y_nonzero
    calc
      _ = (L.y*pol L Q)*pol L S₁ := by ring
      _ = (m*pol L S₁)*(pol L D₁*L.f-pol L P₁) := by rw [prod]; ring
      _ = _ := by rw [←c]; ring
  have ev := congrArg L.specialize cancel
  simp only [map_mul,eval_specialize,L.y_value,zero_mul] at ev
  exact (mul_eq_zero.mp ev).resolve_right s₁

/-- A reduced denominator is a unit if the descended function has an
evaluation at a preimage of each affine point of the target cubic. -/
theorem denominator_unit [IsAlgClosed K] (two : (2:K)≠0)
    (simple : ∀ u,S.eval u=0 → (derivative S).eval u≠0)
    (reduced : ∀ u,D.eval u=0 → ¬(P.eval u=0 ∧ Q.eval u=0))
    (hasValue : ∀ u v,v^2=S.eval u → Nonempty (LocalValue S P Q D u v)) :
    IsUnit D := by
  by_contra bad
  have dp : D.degree≠0 := fun e=>bad (isUnit_iff_degree_eq_zero.mpr e)
  obtain ⟨u,root⟩ := IsAlgClosed.exists_root D dp
  change D.eval u=0 at root
  obtain ⟨v,sq⟩ := IsAlgClosed.exists_pow_nat_eq (S.eval u) (by decide : 0<2)
  apply reduced u root
  by_cases v0 : v=0
  · subst v
    obtain ⟨L⟩ := hasValue u 0 sq
    have rootS : S.eval u=0 := by simpa only [zero_pow (by decide : 2≠0)] using sq.symm
    exact ⟨by simpa only [zero_mul,add_zero] using at_root L root,
      at_branch L root rootS (simple u rootS)⟩
  · obtain ⟨plus⟩ := hasValue u v sq
    obtain ⟨minus⟩ := hasValue u (-v) (by rwa [neg_sq])
    have a := at_root plus root
    have b := at_root minus root
    have z : 2*v*Q.eval u=0 := by linear_combination a-b
    have qz : Q.eval u=0 := (mul_eq_zero.mp z).resolve_left (mul_ne_zero two v0)
    rw [qz,mul_zero,add_zero] at a
    exact ⟨a,qz⟩

section Addition
variable {E E' : Type*} [AddCommGroup E] [AddCommGroup E'] [Infinite E]

/-- A chord identity checked off a finite set for each fixed nonkernel
point suffices for all pairs. The kernel and zero-sum cases use coset
invariance and negation. -/
theorem add_of_cofinite (f : E→E') (G : AddSubgroup E)
    (zeros : ∀ P∈G,f P=0) (coset : ∀ P Q,Q∈G → f (P+Q)=f P)
    (odd : ∀ P,f (-P)= -f P)
    (chord : ∀ Q∉G,∃ bad : Set E,bad.Finite ∧ ∀ P∉bad,f (P+Q)=f P+f Q) :
    ∀ P Q,f (P+Q)=f P+f Q := by
  intro P Q
  by_cases hp : P∈G
  · rw [add_comm P Q,coset _ _ hp,zeros _ hp,zero_add]
  by_cases hq : Q∈G
  · rw [coset _ _ hq,zeros _ hq,add_zero]
  by_cases hsum : P+Q∈G
  · have e : -P+(P+Q)=Q := by abel
    have opp := coset (-P) (P+Q) hsum
    rw [e,odd] at opp
    rw [zeros _ hsum,opp,←sub_eq_add_neg,sub_self]
  obtain ⟨badP,pFinite,pLaw⟩ := chord P hp
  obtain ⟨badQ,qFinite,qLaw⟩ := chord Q hq
  obtain ⟨badSum,sumFinite,sumLaw⟩ := chord (P+Q) hsum
  have pre : ((fun R : E=>R+P) ⁻¹' badQ).Finite :=
    Set.Finite.preimage (fun _ _ _ _ e=>add_right_cancel e) qFinite
  obtain ⟨R,outside⟩ := ((pFinite.union pre).union sumFinite).infinite_compl.nonempty
  have p : R∉badP := fun e=>outside (Or.inl (Or.inl e))
  have q : R+P∉badQ := fun e=>outside (Or.inl (Or.inr e))
  have s : R∉badSum := fun e=>outside (Or.inr e)
  apply add_left_cancel (a:=f R)
  calc
    _ = f (R+(P+Q)) := (sumLaw R s).symm
    _ = f ((R+P)+Q) := by rw [add_assoc]
    _ = f (R+P)+f Q := qLaw (R+P) q
    _ = _ := by rw [pLaw R p,add_assoc]

end Addition

section Chord
open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

/-- Three affine points on the descended line give its native addition
identity when their abscissas are distinct. -/
theorem third_chord {W : WeierstrassCurve.Affine K} {x₁ x₂ x₃ y₁ y₂ y₃ m c : K}
    (p₁ : W.Nonsingular x₁ y₁) (p₂ : W.Nonsingular x₂ y₂) (p₃ : W.Nonsingular x₃ y₃)
    (dist₁₂ : x₁≠x₂) (dist₃₁ : x₃≠x₁) (dist₃₂ : x₃≠x₂)
    (line₁ : y₁=m*x₁+c) (line₂ : y₂=m*x₂+c) (line₃ : y₃=m*x₃+c) :
    Point.some _ _ p₁+Point.some _ _ p₂= -Point.some _ _ p₃ := by
  have slope : W.slope x₁ x₂ y₁ y₂=m := by
    rw [slope_of_X_ne dist₁₂,line₁,line₂]
    apply (div_eq_iff (sub_ne_zero.mpr dist₁₂)).mpr
    ring
  have atThird : m*(x₃-x₁)+y₁=y₃ := by rw [line₁,line₃]; ring
  have eval : (W.addPolynomial x₁ y₁ m).eval x₃=0 := by
    simp only [addPolynomial,polynomial,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,linePolynomial,
      atThird]
    linear_combination (W.equation_iff' x₃ y₃).mp p₃.1
  rw [←slope,addPolynomial_slope p₁.1 p₂.1 (fun e=>(dist₁₂ e.1).elim)] at eval
  simp only [eval_neg,eval_mul,eval_sub,eval_X,eval_C,neg_eq_zero] at eval
  have e : x₃=W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp eval).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr dist₃₁) (sub_ne_zero.mpr dist₃₂))
  rw [Point.add_of_X_ne' dist₁₂,neg_inj,Point.some.injEq]
  refine ⟨e.symm,?_⟩
  rw [negAddY,←e,slope]
  exact atThird

end Chord

end EllipticVeluAffineDescent
set_option linter.hashCommand false in
#print axioms EllipticVeluAffineDescent.denominator_unit
set_option linter.hashCommand false in
#print axioms EllipticVeluAffineDescent.add_of_cofinite
set_option linter.hashCommand false in
#print axioms EllipticVeluAffineDescent.third_chord
