module
public import GenusWeilQuartic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
@[expose] public section

/-! Astra 6.2. The two quadratic factors of the actual Weil quartic over
the trace field and the two conjugate quartic subfields of its splitting field. -/
noncomputable section
namespace GenusWeilConjugateGeometry
open Polynomial GenusWeilQuartic
open scoped Polynomial ComplexConjugate

abbrev Closure (p : ℕ) (a b : ℤ) := (Quartic p a b).SplittingField
abbrev Roots (p : ℕ) (a b : ℤ) := (Quartic p a b).rootSet (Closure p a b)

def tracePolynomial (a b : ℤ) : ℚ[X] := X^2-C (a:ℚ)*X+C (b:ℚ)

theorem rational_quartic_degree (p : ℕ) (a b : ℤ) : (Quartic p a b).natDegree = 4 := by
  rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)]
  exact (monicQuartic p a b).2

private theorem quartic_eval {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (p : ℕ) (a b : ℤ) (z : E) :
    aeval z (Quartic p a b) = (z^2+(p:E))^2-(a:E)*z*(z^2+(p:E))+(b:E)*z^2 := by
  rw [aeval_def, eval₂_map]
  have maps : (algebraMap ℚ E).comp (Int.castRingHom ℚ)=Int.castRingHom E :=
    Subsingleton.elim _ _
  rw [maps]
  simp only [weilPolynomial,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X]
  rw [show (Int.castRingHom E) (p:ℤ)=(p:E) by exact Int.cast_natCast p]
  rfl

variable {p : ℕ} {a b : ℤ}
local notation "E" => Closure p a b

theorem root_eq (x : Roots p a b) :
    ((x:E)^2+(p:E))^2-(a:E)*x.val*((x:E)^2+(p:E))+(b:E)*(x:E)^2=0 := by
  rw [← quartic_eval]
  exact (mem_rootSet.mp x.property).2

theorem root_ne_zero (hp : p ≠ 0) (x : Roots p a b) : (x:E) ≠ 0 := by
  intro h
  have q := root_eq x
  change x.val=0 at h
  simp [h, hp] at q

def rootTrace (x : E) : E := x+(p:E)/x

theorem root_trace_eq (hp : p ≠ 0) (x : Roots p a b) :
    rootTrace (p:=p) x.val ^ 2-(a:E)*rootTrace (p:=p) x.val+(b:E)=0 := by
  have hx := root_ne_zero hp x
  have cross : ((p:E)/x.val)*x.val=p := div_mul_cancel₀ _ hx
  have factor : (x:E)^2+(p:E)=rootTrace (p:=p) x.val*x.val := by
    unfold rootTrace
    rw [add_mul,cross,pow_two]
  have q := root_eq x
  rw [factor] at q
  apply (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 2 hx)
  linear_combination q

theorem equal_trace_iff (hp : p ≠ 0) (x y : Roots p a b) :
    rootTrace (p:=p) y.val = rootTrace (p:=p) x.val ↔
      y.val=x.val ∨ y.val=(p:E)/x.val := by
  have f (z : Roots p a b) : rootTrace (p:=p) z.val*z.val=z.val^2+(p:E) := by
    rw [rootTrace,add_mul,div_mul_cancel₀ _ (root_ne_zero hp z),pow_two]
  constructor
  · intro h
    have h₁ := f y
    rw [h] at h₁
    have n : (y.val-x.val)*(y.val-(p:E)/x.val)=0 := by
      have cross := div_mul_cancel₀ (p:E) (root_ne_zero hp x)
      unfold rootTrace at h₁
      linear_combination -h₁ + cross
    exact (mul_eq_zero.mp n).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (h | h)
    · rw [h]
    · rw [h,rootTrace,rootTrace,div_div_eq_mul_div,mul_comm,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp)]
      ring

theorem distinct_traces [Fact (Irreducible (Quartic p a b))] (hp : p ≠ 0) :
    ∃ x y : Roots p a b, rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val := by
  classical
  have card : Fintype.card (Roots p a b) = 4 := by
    rw [card_rootSet_eq_natDegree (Fact.out : Irreducible (Quartic p a b)).separable
      (SplittingField.splits _), rational_quartic_degree]
  let x : Roots p a b := Classical.choice (Fintype.card_pos_iff.mp (by rw [card]; decide))
  by_contra! h
  let f : Roots p a b → ↥({x.val,(p:E)/x.val} : Finset E) := fun y =>
    ⟨y.val, by simpa using (equal_trace_iff hp x y).mp (h y x)⟩
  have inj : Function.Injective f := fun y z hy => Subtype.ext (congrArg (fun c : ↥({x.val,(p:E)/x.val} : Finset E) => c.val) hy)
  have cap := Fintype.card_le_of_injective f inj
  rw [card,Fintype.card_coe] at cap
  have small : ({x.val,(p:E)/x.val} : Finset E).card ≤ 2 := by
    rcases Finset.card_pair_eq_one_or_two (a:=x.val) (b:=(p:E)/x.val) with h | h <;> omega
  omega

theorem trace_sum (hp : p ≠ 0) (x y : Roots p a b)
    (ne : rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) :
    rootTrace (p:=p) x.val + rootTrace (p:=p) y.val = (a:E) := by
  have h : (rootTrace (p:=p) x.val-rootTrace (p:=p) y.val) *
      (rootTrace (p:=p) x.val+rootTrace (p:=p) y.val-(a:E))=0 := by
    linear_combination root_trace_eq hp x - root_trace_eq hp y
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))

theorem trace_product (hp : p ≠ 0) (x y : Roots p a b)
    (ne : rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) :
    rootTrace (p:=p) x.val * rootTrace (p:=p) y.val = (b:E) := by
  have sum := trace_sum hp x y ne
  have eq := root_trace_eq hp x
  linear_combination rootTrace (p:=p) x.val * sum - eq

open IntermediateField

abbrev traceField (x : Roots p a b) : IntermediateField ℚ E :=
  adjoin ℚ {rootTrace (p:=p) x.val}

abbrev rootField (x : Roots p a b) : IntermediateField ℚ E := adjoin ℚ {x.val}

abbrev relativeRootField (x y : Roots p a b) : IntermediateField (traceField x) E :=
  adjoin (traceField x) {y.val}

theorem root_fields_generate (hp : p ≠ 0) (x y : Roots p a b)
    (ne : rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) : rootField x ⊔ rootField y = ⊤ := by
  let T := rootField x ⊔ rootField y
  have nX : x.val ∈ T := (show rootField x ≤ T from le_sup_left) (mem_adjoin_simple_self ℚ x.val)
  have nY : y.val ∈ T := (show rootField y ≤ T from le_sup_right) (mem_adjoin_simple_self ℚ y.val)
  have nP : (p:E) ∈ T := T.natCast_mem p
  have hgen := ((isSplittingField_iff_intermediateField (K:=ℚ) (L:=E)
    (p:=Quartic p a b)).mp inferInstance).2
  apply top_le_iff.mp
  rw [← hgen, adjoin_le_iff]
  intro z hz
  let r : Roots p a b := ⟨z,hz⟩
  have t : (rootTrace (p:=p) z-rootTrace (p:=p) x.val)*
      (rootTrace (p:=p) z-rootTrace (p:=p) y.val)=0 := by
    linear_combination root_trace_eq hp r - rootTrace (p:=p) z * trace_sum hp x y ne +
      trace_product hp x y ne
  rcases (mul_eq_zero.mp t).imp sub_eq_zero.mp sub_eq_zero.mp with e | e
  · rcases (equal_trace_iff hp x r).mp e with h | h
    · change z = x.val at h
      rw [h]
      exact nX
    · change z = (p:E)/x.val at h
      rw [h]
      exact T.div_mem nP nX
  · rcases (equal_trace_iff hp y r).mp e with h | h
    · change z = y.val at h
      rw [h]
      exact nY
    · change z = (p:E)/y.val at h
      rw [h]
      exact T.div_mem nP nY

theorem trace_le_root (hp : p ≠ 0) (x y : Roots p a b)
    (h : x = y ∨ rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) : traceField x ≤ rootField y := by
  rw [adjoin_le_iff, Set.singleton_subset_iff]
  have mem : rootTrace (p:=p) y.val ∈ rootField y :=
    (rootField y).add_mem (mem_adjoin_simple_self ℚ y.val)
      ((rootField y).div_mem ((rootField y).natCast_mem p) (mem_adjoin_simple_self ℚ y.val))
  rcases h with rfl | ne
  · exact mem
  · have rel : rootTrace (p:=p) x.val = (a:E)-rootTrace (p:=p) y.val := by
      linear_combination trace_sum hp x y ne
    rw [rel]
    exact (rootField y).sub_mem ((rootField y).intCast_mem a) mem

theorem relative_root_restrict (hp : p ≠ 0) (x y : Roots p a b)
    (h : x = y ∨ rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) :
    (relativeRootField x y).restrictScalars ℚ = rootField y := by
  rw [restrictScalars_adjoin_eq_sup, sup_eq_right.mpr (trace_le_root hp x y h)]

theorem relative_root_fields_generate (hp : p ≠ 0) (x y : Roots p a b)
    (ne : rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) :
    relativeRootField x x ⊔ relativeRootField x y = ⊤ := by
  apply restrictScalars_injective ℚ
  rw [← restrictScalars_sup, restrictScalars_top,
    relative_root_restrict hp x x (Or.inl rfl), relative_root_restrict hp x y (Or.inr ne)]
  exact root_fields_generate hp x y ne

theorem root_minpoly [Fact (Irreducible (Quartic p a b))] (y : Roots p a b) :
    minpoly ℚ y.val = Quartic p a b :=
  (minpoly.eq_of_irreducible_of_monic Fact.out (mem_rootSet.mp y.property).2
    ((monicQuartic p a b).1.map _)).symm

theorem root_field_degree [Fact (Irreducible (Quartic p a b))] (y : Roots p a b) :
    Module.finrank ℚ (rootField y) = 4 := by
  rw [adjoin.finrank (IsIntegral.of_finite ℚ y.val), root_minpoly, rational_quartic_degree]

theorem trace_field_degree (traceIrr : Irreducible (tracePolynomial a b)) (hp : p ≠ 0)
    (x : Roots p a b) : Module.finrank ℚ (traceField x) = 2 := by
  have expr : tracePolynomial a b = X^2+(C (-a:ℚ)*X+C (b:ℚ)) := by simp [tracePolynomial, sub_eq_add_neg, add_assoc]
  have low : (C (-a:ℚ)*X+C (b:ℚ) : ℚ[X]).natDegree < 2 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    have hl : (C (-a:ℚ)*X : ℚ[X]).natDegree ≤ 1 := by
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (-(a:ℚ)) 1
    simp only [natDegree_C]
    omega
  have lt : (C (-a:ℚ)*X+C (b:ℚ) : ℚ[X]).natDegree < (X^2:ℚ[X]).natDegree := by simpa using low
  have deg : (tracePolynomial a b).natDegree = 2 := by rw [expr, natDegree_add_eq_left_of_natDegree_lt lt]; simp
  have monic : (tracePolynomial a b).Monic := by
    change (tracePolynomial a b).leadingCoeff = 1
    rw [leadingCoeff,deg,expr,coeff_add,coeff_eq_zero_of_natDegree_lt low,add_zero,coeff_X_pow]
    simp
  have ev : aeval (rootTrace (p:=p) x.val) (tracePolynomial a b) = 0 := by
    simpa [tracePolynomial] using root_trace_eq hp x
  rw [adjoin.finrank (IsIntegral.of_finite ℚ (rootTrace (p:=p) x.val)),
    ← minpoly.eq_of_irreducible_of_monic traceIrr ev monic,deg]

theorem relative_root_degree [Fact (Irreducible (Quartic p a b))]
    (traceIrr : Irreducible (tracePolynomial a b)) (hp : p ≠ 0) (x y : Roots p a b)
    (h : x = y ∨ rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) :
    Module.finrank (traceField x) (relativeRootField x y) = 2 := by
  have r := Module.finrank_mul_finrank ℚ (traceField x) (relativeRootField x y)
  change _ * _ = Module.finrank ℚ ((relativeRootField x y).restrictScalars ℚ) at r
  rw [relative_root_restrict hp x y h, root_field_degree,
    trace_field_degree traceIrr hp x] at r
  omega

theorem octic_geometry [Fact (Irreducible (Quartic p a b))]
    (traceIrr : Irreducible (tracePolynomial a b)) (hp : p ≠ 0)
    (octic : Module.finrank ℚ E = 8) (x y : Roots p a b)
    (ne : rootTrace (p:=p) x.val ≠ rootTrace (p:=p) y.val) :
    Module.finrank (traceField x) E = 4 ∧
    (relativeRootField x x).LinearDisjoint (relativeRootField x y) ∧
    (relativeRootField x x) ⊔ (relativeRootField x y) = ⊤ := by
  have r := Module.finrank_mul_finrank ℚ (traceField x) E
  rw [trace_field_degree traceIrr hp x,octic] at r
  have four : Module.finrank (traceField x) E = 4 := by omega
  have gen := relative_root_fields_generate hp x y ne
  refine ⟨four, IntermediateField.LinearDisjoint.of_finrank_sup ?_, gen⟩
  rw [gen, IntermediateField.finrank_top', four,
    relative_root_degree traceIrr hp x x (Or.inl rfl),
    relative_root_degree traceIrr hp x y (Or.inr ne)]

noncomputable def rootFieldEquiv [Fact (Irreducible (Quartic p a b))] (y : Roots p a b) :
    QuarticField p a b ≃ₐ[ℚ] rootField y := by
  have h : Quartic p a b = minpoly ℚ y.val := (root_minpoly y).symm
  exact (AdjoinRoot.algEquivOfEq _ _ _ h).trans
    (IntermediateField.adjoinRootEquivAdjoin ℚ (IsIntegral.of_finite ℚ y.val))

noncomputable def conjugateRootFields [Fact (Irreducible (Quartic p a b))] (x y : Roots p a b) :
    rootField x ≃ₐ[ℚ] rootField y := (rootFieldEquiv x).symm.trans (rootFieldEquiv y)

instance : NumberField E where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem closure_degree [Fact (Irreducible (Quartic p a b))]
    (traceIrr : Irreducible (tracePolynomial a b)) (hp : p ≠ 0) :
    Module.finrank ℚ E = 4 ∨ Module.finrank ℚ E = 8 := by
  obtain ⟨x,y,ne⟩ := distinct_traces (a:=a) (b:=b) hp
  have bound := IntermediateField.finrank_sup_le (relativeRootField x x) (relativeRootField x y)
  rw [relative_root_fields_generate hp x y ne, IntermediateField.finrank_top',
    relative_root_degree traceIrr hp x x (Or.inl rfl),relative_root_degree traceIrr hp x y (Or.inr ne)] at bound
  have r₁ := Module.finrank_mul_finrank ℚ (traceField x) E
  rw [trace_field_degree traceIrr hp x] at r₁
  have r₂ := Module.finrank_mul_finrank ℚ (rootField x) E
  rw [root_field_degree x] at r₂
  have pos : 0 < Module.finrank ℚ E := Module.finrank_pos
  omega

theorem quadratic_degree (a b : ℚ) : (X^2-C a*X+C b : ℚ[X]).natDegree = 2 := by
  have low : (C (-a)*X+C b : ℚ[X]).natDegree < 2 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    have hl : (C (-a)*X : ℚ[X]).natDegree ≤ 1 := by
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (-a) 1
    simp only [natDegree_C]
    omega
  have lt : (C (-a)*X+C b : ℚ[X]).natDegree < (X^2:ℚ[X]).natDegree := by simpa using low
  rw [show (X^2-C a*X+C b : ℚ[X]) = X^2+(C (-a)*X+C b) by simp [sub_eq_add_neg,add_assoc],
    natDegree_add_eq_left_of_natDegree_lt lt]
  simp

theorem trace_irreducible [Fact (Irreducible (Quartic p a b))] :
    Irreducible (tracePolynomial a b) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simpa only [tracePolynomial,quadratic_degree] using (by decide : (2:ℕ)∈Finset.Icc 1 3)
  intro t ev
  have eq : t^2-(a:ℚ)*t+(b:ℚ)=0 := by simpa [tracePolynomial,Polynomial.IsRoot] using ev
  have mul : t*((a:ℚ)-t)=(b:ℚ) := by linear_combination -eq
  have hC : (C t : ℚ[X])*C ((a:ℚ)-t)=C (b:ℚ) := by rw [← map_mul, mul]
  let Q (u : ℚ) : ℚ[X] := X^2-C u*X+C (p:ℚ)
  have factor : Quartic p a b = Q t * Q ((a:ℚ)-t) := by
    simp only [Quartic,weilPolynomial,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    change (X^2+(p:ℚ[X]))^2-C (a:ℚ)*X*(X^2+(p:ℚ[X]))+C (b:ℚ)*X^2 = Q t * Q ((a:ℚ)-t)
    simp only [Q,map_natCast,map_sub]
    simp only [map_sub] at hC
    linear_combination -X^2*hC
  have unit := (Fact.out : Irreducible (Quartic p a b)).2 factor
  have noUnit (u : ℚ) : ¬ IsUnit (Q u) :=
    Polynomial.not_isUnit_of_natDegree_pos _ (by
      change 0 < (X^2-C u*X+C (p:ℚ) : ℚ[X]).natDegree
      rw [quadratic_degree]; decide)
  exact unit.elim (noUnit _) (noUnit _)

noncomputable def traceFieldEquiv [Fact (Irreducible (tracePolynomial a b))]
    (hp : p ≠ 0) (x : Roots p a b) : AdjoinRoot (tracePolynomial a b) ≃ₐ[ℚ] traceField x := by
  have monic : (tracePolynomial a b).Monic := by
    have expr : tracePolynomial a b = X^2+(C (-a:ℚ)*X+C (b:ℚ)) := by
      simp [tracePolynomial,sub_eq_add_neg,add_assoc]
    have low : (C (-a:ℚ)*X+C (b:ℚ) : ℚ[X]).natDegree < 2 := by
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      have hl : (C (-a:ℚ)*X : ℚ[X]).natDegree ≤ 1 := by
        simpa only [pow_one] using natDegree_C_mul_X_pow_le (-(a:ℚ)) 1
      simp only [natDegree_C]
      omega
    change (tracePolynomial a b).leadingCoeff = 1
    rw [leadingCoeff,show (tracePolynomial a b).natDegree=2 from quadratic_degree _ _,expr,
      coeff_add,coeff_eq_zero_of_natDegree_lt low,add_zero,coeff_X_pow]
    simp
  have ev : aeval (rootTrace (p:=p) x.val) (tracePolynomial a b) = 0 := by
    simpa [tracePolynomial] using root_trace_eq hp x
  exact (AdjoinRoot.algEquivOfEq _ _ _ (minpoly.eq_of_irreducible_of_monic Fact.out ev monic)).trans
    (IntermediateField.adjoinRootEquivAdjoin ℚ (IsIntegral.of_finite ℚ (rootTrace (p:=p) x.val)))

theorem closure_degree_actual [Fact (Irreducible (Quartic p a b))] (hp : p ≠ 0) :
    Module.finrank ℚ E = 4 ∨ Module.finrank ℚ E = 8 :=
  closure_degree (trace_irreducible (p:=p) (a:=a) (b:=b)) hp

open NumberField NumberField.InfinitePlace

theorem closure_signature [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b) (x : Roots p a b) :
    nrRealPlaces E = 0 ∧ 2 * nrComplexPlaces E = Module.finrank ℚ E := by
  let K := QuarticField p a b
  let f : K →ₐ[ℚ] E := (rootField x).val.comp (rootFieldEquiv x).toAlgHom
  letI : Algebra K E := f.toRingHom.toAlgebra
  let : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp (GenusWeilQuartic.signature large box).1
  let : IsTotallyComplex E := isTotallyComplex_of_algebra K E
  exact ⟨IsTotallyComplex.nrRealPlaces_eq_zero E, (IsTotallyComplex.finrank (K:=E)).symm⟩

theorem trace_signature (traceIrr : Irreducible (tracePolynomial a b))
    (hp : p ≠ 0) (bneg : b < 0) (x : Roots p a b) :
    nrRealPlaces (traceField x) = 2 ∧ nrComplexPlaces (traceField x) = 0 := by
  let T := traceField x
  let t : T := ⟨rootTrace (p:=p) x.val, mem_adjoin_simple_self ℚ _⟩
  have eq : t^2-(a:T)*t+(b:T)=0 := by
    apply Subtype.ext
    simpa [t] using root_trace_eq hp x
  letI : IsTotallyReal T := ⟨fun w => by
    let f := w.embedding.toRatAlgHom
    let g := (ComplexEmbedding.conjugate w.embedding).toRatAlgHom
    have v : (f t)^2-(a:ℂ)*f t+(b:ℂ)=0 := by
      simpa using congrArg f eq
    have re := congrArg Complex.re v
    have im := congrArg Complex.im v
    rw [pow_two] at re im
    simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
      zero_mul,sub_zero,Complex.zero_re] at re
    simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
      zero_mul,add_zero,Complex.zero_im] at im
    have factored : (2*(f t).re-(a:ℝ))*(f t).im=0 := by nlinarith only [im]
    have z : (f t).im = 0 := by
      by_contra hz
      have r := (mul_eq_zero.mp factored).resolve_right hz
      have b0 : (b:ℝ) < 0 := by exact_mod_cast bneg
      have ha : (a:ℝ) = 2*(f t).re := by linarith only [r]
      rw [ha] at re
      nlinarith only [re,b0,sq_nonneg (f t).re,sq_nonneg (f t).im]
    have same : g = f := by
      apply adjoin_algHom_ext ℚ
      intro y hy
      obtain rfl : y=rootTrace (p:=p) x.val := Set.mem_singleton_iff.mp hy
      exact Complex.conj_eq_iff_im.mpr z
    apply InfinitePlace.isReal_iff.mpr
    apply ComplexEmbedding.isReal_iff.mpr
    exact congrArg AlgHom.toRingHom same⟩
  exact ⟨(IsTotallyReal.finrank (K:=T)).symm.trans (trace_field_degree traceIrr hp x),
    IsTotallyReal.nrComplexPlaces_eq_zero T⟩

theorem actual_signatures [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b) (x : Roots p a b) :
    nrRealPlaces (traceField x) = 2 ∧ nrComplexPlaces (traceField x) = 0 ∧
    nrRealPlaces E = 0 ∧
    ((Module.finrank ℚ E = 4 ∧ nrComplexPlaces E = 2) ∨
      (Module.finrank ℚ E = 8 ∧ nrComplexPlaces E = 4)) := by
  have hP : (8100:ℝ) ≤ p := by exact_mod_cast large
  have b0 : (b:ℝ) < 0 := by
    have hB := (boxReal box).2.2
    linarith only [hP,hB]
  have bneg : b < 0 := by exact_mod_cast b0
  have hp : p ≠ 0 := by omega
  obtain ⟨rT,cT⟩ := trace_signature (trace_irreducible (p:=p)) hp bneg x
  obtain ⟨rE,cE⟩ := closure_signature large box x
  refine ⟨rT,cT,rE,?_⟩
  rcases closure_degree_actual (a:=a) (b:=b) hp with d | d
  · exact Or.inl ⟨d,by omega⟩
  · exact Or.inr ⟨d,by omega⟩

end GenusWeilConjugateGeometry

#print axioms GenusWeilConjugateGeometry.distinct_traces
#print axioms GenusWeilConjugateGeometry.octic_geometry
#print axioms GenusWeilConjugateGeometry.conjugateRootFields
#print axioms GenusWeilConjugateGeometry.closure_degree
#print axioms GenusWeilConjugateGeometry.closure_signature
#print axioms GenusWeilConjugateGeometry.trace_signature
#print axioms GenusWeilConjugateGeometry.actual_signatures
