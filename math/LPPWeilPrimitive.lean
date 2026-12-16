module

public import LPPQuarticRealSubfield

@[expose] public section

/-! Astra 6.2. The actual surviving quartic has no second quadratic
subfield. The relative discriminant square-class obstruction is used
directly, with no finite permutation-group classification. -/
noncomputable section
namespace LPPWeilPrimitive
open Polynomial LPPWeilBox LPPTraceField LPPQuarticRealSubfield LPPWeilFieldModel
open LPPWeilIrreducible LPPIntegralFrobenius FiniteDimensional IntermediateField Module
open scoped Polynomial ComplexConjugate IntermediateField
set_option maxHeartbeats 3800000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 800000
set_option synthInstance.maxSize 250

private theorem elementDegreeTwo {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (f : K→ₐ[ℚ]ℂ) (S : IntermediateField ℚ K) (dim : finrank ℚ S=2)
    {x : K} (hx : x∈S) (notReal : x∉realSubfield f) :
    (minpoly ℚ x).natDegree=2 := by
  let T := ℚ⟮x⟯
  have TS : T≤S := adjoin_simple_le_iff.mpr hx
  have le : finrank ℚ T≤finrank ℚ S :=
    Submodule.finrank_mono (show T.toSubalgebra.toSubmodule ≤ S.toSubalgebra.toSubmodule from TS)
  rw [dim] at le
  have pos : 0<finrank ℚ T := finrank_pos
  have notOne : finrank ℚ T≠1 := fun e => notReal
    ((bot_le : (⊥:IntermediateField ℚ K)≤realSubfield f)
      (finrank_adjoin_simple_eq_one_iff.mp e))
  have two : finrank ℚ T=2 := by omega
  rwa [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x)] at two

private theorem imaginaryDifference {K : Type*} [Field K] [Algebra ℚ K]
    (f : K→ₐ[ℚ]ℂ) {x : K} (nonreal : x∉realSubfield f) {c d : ℚ}
    (eq : x^2+algebraMap ℚ K c*x+algebraMap ℚ K d=0) :
    let z := (2:K)*x+algebraMap ℚ K c
    z≠0 ∧ conj (f z)= -(f z) ∧ z^2=algebraMap ℚ K (c^2-4*d) := by
  let z := (2:K)*x+algebraMap ℚ K c
  have realEq := congrArg f eq
  simp only [map_add,map_pow,map_mul,AlgHom.commutes,map_zero] at realEq
  change (f x)^2+(c:ℂ)*(f x)+(d:ℂ)=0 at realEq
  have imEq := congrArg Complex.im realEq
  simp only [pow_two,Complex.add_im,Complex.mul_im,Complex.ratCast_re,Complex.ratCast_im,
    zero_mul,zero_add,add_zero,Complex.zero_im] at imEq
  have factor : (f x).im * (2*(f x).re+(c:ℝ))=0 := by linear_combination imEq
  have nonzero : (f x).im≠0 := nonreal
  have reZero := (mul_eq_zero.mp factor).resolve_left nonzero
  have image : f z=(2:ℂ)*f x+(c:ℂ) := by simp [z] <;> exact Or.inl (map_ofNat f 2)
  have nonzeroZ : z≠0 := by
    intro e
    have iz := congrArg Complex.im image
    rw [e,map_zero,Complex.zero_im,Complex.add_im,Complex.mul_im] at iz
    norm_num at iz
    exact nonzero (by linarith only [iz])
  have reZ : (f z).re=0 := by
    rw [image,Complex.add_re,Complex.mul_re]
    simpa using reZero
  refine ⟨nonzeroZ,?_,?_⟩
  · apply Complex.ext
    · rw [Complex.conj_re,Complex.neg_re,reZ,neg_zero]
    · simp only [Complex.conj_im,Complex.neg_im]
  · try dsimp only [z]
    simp only [map_sub,map_pow,map_mul,map_ofNat]
    linear_combination 4*eq

theorem uniqueQuadratic {p : ℕ} {a b : ℤ}
    [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
    (large : 8100≤p) (box : InBox p a b) (regOne : ¬∃d : ℤ,d^2=deltaOne a b)
    (regTwo : ¬∃d : ℤ,d^2=deltaTwo p a b) (f : QuarticField p a b→ₐ[ℚ]ℂ)
    (L : IntermediateField ℚ (QuarticField p a b)) (dim : finrank ℚ L=2) : L=realSubfield f := by
  let K := QuarticField p a b
  letI : Field K := AdjoinRoot.instField
  let S := realSubfield f
  let A := traceEmbed large box regOne
  have monic : (Quartic p a b).Monic := (LPPWeilSupply.monicQuartic p a b).1.map _
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis monic.ne_zero).basis
  have exactS := exactRealSubfield large box regOne f
  have le : L≤S := by
    intro x hx
    by_contra nonreal
    have degree := elementDegreeTwo f L dim hx nonreal
    have int := IsIntegral.of_finite ℚ x
    let q := minpoly ℚ x
    let c := q.coeff 1
    let d := q.coeff 0
    have shape : q=X^2+C c*X+C d := LPPWeilIrreducible.monicTwoShape (minpoly.monic int) degree
    have eq : x^2+algebraMap ℚ K c*x+algebraMap ℚ K d=0 := by
      have root := minpoly.aeval ℚ x
      change aeval x q=0 at root
      rw [shape,map_add,map_add,map_mul,map_pow,aeval_X,aeval_C,aeval_C] at root
      exact root
    let z : K := (2:K)*x+algebraMap ℚ K c
    have ⟨z0,zConj,zSq⟩ := imaginaryDifference f nonreal eq
    change z≠0 at z0
    change conj (f z)= -(f z) at zConj
    change z^2=algebraMap ℚ K (c^2-4*d) at zSq
    let j : K := 2*pi p a b-sigma large box regOne
    have jConj : conj (f j)= -(f j) := by
      have jj : j=pi p a b-piConj large box regOne := by dsimp only [j,sigma]; ring
      have fj : f j = f (pi p a b) - conj (f (pi p a b)) :=
        (congrArg f jj).trans ((map_sub f _ _).trans
          (congrArg (fun w : ℂ => f (pi p a b) - w) (complexConjugate large box regOne f)))
      rw [fj, map_sub, Complex.conj_conj, neg_sub]
    let ratio : K := j/z
    have realRatio : ratio∈S := by
      change (f ratio).im=0
      apply Complex.conj_eq_iff_im.mp
      dsimp only [ratio]
      rw [map_div₀,map_div₀,jConj,zConj,neg_div_neg_eq]
    have range : ratio∈A.fieldRange := by
      change ratio∈(traceEmbed large box regOne).fieldRange
      rw [exactS.1]
      exact realRatio
    obtain ⟨v,hv⟩ := range
    apply noRationalSquareClass regTwo (c^2-4*d) v
    apply A.injective
    have lhs : A (extensionDiscriminant p a b)=j^2 := discrImage large box regOne
    change A v=ratio at hv
    change A (extensionDiscriminant p a b)=A
      (algebraMap ℚ (TraceOrder a b) (c^2-4*d)*v^2)
    have scalar : A (algebraMap ℚ (TraceOrder a b) (c^2-4*d)) =
        algebraMap ℚ K (c^2-4*d) := A.commutes _
    rw [lhs, map_mul, map_pow, scalar, hv, ←zSq]
    rw [mul_comm,←mul_pow]
    dsimp only [ratio]
    rw [div_mul_cancel₀ _ z0]
  exact IntermediateField.eq_of_le_of_finrank_eq le (dim.trans exactS.2.symm)

theorem powerNonreal {p : ℕ} {a b : ℤ}
    [Fact (Irreducible (Quartic p a b))]
    (prime : p.Prime) (large : 8100≤p) (box : InBox p a b)
    (regular : ¬∃d : ℤ,d^2=deltaOne a b) (ordinary : ¬(p:ℤ)∣b)
    (f : QuarticField p a b→ₐ[ℚ]ℂ) {n : ℕ} (positive : 0<n) :
    (pi p a b)^n∉realSubfield f := by
  intro re
  have c := (Complex.conj_eq_iff_im).mpr ((memRealSubfield _ _).mp re)
  have fieldEq : (pi p a b)^n=(piConj large box regular)^n := by
    apply f.injective
    rw [map_pow,map_pow]
    change (f (pi p a b))^n=(f (piConj large box regular))^n
    calc
      (f (pi p a b))^n = conj ((f (pi p a b))^n) := by simpa only [map_pow] using c.symm
      _ = (f (piConj large box regular))^n := by
        rw [map_pow]
        exact congrArg (fun z : ℂ => z^n) (complexConjugate large box regular f).symm
  have e := congrArg (quarticEquiv large box regular) fieldEq
  simp only [map_pow,pi,quarticEquivRoot,piConj,AlgEquiv.apply_symm_apply,rationalRoot] at e
  apply powerSeparated prime ordinary positive
  apply includeInjective (p:ℤ) a b
  simpa only [map_pow] using e

theorem positivePowersGenerate {p : ℕ} {a b : ℤ}
    [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
    (prime : p.Prime) (large : 8100≤p) (box : InBox p a b)
    (regOne : ¬∃d : ℤ,d^2=deltaOne a b) (regTwo : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (ordinary : ¬(p:ℤ)∣b) {n : ℕ} (positive : 0<n) :
    ℚ⟮(pi p a b)^n⟯=⊤ := by
  let K := QuarticField p a b
  letI : Field K := AdjoinRoot.instField
  let Q := ℚ⟮(pi p a b)^n⟯
  have monic : (Quartic p a b).Monic := (LPPWeilSupply.monicQuartic p a b).1.map _
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis monic.ne_zero).basis
  let f := Classical.choice (complexExists p a b)
  have noReal : (pi p a b)^n∉realSubfield f :=
    powerNonreal prime large box regOne ordinary f positive
  have own : (pi p a b)^n∈Q := IntermediateField.mem_adjoin_simple_self ℚ _
  have notOne : finrank ℚ Q≠1 := by
    intro one
    have bot : Q=⊥ := IntermediateField.finrank_eq_one_iff.mp one
    rw [bot] at own
    exact noReal ((bot_le : (⊥:IntermediateField ℚ K)≤realSubfield f) own)
  have notTwo : finrank ℚ Q≠2 := by
    intro two
    have real := uniqueQuadratic large box regOne regTwo f Q two
    exact noReal (real ▸ own)
  have div : finrank ℚ Q∣4 :=
    ⟨finrank Q K,(finrankQuartic p a b).symm.trans (finrank_mul_finrank ℚ Q K).symm⟩
  have maxQ := Nat.le_of_dvd (by decide : 0<4) div
  have notThree : finrank ℚ Q≠3 := by
    intro three
    rw [three] at div
    omega
  have positiveRank : 0<finrank ℚ Q := finrank_pos
  have rankQ : finrank ℚ Q=4 := by omega
  have rankTop : finrank ℚ (⊤:IntermediateField ℚ K)=4 :=
    IntermediateField.finrank_top'.trans (finrankQuartic p a b)
  exact IntermediateField.eq_of_le_of_finrank_eq (L:=K) le_top (rankQ.trans rankTop.symm)

end LPPWeilPrimitive
#print axioms LPPWeilPrimitive.uniqueQuadratic
#print axioms LPPWeilPrimitive.positivePowersGenerate
