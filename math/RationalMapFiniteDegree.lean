module

public import RationalMapMinimalPolynomial
public import RationalMapEmbedding
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.SeparableDegree

@[expose] public section

/-! Astra 6.2. A rational function with a pole at infinity has field
extension degree equal to the degree of its reduced numerator. -/
noncomputable section
namespace RationalMapFiniteDegree
open Polynomial RationalMapMinimalPolynomial RationalMapEmbedding
open scoped Polynomial
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 12000
variable {K : Type*} [Field K]

private lemma inner_degree (P : K[X]) :
    (innerToOuter K P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective C_injective P

private lemma cleared_degree {P Q : K[X]} (strict : Q.natDegree<P.natDegree) :
    (cleared P Q).natDegree=P.natDegree := by
  unfold cleared
  rw [natDegree_sub_eq_left_of_natDegree_lt,inner_degree]
  have h : (C (X:K[X])*innerToOuter K Q).natDegree ≤ Q.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,inner_degree]
  rw [inner_degree]
  exact h.trans_lt strict
private lemma cleared_primitive {P Q : K[X]} (strict : Q.natDegree<P.natDegree) :
    (cleared P Q).IsPrimitive := by
  have q0 : Q.coeff P.natDegree=0 := coeff_eq_zero_of_natDegree_lt strict
  have p0 : P≠0 := fun e=>by rw [e,natDegree_zero] at strict; omega
  have co : (cleared P Q).coeff P.natDegree=C P.leadingCoeff := by
    unfold cleared
    rw [coeff_sub,coeff_C_mul]
    change (P.map (C:K→+*K[X])).coeff _-X*(Q.map (C:K→+*K[X])).coeff _=_
    rw [coeff_map,coeff_map,q0,map_zero,mul_zero,sub_zero]
    rfl
  refine isPrimitive_iff_isUnit_of_C_dvd.mpr (fun T td=>?_ )
  have d := (C_dvd_iff_dvd_coeff _ _).mp td P.natDegree
  rw [co] at d
  exact isUnit_of_dvd_unit d ((leadingCoeff_ne_zero.mpr p0).isUnit.map C)

private lemma irreducible_image {R T : Type*} [CommSemiring R] [CommSemiring T]
    {P : R} (e : R≃+*T) (irr : Irreducible P) : Irreducible (e P) := by
  refine ⟨fun h=>irr.not_isUnit (by simpa only [RingEquiv.symm_apply_apply] using h.map e.symm),?_⟩
  intro U V h
  have f : P=e.symm U*e.symm V := by
    have x := congrArg e.symm h
    rwa [RingEquiv.symm_apply_apply,map_mul] at x
  rcases irr.isUnit_or_isUnit f with a|b
  · exact Or.inl (by simpa only [RingEquiv.apply_symm_apply] using a.map e)
  · exact Or.inr (by simpa only [RingEquiv.apply_symm_apply] using b.map e)

private lemma mappedDegree {T : Type*} [Field T] (j : K[X]→+*T)
    (hj : Function.Injective j) (P Q : K[X]) (hp : Q.natDegree<P.natDegree) :
    ((cleared P Q).map j).natDegree=P.natDegree := by
  have e : ((cleared P Q).map j).natDegree=(cleared P Q).natDegree :=
    natDegree_map_eq_of_injective (f:=j) hj (cleared P Q)
  exact e.trans (cleared_degree hp)
variable (r : RatFunc K) (positive : 0<r.intDegree)

abbrev L := subfield r positive

private def coefficients : K[X]→+*L r positive :=
  (transported r positive).toRingHom.comp (algebraMap K[X] (RatFunc K))

private lemma literal (P : K[X]) :
    algebraMap (L r positive) (RatFunc K) (coefficients r positive P)=evalAt r P := by
  change substit r positive (algebraMap K[X] (RatFunc K) P)=evalAt r P
  exact poly r positive P

private lemma coefficient_C (c : K) :
    algebraMap (L r positive) (RatFunc K) (coefficients r positive (C c))=RatFunc.C c :=
  (literal r positive (C c)).trans (RationalMapEmbedding.eval_C r c)

private def transformed : (L r positive)[X] := (cleared r.num r.denom).map (coefficients r positive)

private lemma transformedIrreducible : Irreducible (transformed r positive) := by
  classical
  have strict : r.denom.natDegree<r.num.natDegree := by
    unfold RatFunc.intDegree at positive
    omega
  have imm := (cleared_primitive strict).irreducible_iff_irreducible_map_fraction_map (K:=RatFunc K)
  have target := imm.mp (clearedIrreducible r.denom_ne_zero r.isCoprime_num_denom)
  have raw := irreducible_image (Polynomial.mapEquiv (transported r positive)) target
  simpa only [Polynomial.mapEquiv_apply,Polynomial.map_map,transformed,coefficients] using! raw

private lemma transformedDegree : (transformed r positive).natDegree=r.num.natDegree := by
  have strict : r.denom.natDegree<r.num.natDegree := by
    unfold RatFunc.intDegree at positive
    omega
  have injc : Function.Injective (coefficients r positive) :=
    (transported r positive).injective.comp (RatFunc.algebraMap_injective K)
  exact mappedDegree (coefficients r positive) injc r.num r.denom strict

/-- Evaluating the transformed cleared polynomial at the transcendental
coordinate gives zero in the literal rational extension. -/
private lemma transformedZero : aeval (RatFunc.X : RatFunc K) (transformed r positive)=0 := by
  have each (P : K[X]) : aeval (RatFunc.X : RatFunc K)
      ((innerToOuter K P).map (coefficients r positive)) = algebraMap K[X] (RatFunc K) P := by
    refine Polynomial.induction_on' P (fun A B ha hb=>?_) (fun n c=>?_)
    · rw [map_add,Polynomial.map_add,map_add,ha,hb,map_add]
    · rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,inner_C,inner_X,Polynomial.map_mul,
        Polynomial.map_pow,map_C,map_X,map_mul,map_pow,aeval_C,aeval_X,coefficient_C,map_mul,map_pow]
      rfl
  unfold transformed cleared
  rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_sub,map_mul,aeval_C,literal,
    RationalMapEmbedding.eval_X,each,each]
  have eq := RatFunc.num_div_denom r
  exact sub_eq_zero.mpr ((div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp eq)

private lemma generates :
    IntermediateField.adjoin (L r positive) ({(RatFunc.X : RatFunc K)}:Set (RatFunc K))=⊤ := by
  let T := IntermediateField.adjoin (L r positive) ({(RatFunc.X : RatFunc K)}:Set (RatFunc K))
  have xx : (RatFunc.X : RatFunc K)∈T := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have cc (k : K) : RatFunc.C k∈T := by
    rw [←coefficient_C r positive k]
    exact T.algebraMap_mem _
  have polyMem (P : K[X]) : algebraMap K[X] (RatFunc K) P∈T := by
    refine Polynomial.induction_on' P (fun A B ha hb=>?_) (fun n k=>?_)
    · rw [map_add]
      exact T.add_mem ha hb
    · rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact T.mul_mem (cc k) (pow_mem xx n)
  apply top_unique
  intro s _
  rw [←RatFunc.num_div_denom s]
  exact T.div_mem (polyMem _) (polyMem _)

/-- Degree of the actual finite extension K(X)/K(r(X)). -/
theorem actual : Module.finrank (L r positive) (RatFunc K)=r.num.natDegree := by
  have irr := transformedIrreducible r positive
  have z := transformedZero r positive
  have m := minpoly.eq_of_irreducible irr z
  have int : IsIntegral (L r positive) (RatFunc.X : RatFunc K) :=
    ⟨_,monic_mul_leadingCoeff_inv irr.ne_zero,by
      change aeval (RatFunc.X : RatFunc K) (transformed r positive * C _) = 0
      rw [aeval_mul,z,zero_mul]⟩
  let E := RatFunc K
  let D := L r positive
  let x : E := RatFunc.X
  have mdeg : (minpoly D x).natDegree=r.num.natDegree := by
    have cross := congrArg (fun z : D[X]=>z.natDegree) m
    change (transformed r positive * C (transformed r positive).leadingCoeff⁻¹).natDegree = _ at cross
    have coeff : (transformed r positive).leadingCoeff⁻¹≠0 :=
      inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero)
    have constantDegree : (transformed r positive * C (transformed r positive).leadingCoeff⁻¹).natDegree =
        (transformed r positive).natDegree :=
      (congrArg Polynomial.natDegree (mul_comm _ _)).trans (natDegree_C_mul coeff)
    exact cross.symm.trans (constantDegree.trans (transformedDegree r positive))
  have eq := (IntermediateField.adjoin.finrank int).trans mdeg
  have hh : IntermediateField.adjoin D ({x}:Set E)=⊤ := generates r positive
  rw [hh,IntermediateField.finrank_top'] at eq
  exact eq
private lemma coefficientAt (j : ℕ) :
    algebraMap (L r positive) (RatFunc K) ((transformed r positive).coeff j) =
      RatFunc.C (r.num.coeff j)-r*RatFunc.C (r.denom.coeff j) := by
  unfold transformed
  rw [coeff_map]
  unfold cleared
  rw [coeff_sub,coeff_C_mul]
  change algebraMap (L r positive) (RatFunc K)
    ((coefficients r positive) ((r.num.map (C:K→+*K[X])).coeff j-
      X*(r.denom.map (C:K→+*K[X])).coeff j))=_
  rw [coeff_map,coeff_map,map_sub,map_mul,map_sub,map_mul,coefficient_C,coefficient_C,
    literal r positive X,RationalMapEmbedding.eval_X]

private lemma coeff_nonzero_of_denom {j : ℕ} (nz : r.denom.coeff j≠0) :
    (transformed r positive).coeff j≠0 := by
  intro zero
  have h := coefficientAt r positive j
  rw [zero,map_zero] at h
  have x := sub_eq_zero.mp h.symm
  have rn : RatFunc.C (r.denom.coeff j)≠(0:RatFunc K) :=
    fun e=>nz (RatFunc.C.injective (e.trans (map_zero _).symm))
  have q : r=RatFunc.C (r.num.coeff j / r.denom.coeff j) := by
    rw [map_div₀]
    exact ((div_eq_iff rn).mpr x).symm
  rw [q,RatFunc.intDegree_C] at positive
  exact (lt_irrefl _ positive)

private lemma coeff_nonzero_of_numLead :
    (transformed r positive).coeff r.num.natDegree≠0 := by
  intro zero
  have h := coefficientAt r positive r.num.natDegree
  have dn : r.denom.natDegree<r.num.natDegree := by unfold RatFunc.intDegree at positive; omega
  have nz : r.num≠0 := fun e=>by rw [e,natDegree_zero] at dn; omega
  rw [zero,map_zero,coeff_eq_zero_of_natDegree_lt dn,map_zero,mul_zero,sub_zero] at h
  exact (leadingCoeff_ne_zero.mpr nz) (RatFunc.C.injective (h.symm.trans (map_zero _).symm))

private lemma derivativeNonzero (near : r.num.natDegree=r.denom.natDegree+1) :
    derivative (transformed r positive)≠0 := by
  intro zero
  let D := L r positive
  let M := transformed r positive
  have castZero (j : ℕ) (nz : M.coeff j≠0) : (j:D)=0 := by
    cases j with
    | zero => exact Nat.cast_zero
    | succ j =>
      have e := congrArg (fun P : D[X]=>P.coeff j) zero
      change (derivative M).coeff j = (0:D[X]).coeff j at e
      rw [coeff_derivative,coeff_zero,mul_eq_zero] at e
      exact e.resolve_left nz
  have p := castZero r.num.natDegree (coeff_nonzero_of_numLead r positive)
  have qnz : r.denom.coeff r.denom.natDegree≠0 := leadingCoeff_ne_zero.mpr r.denom_ne_zero
  have q := castZero r.denom.natDegree (coeff_nonzero_of_denom r positive qnz)
  rw [near,Nat.cast_add,Nat.cast_one,q,zero_add] at p
  exact one_ne_zero p

/-- A pole of order exactly one at infinity gives a separable rational
substitution extension, even when its total degree is divisible by p. -/
theorem separable (near : r.num.natDegree=r.denom.natDegree+1) :
    Algebra.IsSeparable (L r positive) (RatFunc K) := by
  have irr := transformedIrreducible r positive
  have H := (separable_iff_derivative_ne_zero irr).mpr (derivativeNonzero r positive near)
  have mp := minpoly.eq_of_irreducible irr (transformedZero r positive)
  have sep : (minpoly (L r positive) (RatFunc.X : RatFunc K)).Separable := by
    rw [←mp]
    exact H.mul_unit ((inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero)).isUnit.map C)
  have h := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (L r positive) (RatFunc K)).mpr sep
  rw [generates r positive] at h
  let D := L r positive
  let E := RatFunc K
  letI : Algebra D E := (L r positive).toAlgebra
  let Ltop : IntermediateField D E := ⊤
  letI : Algebra.IsSeparable D Ltop := h
  let ef : E ≃ₐ[D] Ltop := (IntermediateField.topEquiv (F:=D) (E:=E)).symm
  exact Algebra.IsSeparable.of_algHom D Ltop ef.toAlgHom


end RationalMapFiniteDegree
set_option linter.hashCommand false in
#print axioms RationalMapFiniteDegree.actual





set_option linter.hashCommand false in
#print axioms RationalMapFiniteDegree.separable
