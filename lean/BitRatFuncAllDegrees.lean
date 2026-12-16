module

public import RationalMapFiniteDegree
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Astra 6.2. A nonconstant reduced rational function in an
algebraically closed ground field has extension degree equal to the
maximum of its numerator and denominator degrees. This includes maps
whose value at infinity is finite. -/
noncomputable section
namespace BitRatFuncAllDegrees
open Polynomial RationalMapMinimalPolynomial
open scoped Polynomial
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 18000

variable {K : Type*} [Field K] [IsAlgClosed K]

def Nonconstant (r : RatFunc K) : Prop := ∀ c : K, r≠RatFunc.C c

def rationalHeight (r : RatFunc K) : ℕ := max r.num.natDegree r.denom.natDegree

lemma height_positive (r : RatFunc K) (nonconstant : Nonconstant r) : 0<rationalHeight r := by
  by_contra! e
  have n : r.num.natDegree=0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans e)
  have d : r.denom.natDegree=0 := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans e)
  have n' : r.num=C (r.num.coeff 0) := eq_C_of_natDegree_eq_zero n
  have d' : r.denom=C (r.denom.coeff 0) := eq_C_of_natDegree_eq_zero d
  apply nonconstant (r.num.coeff 0 / r.denom.coeff 0)
  conv_lhs => rw [←RatFunc.num_div_denom r,n',d']
  exact (map_div₀ (RatFunc.C : K→+*RatFunc K) _ _).symm

lemma injective (r : RatFunc K) (nonconstant : Nonconstant r) :
    Function.Injective (RationalMapEmbedding.evalAt r) := by
  let f := RationalMapEmbedding.evalAt r
  suffices nozero : ∀ P : K[X], f P=0 → P=0 by
    intro P Q e
    exact sub_eq_zero.mp (nozero (P-Q) (by rw [map_sub,e,sub_self]))
  intro P h
  by_contra ne
  rw [(IsAlgClosed.splits P).eq_prod_roots,map_mul,map_multiset_prod,Multiset.map_map] at h
  have lc : f (C P.leadingCoeff)≠0 := by
    rw [show f (C P.leadingCoeff)=RatFunc.C P.leadingCoeff from RationalMapEmbedding.eval_C _ _]
    exact fun e=>(leadingCoeff_ne_zero.mpr ne) (RatFunc.C.injective (e.trans (map_zero _).symm))
  have roots : (0:RatFunc K)∉P.roots.map (f ∘ (fun c=>X-C c)) := by
    intro z
    obtain ⟨c,_,e⟩ := Multiset.mem_map.mp z
    change RationalMapEmbedding.evalAt r (X-C c)=0 at e
    rw [map_sub,RationalMapEmbedding.eval_X,RationalMapEmbedding.eval_C] at e
    exact nonconstant c (sub_eq_zero.mp e)
  exact mul_ne_zero lc (Multiset.prod_ne_zero roots) h

lemma safe (r : RatFunc K) (nonconstant : Nonconstant r) :
    nonZeroDivisors K[X]≤(nonZeroDivisors (RatFunc K)).comap (RationalMapEmbedding.evalAt r) := by
  intro P hh
  change RationalMapEmbedding.evalAt r P∈nonZeroDivisors _
  rw [mem_nonZeroDivisors_iff_ne_zero] at hh ⊢
  exact fun h=>hh (injective r nonconstant (h.trans (map_zero _).symm))

def substit (r : RatFunc K) (nonconstant : Nonconstant r) : RatFunc K→+*RatFunc K :=
  RatFunc.liftRingHom (RationalMapEmbedding.evalAt r) (safe r nonconstant)

lemma poly (r : RatFunc K) (nonconstant : Nonconstant r) (P : K[X]) :
    substit r nonconstant (algebraMap K[X] (RatFunc K) P)=RationalMapEmbedding.evalAt r P := by
  have e := RatFunc.liftRingHom_apply_div (RationalMapEmbedding.evalAt r) (safe r nonconstant) P 1
  simpa only [substit, map_one,div_one] using e

def subfield (r : RatFunc K) (nonconstant : Nonconstant r) : Subfield (RatFunc K) :=
  (substit r nonconstant).fieldRange

def transported (r : RatFunc K) (nonconstant : Nonconstant r) : RatFunc K≃+*subfield r nonconstant :=
  RingEquiv.ofBijective (substit r nonconstant).rangeRestrictField
    ⟨(substit r nonconstant).rangeRestrictField.injective,fun z=>by
      obtain ⟨x,e⟩ := RingHom.mem_fieldRange.mp z.2
      exact ⟨x,Subtype.ext e⟩⟩

private theorem cleared_coeff (P Q : K[X]) (i : ℕ) :
    (cleared P Q).coeff i=C (P.coeff i)-X*C (Q.coeff i) := by
  unfold cleared
  rw [coeff_sub,coeff_C_mul]
  change (P.map (C:K→+*K[X])).coeff i-X*(Q.map (C:K→+*K[X])).coeff i=_
  rw [coeff_map,coeff_map]

private theorem top_live (r : RatFunc K) (nonconstant : Nonconstant r) :
    ¬(r.num.coeff (rationalHeight r)=0 ∧ r.denom.coeff (rationalHeight r)=0) := by
  intro h
  have p := height_positive r nonconstant
  by_cases n : r.num.natDegree≤r.denom.natDegree
  · have d : rationalHeight r=r.denom.natDegree := max_eq_right n
    exact r.denom_ne_zero (leadingCoeff_eq_zero.mp (by simpa only [d,coeff_natDegree] using h.2))
  · have d : rationalHeight r=r.num.natDegree := max_eq_left (le_of_not_ge n)
    have bad : r.num=0 := leadingCoeff_eq_zero.mp (by simpa only [d,coeff_natDegree] using h.1)
    rw [d,bad,natDegree_zero] at p
    exact (lt_irrefl _ p)

private theorem cleared_degree (r : RatFunc K) (nonconstant : Nonconstant r) :
    (cleared r.num r.denom).natDegree=rationalHeight r := by
  have innerDegree (P : K[X]) : (innerToOuter K P).natDegree=P.natDegree :=
    natDegree_map_eq_of_injective C_injective P
  have den : (C (X:K[X])*innerToOuter K r.denom).natDegree ≤ r.denom.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,innerDegree]
  have high : (cleared r.num r.denom).natDegree≤rationalHeight r := by
    unfold cleared
    exact (natDegree_sub_le _ _).trans (max_le ((innerDegree _).trans_le (le_max_left _ _))
      (den.trans (le_max_right _ _)))
  refine le_antisymm high (le_of_not_gt fun low=>?_ )
  have dead := coeff_eq_zero_of_natDegree_lt low
  rw [cleared_coeff] at dead
  have oneEval := congrArg (fun Q : K[X] => Q.eval 1) dead
  have zeroEval := congrArg (fun Q : K[X] => Q.eval 0) dead
  simp only [eval_sub,eval_mul,eval_C,eval_X,zero_mul,sub_zero,eval_zero,one_mul] at zeroEval oneEval
  exact top_live r nonconstant ⟨zeroEval,by rw [zeroEval,zero_sub,neg_eq_zero] at oneEval; exact oneEval⟩

private theorem cleared_primitive (r : RatFunc K) (nonconstant : Nonconstant r) :
    (cleared r.num r.denom).IsPrimitive := by
  have irreducible := clearedIrreducible r.denom_ne_zero r.isCoprime_num_denom
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro T h
  obtain ⟨Q,e⟩ := h
  rcases irreducible.isUnit_or_isUnit e with left|right
  · exact isUnit_C.mp left
  · have d : (cleared r.num r.denom).natDegree=0 := by
      rw [e]
      apply Nat.eq_zero_of_le_zero
      exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_eq_zero_of_isUnit right,zero_add])
    rw [cleared_degree r nonconstant] at d
    exact ((height_positive r nonconstant).ne' d).elim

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

variable (r : RatFunc K) (nonconstant : Nonconstant r)

abbrev L := subfield r nonconstant

private def coefficients : K[X]→+*L r nonconstant :=
  (transported r nonconstant).toRingHom.comp (algebraMap K[X] (RatFunc K))

private lemma literal (P : K[X]) :
    algebraMap (L r nonconstant) (RatFunc K) (coefficients r nonconstant P)=RationalMapEmbedding.evalAt r P := by
  change substit r nonconstant (algebraMap K[X] (RatFunc K) P)=RationalMapEmbedding.evalAt r P
  exact poly r nonconstant P

private lemma coefficient_C (c : K) :
    algebraMap (L r nonconstant) (RatFunc K) (coefficients r nonconstant (C c))=RatFunc.C c :=
  (literal r nonconstant (C c)).trans (RationalMapEmbedding.eval_C r c)

private def transformed : (L r nonconstant)[X] := (cleared r.num r.denom).map (coefficients r nonconstant)

private lemma transformedIrreducible : Irreducible (transformed r nonconstant) := by
  classical
  have imm := (cleared_primitive r nonconstant).irreducible_iff_irreducible_map_fraction_map (K:=RatFunc K)
  have target := imm.mp (clearedIrreducible r.denom_ne_zero r.isCoprime_num_denom)
  have raw := irreducible_image (Polynomial.mapEquiv (transported r nonconstant)) target
  unfold transformed coefficients
  rw [← Polynomial.map_map]
  exact raw

private lemma transformedDegree : (transformed r nonconstant).natDegree=rationalHeight r := by
  rw [transformed,natDegree_map_eq_of_injective (f:=coefficients r nonconstant)
    ((transported r nonconstant).injective.comp (RatFunc.algebraMap_injective K))]
  exact cleared_degree r nonconstant

/-- Evaluating the transformed cleared polynomial at the transcendental
coordinate gives zero in the literal rational extension. -/
private lemma transformedZero : aeval (RatFunc.X : RatFunc K) (transformed r nonconstant)=0 := by
  have each (P : K[X]) : aeval (RatFunc.X : RatFunc K)
      ((innerToOuter K P).map (coefficients r nonconstant)) = algebraMap K[X] (RatFunc K) P := by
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
    IntermediateField.adjoin (L r nonconstant) ({(RatFunc.X : RatFunc K)}:Set (RatFunc K))=⊤ := by
  let T := IntermediateField.adjoin (L r nonconstant) ({(RatFunc.X : RatFunc K)}:Set (RatFunc K))
  have xx : (RatFunc.X : RatFunc K)∈T := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have cc (k : K) : RatFunc.C k∈T := by
    rw [←coefficient_C r nonconstant k]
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
theorem actual : Module.finrank (L r nonconstant) (RatFunc K)=rationalHeight r := by
  have irr := transformedIrreducible r nonconstant
  have z := transformedZero r nonconstant
  have m := minpoly.eq_of_irreducible irr z
  have int : IsIntegral (L r nonconstant) (RatFunc.X : RatFunc K) :=
    ⟨_,monic_mul_leadingCoeff_inv irr.ne_zero,by
      change aeval (RatFunc.X : RatFunc K) (transformed r nonconstant * C _) = 0
      rw [aeval_mul,z,zero_mul]⟩
  let E := RatFunc K
  let D := L r nonconstant
  let x : E := RatFunc.X
  have mdeg : (minpoly D x).natDegree=rationalHeight r := by
    have cross := congrArg (fun z : D[X]=>z.natDegree) m
    change (transformed r nonconstant * C (transformed r nonconstant).leadingCoeff⁻¹).natDegree = _ at cross
    have coeff : (transformed r nonconstant).leadingCoeff⁻¹≠0 :=
      inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero)
    have constantDegree : (transformed r nonconstant * C (transformed r nonconstant).leadingCoeff⁻¹).natDegree =
        (transformed r nonconstant).natDegree :=
      (congrArg Polynomial.natDegree (mul_comm _ _)).trans (natDegree_C_mul coeff)
    exact cross.symm.trans (constantDegree.trans (transformedDegree r nonconstant))
  have eq := (IntermediateField.adjoin.finrank int).trans mdeg
  have hh : IntermediateField.adjoin D ({x}:Set E)=⊤ := generates r nonconstant
  rw [hh,IntermediateField.finrank_top'] at eq
  exact eq

end BitRatFuncAllDegrees
set_option linter.hashCommand false in
#print axioms BitRatFuncAllDegrees.actual
