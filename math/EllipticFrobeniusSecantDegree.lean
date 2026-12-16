module

public import EllipticFrobeniusSecant
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.EuclideanDomain

@[expose] public section

/-! Astra 6.2. Compute the reduced rational secant degree using all poles,
then identify it with the actual short-model rational point count. -/
noncomputable section
namespace EllipticFrobeniusSecantDegree
open Finset Polynomial GuardedEllipticArithmetic FastEllipticModelFibres
open EllipticCoordinateIsomorphism EllipticFrobeniusSecant
open scoped Classical Polynomial BigOperators
set_option maxHeartbeats 15000000
set_option maxRecDepth 9000
variable {p:ℕ} [Fact p.Prime]

private lemma denDegree (p3 : 3<p) : (denominator p).natDegree=2*p := by
  change ((gap p)^2).natDegree=_
  rw [natDegree_pow,Polynomial.natDegree_X_pow_sub_X (by omega : 1 < p)]

private lemma denNonzero (p3 : 3<p) : denominator p≠0 :=
  pow_ne_zero _ (Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < p))

private lemma numNonzero (p3 : 3<p) (a b : ZMod p) : numerator a b≠0 := by
  intro h
  have e := numeratorDegree p3 a b
  rw [h,natDegree_zero] at e
  omega

private lemma sum_roots (P : (ZMod p)[X]) :
    (∑ c : ZMod p,P.rootMultiplicity c)=Multiset.card P.roots := by
  simp only [←count_roots]
  rw [← Multiset.toFinset_sum_count_eq P.roots]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  exact Multiset.count_eq_zero.mpr (fun hm => hc (Multiset.mem_toFinset.mpr hm))

private lemma denominatorSplits (p3 : 3<p) : (denominator p).Splits := by
  rw [splits_iff_card_roots,←sum_roots,denDegree p3]
  rw [sum_congr rfl (fun c _=>denominatorRoot p3 c)]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id,mul_comm]

private def byAbscissa (a b : ZMod p) :
    AffineLocus (model a b) ≃ Σ c : ZMod p,{y : ZMod p // y^2=(cubic a b).eval c} where
  toFun v := ⟨v.1.1,v.1.2,by simpa only [cubic,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    using (modelEquation a b v.1.1 v.1.2).mp v.2⟩
  invFun v := ⟨(v.1,v.2.1),(modelEquation a b _ _).mpr (by
    simpa only [cubic,eval_add,eval_mul,eval_pow,eval_X,eval_C] using v.2.2)⟩
  left_inv := by rintro ⟨⟨c,y⟩,_⟩; rfl
  right_inv := by rintro ⟨c,y,_⟩; rfl

private lemma pointOrder (a b : ZMod p) (smooth : (model a b).Δ≠0) :
    Nat.card (model a b).toAffine.Point =
      1+∑ c : ZMod p,Fintype.card {y : ZMod p // y^2=(cubic a b).eval c} := by
  rw [Nat.card_congr ((pointEquiv (model a b) smooth).trans
    (Equiv.sumCongr (Equiv.refl Unit) (byAbscissa a b)))]
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma]

/-- Actual rational secant abscissa in the fraction field of the polynomial
coordinate. Its numerator and denominator below are reduced by RatFunc. -/
def abscissa (a b : ZMod p) : RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (numerator a b) /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (denominator p)

/-- Exact degree of the reduced secant function, including its pole at infinity. -/
theorem actual (p3 : 3<p) (a b : ZMod p) (smooth : (model a b).Δ≠0) :
    (abscissa a b).num.natDegree=Nat.card (model a b).toAffine.Point ∧
      (abscissa a b).num.natDegree=(abscissa a b).denom.natDegree+1 := by
  let F := numerator a b
  let G := denominator p
  let R := abscissa a b
  have f : F≠0 := numNonzero p3 a b
  have g : G≠0 := denNonzero p3
  have rn : R.num≠0 := RatFunc.num_ne_zero
    (div_ne_zero (RatFunc.algebraMap_ne_zero f) (RatFunc.algebraMap_ne_zero g))
  have rd := R.denom_ne_zero
  have cross : R.num*G=F*R.denom := (RatFunc.num_mul_eq_mul_denom_iff g).mpr rfl
  have cp := R.isCoprime_num_denom
  have dv : R.denom∣G := cp.symm.dvd_of_dvd_mul_left (by
    rw [cross]
    exact dvd_mul_left _ _)
  obtain ⟨K,gK⟩:=dv
  have k : K≠0 := fun e=>g (by simpa only [e,mul_zero] using gK)
  have fK : F=R.num*K := by
    apply mul_right_cancel₀ rd
    rw [←cross,gK]
    ring
  have fs : G.Splits := denominatorSplits p3
  have ds : R.denom.Splits :=
    fs.of_dvd g ⟨K,gK⟩
  have dsSum : R.denom.natDegree=∑ c : ZMod p,R.denom.rootMultiplicity c :=
    (splits_iff_card_roots.mp ds).symm.trans (sum_roots R.denom).symm
  have point (c : ZMod p) : R.denom.rootMultiplicity c =
      Fintype.card {y : ZMod p // y^2=(cubic a b).eval c} := by
    have rr := finitePole p3 a b c smooth
    change G.rootMultiplicity c-F.rootMultiplicity c=_ at rr
    rw [gK,fK,rootMultiplicity_mul (mul_ne_zero rd k),rootMultiplicity_mul (mul_ne_zero rn k)] at rr
    have disj : R.denom.rootMultiplicity c=0 ∨ R.num.rootMultiplicity c=0 := by
      by_cases hD : IsRoot R.denom c
      · right
        apply rootMultiplicity_eq_zero
        intro hN
        obtain ⟨A,B,e⟩:=cp
        have x := congrArg (fun f : (ZMod p)[X]=>f.eval c) e
        change R.denom.eval c=0 at hD
        change R.num.eval c=0 at hN
        simp only [eval_add,eval_mul,hD,hN,mul_zero,add_zero,eval_one] at x
        exact zero_ne_one x
      · exact Or.inl (rootMultiplicity_eq_zero hD)
    rcases disj with z|z <;> omega
  have eqD : R.denom.natDegree=∑ c : ZMod p,Fintype.card {y : ZMod p // y^2=(cubic a b).eval c} :=
    dsSum.trans (sum_congr rfl (fun c _=>point c))
  have dg : G.natDegree=2*p := denDegree p3
  have df : F.natDegree=2*p+1 := numeratorDegree p3 a b
  have deg := congrArg (fun h : (ZMod p)[X]=>h.natDegree) cross
  change (R.num*G).natDegree=(F*R.denom).natDegree at deg
  rw [natDegree_mul rn g,natDegree_mul f rd,dg,df] at deg
  change R.num.natDegree=Nat.card (model a b).toAffine.Point ∧ R.num.natDegree=R.denom.natDegree+1
  rw [pointOrder a b smooth]
  omega
end EllipticFrobeniusSecantDegree
set_option linter.hashCommand false in
#print axioms EllipticFrobeniusSecantDegree.actual
