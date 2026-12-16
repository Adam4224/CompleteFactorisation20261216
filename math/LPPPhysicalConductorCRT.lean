module

public import LPPConductorLocalDegree
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

/-! Astra 6.2. Primary decomposition via common integral CRT idempotents.
The same coordinates are used for all unital subrings of the finite
conductor ring. -/
noncomputable section
namespace LPPPhysicalConductorCRT
open scoped BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

abbrev Index (n : ℕ) := {q // q ∈ n.primeFactors}

def modulus (n : ℕ) (i : Index n) : ℕ :=
  i.val ^ n.factorization i.val

theorem moduli_coprime (n : ℕ) : Pairwise (fun i j : Index n=> (modulus n i).Coprime (modulus n j)) :=
  fun i j h=>Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors i.property)
    (Nat.prime_of_mem_primeFactors j.property) (fun he=>h (Subtype.ext he))

theorem moduli_product {n : ℕ} (hn : n≠0) : ∏ i : Index n,modulus n i=n := by
  calc
    _ = ∏ q ∈ n.primeFactors,q^n.factorization q :=
      Finset.prod_coe_sort n.primeFactors (fun q=>q^n.factorization q)
    _ = n := Nat.prod_factorization_pow_eq_self hn

variable (A : Type*) [CommRing A] (n : ℕ)

def primaryIdeal (i : Index n) : Ideal A := Ideal.span {((modulus n i:ℕ):A)}

abbrev Primary (i : Index n) := A ⧸ primaryIdeal A n i

def coord (i : Index n) : A→+*Primary A n i := Ideal.Quotient.mk (primaryIdeal A n i)

theorem ideals_coprime : Pairwise (fun i j : Index n=> IsCoprime (primaryIdeal A n i) (primaryIdeal A n j)) := by
  intro i j h
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr ((moduli_coprime n h).cast (R:=A))

theorem ideals_inf (hn : n≠0) : (⨅ i : Index n,primaryIdeal A n i)=Ideal.span {(n:A)} := by
  unfold primaryIdeal
  rw [Ideal.iInf_span_singleton_natCast (moduli_coprime n),moduli_product hn]

def ringEquiv (hn : n≠0) (hzero : (n:A)=0) : A≃+*∀ i : Index n,Primary A n i :=
  (RingEquiv.quotientBot A).symm.trans ((Ideal.quotEquivOfEq
    ((ideals_inf A n hn).trans (by rw [hzero,Ideal.span_singleton_eq_bot.mpr rfl])).symm).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (ideals_coprime A n)))

@[simp] theorem ringEquiv_apply (hn : n≠0) (hzero : (n:A)=0) (x : A) (i : Index n) :
    ringEquiv A n hn hzero x i=coord A n i x := rfl

def intPrimaryMap (i : Index n) : Primary ℤ n i→+*Primary A n i :=
  Ideal.Quotient.lift (primaryIdeal ℤ n i) ((coord A n i).comp (Int.castRingHom A)) (by
    intro z hz
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hz
    change (coord A n i) ((z:ℤ):A)=0
    rw [hw,Int.cast_mul,Int.cast_natCast,map_mul]
    have h : coord A n i (modulus n i:A)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [h,zero_mul])

theorem exists_weight (i : Index n) : ∃ w : ℤ,∀ j : Index n,
    coord ℤ n j w= if j=i then 1 else 0 := by
  classical
  obtain ⟨x,hx⟩ := Ideal.quotientInfToPiQuotient_surj (ideals_coprime ℤ n)
    (fun j=>if j=i then 1 else 0)
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨w,congrFun hx⟩

def weight (i : Index n) : ℤ := (exists_weight n i).choose

@[simp] theorem weight_coordinate (i j : Index n) :
    coord A n j (weight n i:A)= if j=i then 1 else 0 := by
  classical
  have h : coord ℤ n j (weight n i)=if j=i then 1 else 0 := (exists_weight n i).choose_spec j
  by_cases he : j=i
  · rw [if_pos he] at h ⊢
    exact (congrArg (intPrimaryMap A n j) h).trans (map_one _)
  · rw [if_neg he] at h ⊢
    exact (congrArg (intPrimaryMap A n j) h).trans (map_zero _)

def subringMap (B : Subring A) : B→+*∀ i : Index n,B.map (coord A n i) where
  toFun x i := ⟨coord A n i x.val,⟨x.val,x.property,rfl⟩⟩
  map_one' := funext fun _=>Subtype.ext (map_one _)
  map_mul' x y := funext fun _=>Subtype.ext (map_mul _ x.val y.val)
  map_zero' := funext fun _=>Subtype.ext (map_zero _)
  map_add' x y := funext fun _=>Subtype.ext (map_add _ x.val y.val)

theorem subring_surjective (B : Subring A) : Function.Surjective (subringMap A n B) := by
  classical
  intro y
  have h (i : Index n) : ∃ x : A,x∈B ∧ coord A n i x=(y i).val := (y i).property
  choose x hx hv using h
  refine ⟨⟨∑ i,(weight n i:A)*x i,B.sum_mem (fun i _=>B.mul_mem (intCast_mem B _) (hx i))⟩,?_⟩
  funext j
  apply Subtype.ext
  change coord A n j (∑ i,(weight n i:A)*x i) = (y j).val
  rw [map_sum,Finset.sum_eq_single j]
  · rw [map_mul,weight_coordinate,if_pos rfl,one_mul,hv]
  · intro i _ hij
    rw [map_mul,weight_coordinate,if_neg hij.symm,zero_mul]
  · simp

def subringEquiv (hn : n≠0) (hzero : (n:A)=0) (B : Subring A) :
    B≃+*∀ i : Index n,B.map (coord A n i) :=
  RingEquiv.ofBijective (subringMap A n B) ⟨fun _ _ e=>Subtype.ext ((ringEquiv A n hn hzero).injective
    (funext fun i=>congrArg Subtype.val (congrFun e i))),subring_surjective A n B⟩

theorem map_intersection (hn : n≠0) (hzero : (n:A)=0) (B C : Subring A) (i : Index n) :
    (B⊓C).map (coord A n i)=B.map (coord A n i)⊓C.map (coord A n i) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
  · rintro z ⟨⟨b,hb,hbz⟩,⟨c,hc,hcz⟩⟩
    have e : (weight n i:A)*b=(weight n i:A)*c := by
      apply (ringEquiv A n hn hzero).injective
      funext j
      simp only [ringEquiv_apply,map_mul,weight_coordinate]
      by_cases hj : j=i
      · subst j
        rw [if_pos rfl,one_mul,one_mul,hbz,hcz]
      · rw [if_neg hj,zero_mul,zero_mul]
    refine ⟨(weight n i:A)*b,⟨B.mul_mem (intCast_mem B _) hb,?_⟩,?_⟩
    · rw [e]
      exact C.mul_mem (intCast_mem C _) hc
    · rw [map_mul,weight_coordinate,if_pos rfl,one_mul,hbz]

end LPPPhysicalConductorCRT

set_option linter.hashCommand false in
#print axioms LPPPhysicalConductorCRT.subringEquiv

set_option linter.hashCommand false in
#print axioms LPPPhysicalConductorCRT.map_intersection
