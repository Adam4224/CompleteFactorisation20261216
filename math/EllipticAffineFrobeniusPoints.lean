module

public import EllipticTraceHasseInvariant

@[expose] public section

/-! Astra 6.2. The point order in the native short model is exactly the
number of Frobenius-fixed points over every extension field, including
an algebraic closure. -/
noncomputable section
namespace EllipticAffineFrobeniusPoints
open Finset Polynomial GuardedEllipticArithmetic FastEllipticModelFibres
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]

lemma scalar_fixed (f : ZMod p→+*K) (x : K) : x^p=x ↔ ∃ a : ZMod p,f a=x := by
  constructor
  · intro e
    let F : (ZMod p)[X] := X^p-X
    have fp := (Fact.out : p.Prime).one_lt
    have size : F.natDegree=p := Polynomial.natDegree_X_pow_sub_X fp
    have roots : F.roots=(univ : Finset (ZMod p)).val := by
      have h := FiniteField.roots_X_pow_card_sub_X (ZMod p)
      rwa [ZMod.card] at h
    have n : Multiset.card (F.roots)=F.natDegree := by rw [roots,←card_def,card_univ,ZMod.card,size]
    have map_eq := roots_map_of_injective_of_card_eq_natDegree (p:=F) f.injective n
    have FM : F.map f=(X^p-X:K[X]) := by simp [F]
    have m : x∈(F.map f).roots := by
      rw [FM,mem_roots (Polynomial.X_pow_sub_X_ne_zero fp)]
      change (X^p-X:K[X]).eval x=0
      simpa only [eval_sub,eval_pow,eval_X,sub_eq_zero] using e
    rw [←map_eq] at m
    obtain ⟨a,_,eq⟩:=Multiset.mem_map.mp m
    exact ⟨a,eq⟩
  · rintro ⟨a,rfl⟩
    rw [←map_pow,ZMod.pow_card]

/-- The affine coordinates fixed by the actual `p`th-power operation, over
any extension of the prime field. -/
def AffineFixed (f : ZMod p→+*K) (a b : ZMod p) :=
  {xy : K×K // xy.2^2=xy.1^3+f a*xy.1+f b ∧ xy.1^p=xy.1 ∧ xy.2^p=xy.2}

def embed (f : ZMod p→+*K) (a b : ZMod p) : AffineLocus (model a b) → AffineFixed f a b := fun xy=>
  ⟨(f xy.1.1,f xy.1.2), by
    have h:=congrArg f ((modelEquation a b xy.1.1 xy.1.2).mp xy.2)
    simpa only [map_pow,map_add,map_mul] using h,
   (scalar_fixed f _).mpr ⟨xy.1.1,rfl⟩,(scalar_fixed f _).mpr ⟨xy.1.2,rfl⟩⟩

theorem bijective (f : ZMod p→+*K) (a b : ZMod p) : Function.Bijective (embed f a b) := by
  constructor
  · intro x y e
    have xx : f x.1.1=f y.1.1 := congrArg (fun z : AffineFixed f a b=>z.1.1) e
    have yy : f x.1.2=f y.1.2 := congrArg (fun z : AffineFixed f a b=>z.1.2) e
    exact Subtype.ext (Prod.ext (f.injective xx) (f.injective yy))
  · intro xy
    obtain ⟨x,hx⟩ := (scalar_fixed f _).mp xy.2.2.1
    obtain ⟨y,hy⟩ := (scalar_fixed f _).mp xy.2.2.2
    have q : y^2=x^3+a*x+b := by
      apply f.injective
      simpa only [map_pow,map_add,map_mul,hx,hy] using xy.2.1
    exact ⟨⟨(x,y),(modelEquation a b x y).mpr q⟩,Subtype.ext (Prod.ext hx hy)⟩

/-- Exactly one distinguished point at infinity and the affine fixed locus.
This uses the actual finite point type of the curve sampled by the recognizer. -/
def points (f : ZMod p→+*K) (a b : ZMod p) (smooth : (model a b).Δ≠0) :
    (model a b).toAffine.Point ≃ Unit⊕AffineFixed f a b :=
  (pointEquiv (model a b) smooth).trans (Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.ofBijective (embed f a b) (bijective f a b)))

lemma cardinal (f : ZMod p→+*K) (a b : ZMod p) (smooth : (model a b).Δ≠0) :
    Nat.card (model a b).toAffine.Point=Nat.card (Unit⊕AffineFixed f a b) :=
  Nat.card_congr (points f a b smooth)

end EllipticAffineFrobeniusPoints
set_option linter.hashCommand false in
#print axioms EllipticAffineFrobeniusPoints.scalar_fixed
set_option linter.hashCommand false in
#print axioms EllipticAffineFrobeniusPoints.cardinal
