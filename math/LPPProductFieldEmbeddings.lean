module

public import LPPFiniteFieldFrobeniusOrbit
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-! Astra 6.2. Ring maps from a finite product of residue fields to a
field factor through one and only one coordinate. -/
noncomputable section
namespace LPPProductFieldEmbeddings
open scoped BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 14500

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : ι→Type*) [∀ i,CommRing (A i)] (K : Type*) [Field K]

private def idempotent (i : ι) : ∀ j,A j := Pi.single i 1

private theorem singleMul (i : ι) (x y : A i) :
    Pi.single i (x*y)=Pi.single i x*Pi.single i y := by
  funext j
  by_cases e : j=i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne e]

private theorem component (f : (∀ i,A i)→+*K) : ∃ i,f (idempotent A i)=1 := by
  classical
  by_contra! h
  have z (i : ι) : f (idempotent A i)=0 := by
    have ide : IsIdempotentElem (f (idempotent A i)) := by
      unfold IsIdempotentElem idempotent
      rw [←map_mul,←singleMul,one_mul]
    exact Or.resolve_right (IsIdempotentElem.iff_eq_zero_or_one.mp ide) (h i)
  have sum : ∑ i,idempotent A i=1 := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [idempotent]
    · intro i _ hij
      simp [idempotent,Pi.single_eq_of_ne hij.symm]
    · simp
  have E := congrArg f sum
  rw [map_sum,map_one,Finset.sum_eq_zero (fun i _=>z i)] at E
  exact zero_ne_one E

private def fromComponent (i : ι) (f : (∀ i,A i)→+*K) (h : f (idempotent A i)=1) :
    A i→+*K where
  toFun x := f (Pi.single i x)
  map_one' := h
  map_mul' x y := by
    change f (Pi.single i (x*y))=f (Pi.single i x)*f (Pi.single i y)
    rw [singleMul,map_mul]
  map_zero' := by simp
  map_add' x y := by
    change f (Pi.single i (x+y))=f (Pi.single i x)+f (Pi.single i y)
    rw [←map_add,Pi.single_add]

def eval (i : ι) : (∀ i,A i)→+*A i where
  toFun f := f i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def evaluate : (Σ i,A i→+*K) → ((∀ i,A i)→+*K) := fun x=>
  x.2.comp (eval A x.1)

theorem evaluate_surjective : Function.Surjective (evaluate A K) := by
  intro f
  obtain ⟨i,hi⟩ := component A K f
  refine ⟨⟨i,fromComponent A K i f hi⟩,?_⟩
  apply RingHom.ext
  intro x
  have e : Pi.single i (x i)=idempotent A i*x := by
    funext j
    by_cases he : j=i
    · subst j
      simp [idempotent]
    · simp [idempotent,Pi.single_eq_of_ne he]
  change f (Pi.single i (x i))=f x
  rw [e,map_mul,hi,one_mul]

theorem evaluate_injective : Function.Injective (evaluate A K) := by
  rintro ⟨i,f⟩ ⟨j,g⟩ e
  by_cases hij : i=j
  · subst j
    congr 1
    apply RingHom.ext
    intro x
    have h := DFunLike.congr_fun e (Pi.single i x)
    change f ((Pi.single i x) i)=g ((Pi.single i x) i) at h
    simpa only [Pi.single_eq_same] using h
  · have h := DFunLike.congr_fun e (Pi.single i (1:A i))
    change f ((Pi.single i (1:A i)) i)=g ((Pi.single i (1:A i)) j) at h
    simp only [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hij),map_one,map_zero] at h
    exact (one_ne_zero h).elim

def actualEquiv : (Σ i,A i→+*K) ≃ ((∀ i,A i)→+*K) :=
  Equiv.ofBijective (evaluate A K) ⟨evaluate_injective A K,evaluate_surjective A K⟩

theorem actualCard [∀ i,Finite (A i→+*K)] :
    Nat.card ((∀ i,A i)→+*K)=∑ i,Nat.card (A i→+*K) := by
  classical
  letI (i : ι) : Fintype (A i→+*K) := Fintype.ofFinite _
  letI : Finite ((∀ i,A i)→+*K) := Finite.of_surjective (evaluate A K) (evaluate_surjective A K)
  rw [←Nat.card_congr (actualEquiv A K),Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun _ _=>Nat.card_eq_fintype_card.symm)

end LPPProductFieldEmbeddings

set_option linter.hashCommand false in
#print axioms LPPProductFieldEmbeddings.actualEquiv
set_option linter.hashCommand false in
#print axioms LPPProductFieldEmbeddings.actualCard
