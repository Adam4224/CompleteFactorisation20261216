module

public import LPPReducedEmbeddingCard
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! Astra 6.2. The usual evaluation isomorphism after extending a
finite reduced prime-field algebra to the algebraic closure. -/
noncomputable section
namespace LPPReducedEvaluation
open LPPActualFrobenius
open scoped TensorProduct BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 14500

variable {q : ℕ} [Fact q.Prime]

abbrev Ground (q : ℕ) := ZMod q

variable (A : Type*) [CommRing A] [Algebra (Ground q) A]

def asAlg (f : A→+*Closure q) : A→ₐ[Ground q] Closure q where
  toRingHom := f
  commutes' z := DFunLike.congr_fun
    (Subsingleton.elim (f.comp (algebraMap (Ground q) A))
      (algebraMap (Ground q) (Closure q))) z

def evaluate : A→ₗ[Ground q] ((A→+*Closure q)→Closure q) :=
  LinearMap.pi fun f=> (asAlg A f).toLinearMap

def tensorEval : Closure q ⊗[Ground q] A→ₗ[Closure q] ((A→+*Closure q)→Closure q) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton (Closure q)
      (A→ₗ[Ground q] ((A→+*Closure q)→Closure q)) (evaluate (q:=q) A))

@[simp] theorem tensorEval_apply (z : Closure q) (a : A) (f : A→+*Closure q) :
    tensorEval A (z ⊗ₜ[Ground q] a) f=z*f a := rfl

theorem chars_independent :
    LinearIndependent (Closure q) (fun f : A→+*Closure q=>(f:A→Closure q)) := by
  exact (linearIndependent_monoidHom A (Closure q)).comp
    (fun f : A→+*Closure q=>f.toMonoidHom) (fun _ _ e=>RingHom.ext (fun a=>congrArg (fun h : A→*Closure q=>h a) e))

theorem tensorEval_surj [Finite A] : Function.Surjective (tensorEval (q:=q) A) := by
  classical
  let K := Closure q
  let H := A→+*K
  let E := tensorEval (q:=q) A
  letI : Finite H := finiteHom _ _
  letI : Fintype H := Fintype.ofFinite _
  apply LinearMap.range_eq_top.mp
  by_contra hn
  obtain ⟨g,gn,inc⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range E) (lt_of_le_of_ne le_top hn)
  let c : H→K := fun f=>g (Pi.single f 1)
  have gval (v : H→K) : g v=∑ f,c f*v f := by
    have repr : (∑ f,v f • Pi.single f (1:K))=v := by
      funext x
      rw [Finset.sum_apply,Finset.sum_eq_single x]
      · simp
      · intro i _ ne
        simp [Pi.single_eq_of_ne ne.symm]
      · simp
    calc g v = g (∑f : H,v f • (Pi.single f (1:K) : H→K)) := congrArg g repr.symm
         _ = _ := by
           rw [map_sum];apply Finset.sum_congr rfl;intro i _
           rw [map_smul,smul_eq_mul,mul_comm]
  have rel : (∑ f,c f • (f:A→K))=0 := by
    funext a
    have h := LinearMap.mem_ker.mp (inc (LinearMap.mem_range_self E ((1:K) ⊗ₜ[Ground q] a)))
    rw [gval] at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    change (∑f : H,c f*((1:K)*f a))=0 at h
    simpa only [one_mul] using h
  have c0 := Fintype.linearIndependent_iff.mp (chars_independent (q:=q) A) c rel
  apply gn
  apply LinearMap.ext
  intro v
  rw [gval]
  simp only [c0,zero_mul,Finset.sum_const_zero,LinearMap.zero_apply]

theorem tensor_rank (B : Type*) [AddCommGroup B] [Module (Ground q) B] :
    Module.finrank (Closure q) (Closure q⊗[Ground q]B) =
      Module.finrank (Ground q) B := by
  let b := Module.Free.chooseBasis (Ground q) B
  rw [Module.finrank_eq_nat_card_basis (Algebra.TensorProduct.basis (Closure q) b),
    Module.finrank_eq_nat_card_basis b]

theorem ring_rank [Finite A] [IsReduced A] :
    Module.finrank (Ground q) A=Nat.card (A→+*Closure q) := by
  letI : Fintype A := Fintype.ofFinite A
  have q0 : (q:A)=0 := by rw [←map_natCast (algebraMap (Ground q) A),ZMod.natCast_self,map_zero]
  have ev := LPPReducedEmbeddingCard.exact_card A q0
  have ac := Module.card_eq_pow_finrank (K:=Ground q) (V:=A)
  rw [ZMod.card,←Nat.card_eq_fintype_card,ev] at ac
  exact (Nat.pow_right_injective (Fact.out : q.Prime).one_lt ac).symm

theorem tensorEval_bijective [Finite A] [IsReduced A] :
    Function.Bijective (tensorEval (q:=q) A) := by
  letI : Fintype (A→+*Closure q) := @Fintype.ofFinite _ (finiteHom _ _)
  letI : Module.Finite (Closure q) (Closure q⊗[Ground q] A) := by
    let b := Module.Free.chooseBasis (Ground q) A
    exact Module.Finite.of_basis (Algebra.TensorProduct.basis (Closure q) b)
  have h : Module.finrank (Closure q) (Closure q⊗[Ground q] A)=
      Module.finrank (Closure q) ((A→+*Closure q)→Closure q) := by
    rw [tensor_rank,ring_rank,Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mpr (tensorEval_surj A),
    tensorEval_surj A⟩

def iso [Finite A] [IsReduced A] :
    (Closure q⊗[Ground q] A)≃ₗ[Closure q]((A→+*Closure q)→Closure q) :=
  LinearEquiv.ofBijective (tensorEval A) (tensorEval_bijective A)

theorem natural {B : Type*} [CommRing B] [Algebra (Ground q) B] (h : A→ₐ[Ground q] B) :
    (tensorEval B).comp (h.toLinearMap.baseChange (Closure q)) =
      (LinearMap.funLeft (Closure q) (Closure q) (fun f : B→+*Closure q=>f.comp h.toRingHom)).comp
        (tensorEval A) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z a
  funext f
  rfl

end LPPReducedEvaluation

set_option linter.hashCommand false in
#print axioms LPPReducedEvaluation.iso

set_option linter.hashCommand false in
#print axioms LPPReducedEvaluation.natural
