module

public import NativeProbeFiniteCoupling

@[expose] public section

/-! Astra 6.2. Operation laws on the fixed rectangular grid of capped
probe attempts. A local comparison is applied to each independently
addressed cell before attempting the first-success scans. -/
noncomputable section
namespace NativeProbeGridLaw

open PrivateVirtualUniform NativeProbeFiniteCoupling Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2350000
set_option maxRecDepth 12000

theorem pi_law {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A]
    (f : A→B) (law : ∀ test : B→Prop,prob (fun a=>test (f a))=prob test)
    (test : (I→B)→Prop) :
    prob (fun a : I→A=>test (fun i=>f (a i)))=prob test := by
  have point (b c : B) : prob (fun a=>f a=b)=prob (fun a=>f a=c) := by
    rw [law (fun z=>z=b),law (fun z=>z=c),prob_point,prob_point]
  exact pi_uniform (I:=I) (A:=fun _=>A) (S:=fun _=>B) (fun _=>f) (fun _=>point) test

theorem grid_law {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Nonempty A]
    (f : A→B) (law : ∀ test : B→Prop,prob (fun a=>test (f a))=prob test)
    (test : (I→J→B)→Prop) :
    prob (fun a : I→J→A=>test (fun i j=>f (a i j)))=prob test :=
  pi_law (I:=I) (fun a : J→A=>fun j=>f (a j)) (fun test=>pi_law f law test) test

theorem grid_fault {I J A : Type*} [Fintype I] [Fintype J] [Fintype A] [Nonempty A]
    (fault : A→Prop) (price : ℝ) (bound : prob fault≤price) :
    prob (fun t : I→J→A=>∃ i j,fault (t i j)) ≤ (Fintype.card I:ℝ)*(Fintype.card J:ℝ)*price := by
  let test (i : I) (t : I→J→A) := ∃ j,fault (t i j)
  have inner : prob (fun t : J→A=>∃ j,fault (t j))≤(Fintype.card J:ℝ)*price := by
    apply (prob_union (fun j (t : J→A)=>fault (t j))).trans
    have rates (j : J) : prob (fun t : J→A=>fault (t j))≤price :=
      (prob_pi_at (A:=fun _=>A) j fault).trans_le bound
    refine (sum_le_sum (fun j _=>rates j)).trans_eq ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
  change prob (fun t : I→J→A=>∃ i,test i t) ≤ _
  apply (prob_union test).trans
  have rate (i : I) : prob (test i)≤(Fintype.card J:ℝ)*price :=
    (prob_pi_at (A:=fun _=>J→A) i (fun t=>∃j,fault (t j))).trans_le inner
  refine (sum_le_sum (fun i _=>rate i)).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem grid_compare {I J A B C R : Type*} [Fintype I] [Fintype J]
    [Fintype A] [Nonempty A] [Fintype B] [Fintype C]
    (act : A→B) (ref : A→C)
    (Aexec : (I→J→B)→R) (Cexec : (I→J→C)→R) (bad : R→Prop)
    (aLaw : ∀p : B→Prop,prob (fun t=>p (act t))=prob p)
    (cLaw : ∀p : C→Prop,prob (fun t=>p (ref t))=prob p)
    (fault : A→Prop) (price : ℝ) (bound : prob fault≤price)
    (agree : ∀t : I→J→A, (∀i j,¬fault (t i j)) →
      Aexec (fun i j=>act (t i j))=Cexec (fun i j=>ref (t i j))) :
    prob (fun w=>bad (Aexec w))≤prob (fun w=>bad (Cexec w)) +
      (Fintype.card I:ℝ)*(Fintype.card J:ℝ)*price := by
  have h := disagreement (fun t : I→J→A=>Aexec (fun i j=>act (t i j)))
    (fun t : I→J→A=>Cexec (fun i j=>ref (t i j))) bad (fun t=>∃i j,fault (t i j))
    (fun t h=>agree t (fun i j hbad=>h ⟨i,j,hbad⟩))
  rw [grid_law act aLaw (fun w=>bad (Aexec w)),grid_law ref cLaw (fun w=>bad (Cexec w))] at h
  exact h.trans (add_le_add_right (grid_fault (I:=I) (J:=J) fault price bound) _)

theorem grid_compare_as {I J A B C R : Type*} [Fintype I] [Fintype J]
    [Fintype A] [Nonempty A] [Fintype B] [Fintype C]
    (finA : Fintype (I→J→B)) (finC : Fintype (I→J→C))
    (act : A→B) (ref : A→C)
    (Aexec : (I→J→B)→R) (Cexec : (I→J→C)→R) (bad : R→Prop)
    (aLaw : ∀p : B→Prop,prob (fun t=>p (act t))=prob p)
    (cLaw : ∀p : C→Prop,prob (fun t=>p (ref t))=prob p)
    (fault : A→Prop) (price : ℝ) (bound : prob fault≤price)
    (agree : ∀t : I→J→A, (∀i j,¬fault (t i j)) →
      Aexec (fun i j=>act (t i j))=Cexec (fun i j=>ref (t i j))) :
    @prob _ finA (fun w=>bad (Aexec w))≤@prob _ finC (fun w=>bad (Cexec w)) +
      (Fintype.card I:ℝ)*(Fintype.card J:ℝ)*price := by
  convert grid_compare act ref Aexec Cexec bad aLaw cLaw fault price bound agree using 1
  · apply sameProb _ _ _ _ (fun _=>Iff.rfl)
  · apply congrArg (fun x=>x+_)
    apply sameProb _ _ _ _ (fun _=>Iff.rfl)
end NativeProbeGridLaw
