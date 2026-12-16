module

public import NativeProbeLiteralProposal

@[expose] public section

/-! Astra 6.2. The actual proposal is compared before any accept/reject
conditioning. Only bounded scalar exhaustion and the native splitting
tree contribute an error. -/
noncomputable section
namespace NativeProbeLiteralProposalLaw

open NativeProbeLiteralProposal NativeProbeBinaryScalar NativeProbePrimeAddress NativeProbeOrderedRoots
open PrivateVirtualUniform NativeProbeFiniteCoupling Polynomial Finset SignedCertificates
open scoped Classical BigOperators
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000

theorem uniform_map {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]
    (f : A→S) (equal : ∀q r,prob (fun a=>f a=q)=prob (fun a=>f a=r))
    (test : S→Prop) :
    prob (fun a=>test (f a))=prob test := by
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  let e := box f equal (f a₀)
  letI : Nonempty (Fiber f (f a₀)) := ⟨⟨a₀,rfl⟩⟩
  change prob (fun a=>test (e a).1)=prob test
  exact (prob_equiv e (fun p=>test p.1)).trans (prob_fst _)

theorem product_law {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A→B→Prop) (q : A→C→Prop) (h : ∀a,prob (p a)=prob (q a)) :
    prob (fun t : A×B=>p t.1 t.2)=prob (fun t : A×C=>q t.1 t.2) := by
  rw [prob_prod p,prob_prod q]
  simp_rw [h]

theorem product_bound {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (test : A→B→Prop) (price : ℝ) (h : ∀a,prob (test a)≤price) :
    prob (fun t : A×B=>test t.1 t.2)≤price := by
  rw [prob_prod test]
  exact (avg_mono h).trans_eq (avg_const _)

variable (f : ℤ[X]) (x d b : ℕ)

def projectEquiv : Aug x d b ≃ Tape x d b × Fin d where
  toFun a := (actualTape x d b a,a.2.1.2)
  invFun a := (a.1.1,((a.1.2.1,a.2),a.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem choice_live (H : Guard f x d) : Nonempty (Choice x) := by
  have q := Nat.div_lt_self H.x_pos (by decide : 1<2)
  exact ⟨⟨0,by omega⟩⟩

theorem project (H : Guard f x d) (test : Tape x d b→Prop) :
    prob (fun t : Aug x d b=>test (actualTape x d b t))=prob test := by
  letI : Nonempty (Fin d) := ⟨⟨0,by have := H.size; omega⟩⟩
  exact (prob_equiv (projectEquiv x d b) (fun a=>test a.1)).trans (prob_fst _)

theorem index_completed (a : Choice x) (H : Guard f x d) (test : Fin d→Prop) :
    prob (fun t : IndexTape x d b×Fin d=>test (rank f x d a H (fill (index x d b) t)))=prob test := by
  letI : Nonempty (Fin d) := ⟨⟨0,by have := H.size; omega⟩⟩
  have h := draw_equal d (wordSize x d) b (le_max_right (width x) (width d))
  calc
    _ = prob (fun q=>test (rank f x d a H q)) :=
      uniform_map (fill (index x d b)) (filled_equal _ h) _
    _ = _ := prob_equiv (rank f x d a H) _

theorem ref_uniform (H : Guard f x d) (test : NativeProbeStoppedLaw.Raw x d→Prop) :
    prob (fun t : Aug x d b=>test (ref f x d b H t))=prob test := by
  let pred (a : Choice x) (t : (IndexTape x d b×Fin d)×RootTape x d b) :=
    test (ref f x d b H (a,t))
  let q (a : Choice x) (i : Fin d) := test (rawEquiv x d (a,i))
  calc
    _ = prob (fun t : Choice x×Fin d=>q t.1 t.2) := by
      apply product_law pred q
      intro a
      change prob (fun t : (IndexTape x d b×Fin d)×RootTape x d b=>
        q a (rank f x d a H (fill (index x d b) t.1)))=prob (q a)
      exact (prob_fst (B:=RootTape x d b) _).trans (index_completed f x d b a H (q a))
    _ = _ := uniform_value x d test

theorem root_failure (a : Choice x) (hp : (value a).Prime) (H : Guard f x d) :
    prob (fun t : RootTape x d b=>rootList f x d b a hp H t=none) ≤
      (d:ℝ)*(7/9:ℝ)^b+(d:ℝ)^2*(b:ℝ)*(1/2:ℝ)^b := by
  letI : Fact (value a).Prime := ⟨hp⟩
  have hm := monic_normalize (H.good a)
  have deg : (normalize (reduced f (value a))).natDegree≤d :=
    (natDegree_le_of_dvd (normalize_dvd_iff.mpr (dvd_rfl : reduced f (value a) ∣ reduced f (value a))) (H.good a)).trans
      (natDegree_map_le.trans H.degree)
  have exact := NativeProbeRootProbability.execution_price _ hm (wordSize x d) d b
    (root_width x d a) H.size deg (H.large a)
  calc
    _ = prob (fun t : RootTape x d b=>fieldRun f x d b a hp H t=none) :=
      sameProb _ _ _ _ (rootList_failure f x d b a hp H)
    _ ≤ _ := exact

theorem idx_fault (H : Guard f x d) :
    prob (fun t : Aug x d b=>index x d b t.2.1.1=none)≤(1/2:ℝ)^b := by
  letI : Nonempty (Choice x) := choice_live f x d H
  letI : Nonempty (Fin d) := ⟨⟨0,by have := H.size; omega⟩⟩
  let test (t : IndexTape x d b) := index x d b t=none
  have price := draw_failure d (wordSize x d) b (by have := H.size; omega) (le_max_right (width x) (width d))
  calc
    _ = prob (fun t : (IndexTape x d b×Fin d)×RootTape x d b=>test t.1.1) := by
      let e := Equiv.prodComm (Choice x) ((IndexTape x d b×Fin d)×RootTape x d b)
      exact (prob_equiv e (fun t=>test t.1.1.1)).trans (prob_fst (B:=Choice x) (fun t : (IndexTape x d b×Fin d)×RootTape x d b=>test t.1.1))
    _ = prob (fun t : IndexTape x d b×Fin d=>test t.1) := prob_fst (B:=RootTape x d b) (fun t : IndexTape x d b×Fin d=>test t.1)
    _ = prob test := prob_fst (B:=Fin d) test
    _ ≤ _ := price

theorem root_fault (H : Guard f x d) :
    prob (fun t : Aug x d b=>rootFault f x d b H (actualTape x d b t))≤
      (d:ℝ)*(7/9:ℝ)^b+(d:ℝ)^2*(b:ℝ)*(1/2:ℝ)^b := by
  letI : Nonempty (Choice x) := choice_live f x d H
  letI : Nonempty (Fin d) := ⟨⟨0,by have := H.size; omega⟩⟩
  let pred (a : Choice x) (t : (IndexTape x d b×Fin d)×RootTape x d b) :=
    rootFault f x d b H (a,(t.1.1,t.2))
  let debit := (d:ℝ)*(7/9:ℝ)^b+(d:ℝ)^2*(b:ℝ)*(1/2:ℝ)^b
  apply product_bound pred debit
  intro a
  by_cases hp : (value a).Prime
  · calc
      _ = prob (fun t : (IndexTape x d b×Fin d)×RootTape x d b=>rootList f x d b a hp H t.2=none) :=
        sameProb _ _ _ _ (fun t=>⟨fun h=>h.elim (fun _ hz=>hz),fun h=>⟨hp,h⟩⟩)
      _ = prob (fun t : RootTape x d b=>rootList f x d b a hp H t=none) := by
        let e := Equiv.prodComm (IndexTape x d b×Fin d) (RootTape x d b)
        exact (prob_equiv e (fun t=>rootList f x d b a hp H t.1=none)).trans (prob_fst (B:=IndexTape x d b×Fin d) (fun t : RootTape x d b=>rootList f x d b a hp H t=none))
      _ ≤ _ := root_failure f x d b a hp H
  · calc
      _ = prob (fun _ : (IndexTape x d b×Fin d)×RootTape x d b=>False) :=
        sameProb _ _ _ _ (fun _=>⟨fun h=>h.elim (fun k _=>hp k),False.elim⟩)
      _ ≤ _ := by rw [prob_false]; dsimp [debit]; positivity

def debit : ℝ := (d:ℝ)*(7/9:ℝ)^b+((d:ℝ)^2*(b:ℝ)+1)*(1/2:ℝ)^b

theorem fault_price (H : Guard f x d) :
    prob (fault f x d b H)≤debit d b := by
  apply (prob_or _ _).trans
  have h := add_le_add (root_fault f x d b H) (idx_fault f x d b H)
  unfold debit
  rw [add_mul,one_mul]
  exact h.trans_eq (add_assoc _ _ _)

end NativeProbeLiteralProposalLaw
