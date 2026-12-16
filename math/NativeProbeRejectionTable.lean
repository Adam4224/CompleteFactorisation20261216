module

public import NativeProbeFiniteCoupling

@[expose] public section

/-! Astra 6.2. The returned dependent array consists of the literal
optional coordinates. Independent filled copies give the exact ideal
Cartesian population, with every erased output charged on the original tape. -/
noncomputable section
namespace NativeProbeRejectionTable

open PrivateVirtualUniform NativeProbeFiniteCoupling Finset
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

def assemble {I : Type*} {S : I→Type*} (draw : ∀i,Option (S i)) : Option (∀i,S i) :=
  if h : ∀i,(draw i).isSome then some (fun i=>(draw i).get (h i)) else none

theorem assemble_some {I : Type*} {S : I→Type*} (draw : ∀i,Option (S i)) (table : ∀i,S i)
    (h : ∀i,draw i=some (table i)) : assemble draw=some table := by
  unfold assemble
  have live (i : I) : (draw i).isSome := by rw [h i]; rfl
  rw [dif_pos live]
  congr
  funext i
  exact Option.some.inj ((Option.some_get (live i)).trans (h i))

theorem assemble_law {I : Type*} {S : I→Type*} (draw : ∀i,Option (S i)) (table : ∀i,S i) :
    assemble draw=some table ↔ ∀i,draw i=some (table i) := by
  refine ⟨?_,assemble_some draw table⟩
  intro h
  unfold assemble at h
  split at h
  next live =>
    have eq := Option.some.inj h
    intro i
    rw [← congrFun eq i]
    exact (Option.some_get (live i)).symm
  next absent => cases h

def Bad {S : Type*} (good : S→Prop) (o : Option S) : Prop :=
  ¬ ∃s, o=some s ∧ good s

theorem bad_some {S : Type*} (good : S→Prop) (s : S) :
    Bad good (some s) ↔ ¬good s := by simp [Bad]

theorem any_none {I : Type*} {S : I→Type*} (draw : ∀i,Option (S i)) (h : ¬∃i,draw i=none) :
    ∀i, ∃s,draw i=some s := by
  intro i
  cases hv : draw i with
  | none => exact (h ⟨i,hv⟩).elim
  | some s => exact ⟨s,rfl⟩

theorem assemble_bad {I : Type*} {S : I→Type*} (draw : ∀i,Option (S i))
    (good : ∀i,S i→Prop)
    (bad : Bad (fun t=>∀i,good i (t i)) (assemble draw)) :
    ∃i,Bad (good i) (draw i) := by
  by_contra! h
  simp only [Bad,not_not] at h
  choose s hs hg using h
  apply bad
  exact ⟨s,assemble_some draw s hs,hg⟩

theorem bad_price {I : Type*} [Fintype I] {A S : I→Type*}
    [∀i,Fintype (A i)] [∀i,Nonempty (A i)] [∀i,Fintype (S i)] [∀i,Nonempty (S i)]
    (draw : ∀i,A i→Option (S i))
    (equal : ∀i (s t : S i),prob (fun a=>draw i a=some s)=prob (fun a=>draw i a=some t))
    (good : (∀i,S i)→Prop) :
    prob (fun a : ∀i,A i=>Bad good (assemble (fun i=>draw i (a i)))) ≤
      prob (fun table : ∀i,S i=>¬good table)+∑ i,prob (fun a=>draw i a=none) := by
  let T (i : I) := A i×S i
  let fallback : (∀i,T i)→(∀i,S i) := fun tape i=>fill (draw i) (tape i)
  let actual : (∀i,T i)→Option (∀i,S i) := fun tape=>assemble (fun i=>draw i (tape i).1)
  let e := splitPi A S
  have project :
      prob (fun t : ∀i,T i=>Bad good (actual t)) =
      prob (fun a : ∀i,A i=>Bad good (assemble (fun i=>draw i (a i)))) :=
    (prob_equiv e (fun ts=>Bad good (assemble (fun i=>draw i (ts.1 i))))).trans (prob_fst (B:=∀i,S i) (fun a : ∀i,A i=>Bad good (assemble (fun i=>draw i (a i)))))
  have ideal :
      prob (fun tape : ∀i,T i=>¬good (fallback tape)) = prob (fun table : ∀i,S i=>¬good table) :=
    pi_uniform (A:=T) (S:=S) (fun i=>fill (draw i)) (fun i=>filled_equal _ (equal i)) (fun table : ∀i,S i=>¬good table)
  have fault :
      prob (fun tape : ∀i,T i=>∃i,draw i (tape i).1=none) ≤ ∑ i,prob (fun a=>draw i a=none) := by
    apply (prob_union (fun i (tape : ∀i,T i)=>draw i (tape i).1=none)).trans
    apply sum_le_sum
    intro i _
    exact ((prob_pi_at (A:=T) i (fun z : T i=>draw i z.1=none)).trans
      (prob_fst (B:=S i) (fun a : A i=>draw i a=none))).le
  have agree (t : ∀i,T i) (hn : ¬∃i,draw i (t i).1=none) :
      actual t = some (fallback t) := by
    apply assemble_some
    intro i
    obtain ⟨v,hv⟩ := any_none (fun i=>draw i (t i).1) hn i
    rw [hv,show fallback t i=v from fill_on_success _ _ _ hv]
  have law := disagreement actual (fun t=>some (fallback t)) (Bad good)
    (fun t=>∃i,draw i (t i).1=none) agree
  rw [project] at law
  apply law.trans (add_le_add _ fault)
  have corr : (prob (fun t : ∀i,T i=>Bad good (some (fallback t)))) =
      prob (fun t : ∀i,T i=>¬good (fallback t)) :=
    sameProb _ _ _ _ (fun t=>bad_some good _)
  rw [corr,ideal]

theorem field_union {J : Type*} [Fintype J] {A S : J→Type*}
    [∀j,Fintype (A j)] [∀j,Nonempty (A j)]
    (draw : ∀j,A j→Option (S j)) (good : ∀j,S j→Prop) :
    prob (fun tape : ∀j,A j=>Bad (fun out=>∀j,good j (out j)) (assemble (fun j=>draw j (tape j))))
      ≤ ∑ j,prob (fun a=>Bad (good j) (draw j a)) := by
  refine (prob_mono (q:=fun tape : ∀j,A j=>∃j,Bad (good j) (draw j (tape j)))
    (fun tape h=>assemble_bad _ good h)).trans ?_
  apply (prob_union (fun j (tape : ∀j,A j)=>Bad (good j) (draw j (tape j)))).trans
  apply Finset.sum_le_sum
  intro j _
  exact (prob_pi_at (A:=A) j (fun a : A j=>Bad (good j) (draw j a))).le

end NativeProbeRejectionTable
