module

public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. Finite uniform maps, completion of a rejected draw, and
transport of actual addressed product tapes by equicardinal fibres. -/
noncomputable section
namespace NativeProbeFiniteCoupling

open PrivateVirtualUniform Finset
open scoped BigOperators Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

theorem sameProb {A : Type*} (i j : Fintype A) (f g : A→Prop)
    (same : ∀x,f x↔g x) : @prob A i f = @prob A j g := by
  have eq : i=j := Subsingleton.elim _ _
  subst j
  exact congrArg (@prob A i) (funext (fun x=>propext (same x)))

theorem prob_const {A : Type*} [Fintype A] [Nonempty A] (p : Prop) :
    prob (fun _ : A=>p) = indicator p := avg_const _

theorem prob_compl {A : Type*} [Fintype A] [Nonempty A] (p : A→Prop) :
    prob (fun x=>¬p x) = 1-prob p := by
  have live : (Fintype.card A:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have term (a : A) : indicator (¬p a)=1-indicator (p a) := by
    by_cases h : p a <;> simp [indicator,h]
  unfold prob
  simp_rw [term]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,div_self live]
theorem prob_point {S : Type*} [Fintype S] (y : S) :
    prob (fun z=>z=y) = 1/(Fintype.card S:ℝ) := by
  haveI : Nonempty S := ⟨y⟩
  rw [prob_card]
  have single : ((univ : Finset S).filter (fun z=>z=y)) = {y} := by ext; simp
  rw [single,card_singleton,Nat.cast_one]

theorem disagreement {A : Type*} [Fintype A] {B : Type*} (f g : A→B) (bad : B→Prop)
    (fault : A→Prop) (agree : ∀a,¬fault a → f a=g a) :
    prob (fun a=>bad (f a)) ≤ prob (fun a=>bad (g a)) + prob fault := by
  apply (prob_mono (q:=fun a=>bad (g a) ∨ fault a) ?_).trans (prob_or _ _)
  intro a h
  by_cases ha : fault a
  · exact Or.inr ha
  · exact Or.inl ((agree a ha) ▸ h)

abbrev Fiber {A S : Type*} (f : A→S) (s : S) := {a : A // f a=s}

theorem fibre_card {A S : Type*} [Fintype A] [Nonempty A] (f : A→S) {s t : S}
    (eq : prob (fun a=>f a=s)=prob (fun a=>f a=t)) :
    Fintype.card (Fiber f s)=Fintype.card (Fiber f t) := by
  rw [prob_card,prob_card] at eq
  have n : (Fintype.card A:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have e := (div_left_inj' n).mp eq
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact_mod_cast e

def box {A S : Type*} [Fintype A] [Nonempty A] (f : A→S)
    (equal : ∀s t,prob (fun a=>f a=s)=prob (fun a=>f a=t)) (s₀ : S) :
    A ≃ S×Fiber f s₀ :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun s=>Fintype.equivOfCardEq (fibre_card f (equal s s₀)))).trans
      (Equiv.sigmaEquivProd S (Fiber f s₀)))

@[simp] theorem box_fst {A S : Type*} [Fintype A] [Nonempty A] (f : A→S) (equal)
    (s₀ : S) (a : A) : (box f equal s₀ a).1=f a := rfl

def splitPi {I : Type*} (A B : I→Type*) :
    (∀i,A i×B i) ≃ (∀i,A i)×(∀i,B i) where
  toFun k := (fun i=>(k i).1,fun i=>(k i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv k := funext (fun i=>Prod.eta (k i))
  right_inv _ := rfl

theorem pi_uniform {I : Type*} [Fintype I] {A S : I→Type*}
    [∀i,Fintype (A i)] [∀i,Nonempty (A i)] [∀i,Fintype (S i)]
    (f : ∀i,A i→S i)
    (eq : ∀i (s t : S i),prob (fun a=>f i a=s)=prob (fun a=>f i a=t))
    (p : (∀i,S i)→Prop) :
    prob (fun tape : ∀i,A i => p (fun i=>f i (tape i))) = prob p := by
  let first (i : I) : A i := Classical.choice (inferInstance : Nonempty (A i))
  let F (i : I) := Fiber (f i) (f i (first i))
  haveI live (i : I) : Nonempty (F i) := ⟨⟨first i,rfl⟩⟩
  let e : (∀i,A i) ≃ (∀i,S i)×(∀i,F i) :=
    (Equiv.piCongrRight (fun i=>box (f i) (eq i) (f i (first i)))).trans (splitPi S F)
  calc
    _ = prob (fun tape : ∀i,A i=>p (e tape).1) := rfl
    _ = prob (fun z : (∀i,S i)×(∀i,F i)=>p z.1) := prob_equiv e (fun z : (∀i,S i)×(∀i,F i)=>p z.1)
    _ = prob p := prob_fst p

def fill {A S : Type*} (run : A→Option S) (a : A×S) : S :=
  (run a.1).getD a.2

theorem fill_on_success {A S : Type*} (run : A→Option S) (a : A×S) (s : S)
    (h : run a.1=some s) : fill run a=s := by simp [fill,h]

theorem filled_mass {A S : Type*} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (run : A→Option S) (s : S) :
    prob (fun a : A×S => fill run a=s) =
      prob (fun a=>run a=some s) +
        prob (fun a=>run a=none)*(1/(Fintype.card S:ℝ)) := by
  rw [prob_prod (fun a z=>fill run (a,z)=s)]
  have term (a : A) :
      prob (fun z=>fill run (a,z)=s) =
      indicator (run a=some s) + indicator (run a=none)*(1/(Fintype.card S:ℝ)) := by
    cases h : run a with
    | none => simp [fill,h,indicator,prob_point]
    | some t => simp [fill,h,indicator,prob_const]
  simp_rw [term]
  rw [sum_add_distrib,← sum_mul,add_div]
  unfold prob
  ring

theorem filled_equal {A S : Type*} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (run : A→Option S)
    (equal : ∀s t,prob (fun a=>run a=some s)=prob (fun a=>run a=some t))
    (s t : S) :
    prob (fun a : A×S=>fill run a=s)=prob (fun a : A×S=>fill run a=t) := by
  rw [filled_mass,filled_mass,equal s t]

end NativeProbeFiniteCoupling
