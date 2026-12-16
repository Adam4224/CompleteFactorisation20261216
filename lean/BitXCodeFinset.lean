module

public import BitXData
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
Represent a quotient by any actual representative, with no run-time
normalization and no choice of a canonical ordering. A Finset stores the
same list as its underlying Multiset. Multiplicity, nodup and completeness
are facts of the logical relation. A Fintype here is the explicit enumeration
given to its constructor, not an evaluator of arbitrary function spaces.
-/
namespace BitXCode
set_option autoImplicit false
universe u v

def RQuot {α : Sort u} (r : α → α → Prop) (R : Rel α) : Rel (Quot r) :=
  fun q t => ∃ a, Quot.mk r a = q ∧ R a t

variable {α : Sort u} {β : Sort v}

theorem quot_mk (r : α → α → Prop) (R : Rel α) (ρ : T) :
    Realizes (Arrow R (fun _ => RQuot r R)) (Quot.mk r) (.lam .arg) ρ := by
  apply Realizes.lam
  intro a t h
  exact ⟨t,.arg,a,rfl,h⟩

/-- Capture the representative function, discard its coherence proof,
and apply that function directly to the retained representative. -/
def quotientCode : T := .lam (.lam (.lam (.app (.fst (.snd (.snd .outer))) .arg)))

theorem quot_lift (r : α → α → Prop) (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (Arrow R (fun _ => S)) (fun f =>
      Arrow (Erased (∀ a b, r a b → f a = f b)) (fun _ =>
        Arrow (RQuot r R) (fun _ => S))))
      (@Quot.lift α r β) quotientCode ρ := by
  apply Realizes.lam
  intro f t hf
  apply Realizes.lam
  intro coh _ _
  apply Realizes.lam
  rintro _ x ⟨a,rfl,ha⟩
  obtain ⟨y,ev,hy⟩ := hf a x ha
  exact ⟨y,ev.run (Eval.left (Eval.right (Eval.right .outer))) .arg,hy⟩

theorem quot_rec (r : α → α → Prop) (R : Rel α) {motive : Quot r → Sort v}
    (S : ∀ q, Rel (motive q)) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => S (Quot.mk r a))) (fun f =>
      Arrow (Erased (∀ (a b : α) (p : r a b),
        Eq.ndrec (motive := motive) (f a) (Quot.sound p) = f b)) (fun _ =>
          Arrow (RQuot r R) S))) (@Quot.rec α r motive) quotientCode ρ := by
  apply Realizes.lam
  intro f t hf
  apply Realizes.lam
  intro coh _ _
  apply Realizes.lam
  rintro _ x ⟨a,rfl,ha⟩
  obtain ⟨y,ev,hy⟩ := hf a x ha
  exact ⟨y,ev.run (Eval.left (Eval.right (Eval.right .outer))) .arg,hy⟩

variable {γ : Type u}

def RMulti (R : Rel γ) : Rel (Multiset γ) :=
  RQuot (List.isSetoid γ).r (RL R)

def RFinset (R : Rel γ) : Rel (Finset γ) := fun s => RMulti R s.val

def RFintype (R : Rel γ) : Rel (Fintype γ) := fun s => RFinset R s.elems

theorem multiset_ofList (R : Rel γ) (ρ : T) :
    Realizes (Arrow (RL R) (fun _ => RMulti R)) (@Multiset.ofList γ) (.lam .arg) ρ :=
  quot_mk _ _ _

def keepFirst : T := .lam (.lam (.fst .outer))

theorem finset_mk (R : Rel γ) (ρ : T) :
    Realizes (Arrow (RMulti R) (fun a => Arrow (Erased a.Nodup) (fun _ => RFinset R)))
      (@Finset.mk γ) keepFirst ρ := by
  apply Realizes.lam
  intro s t hs
  apply Realizes.lam
  intro _ _ _
  exact ⟨_,Eval.left .outer,hs⟩

theorem finset_val (R : Rel γ) (ρ : T) :
    Realizes (Arrow (RFinset R) (fun _ => RMulti R)) (@Finset.val γ) (.lam .arg) ρ := by
  apply Realizes.lam
  intro s t hs
  exact ⟨_,.arg,hs⟩

theorem fintype_mk (R : Rel γ) (ρ : T) :
    Realizes (Arrow (RFinset R) (fun s =>
      Arrow (Erased (∀ x, x ∈ s)) (fun _ => RFintype R))) (@Fintype.mk γ) keepFirst ρ := by
  apply Realizes.lam
  intro s t hs
  apply Realizes.lam
  intro _ _ _
  exact ⟨_,Eval.left .outer,hs⟩

theorem fintype_elems (R : Rel γ) (ρ : T) :
    Realizes (Arrow (RFintype R) (fun _ => RFinset R)) (@Fintype.elems γ) (.lam .arg) ρ := by
  apply Realizes.lam
  intro s t hs
  exact ⟨_,.arg,hs⟩

theorem finset_univ (R : Rel γ) (ρ : T) :
    Realizes (Arrow (RFintype R) (fun _ => RFinset R)) (@Finset.univ γ) (.lam .arg) ρ :=
  fintype_elems _ _

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.quot_rec
