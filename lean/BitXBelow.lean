module

public import BitXCases
public import BitXCodeNatRec

@[expose] public section

namespace BitXCode
universe u v w

def RPP {α : Sort u} {β : Sort v} (R : Rel α) (S : Rel β) : Rel (PProd α β) :=
  fun a t => ∃ v w, t = .pair v w ∧ R a.1 v ∧ S a.2 w

variable {α : Sort u} {β : Sort v}

theorem pp_mk (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow R (fun _ => Arrow S (fun _ => RPP R S))) (@PProd.mk α β)
      pairCode ρ := by
  apply Realizes.lam
  intro x a ha
  apply Realizes.lam
  intro y b hb
  exact ⟨_,.mk (Eval.left .outer) .arg,_,_,rfl,ha,hb⟩

theorem pp_left (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (RPP R S) (fun _ => R)) (@PProd.fst α β) (.lam (.fst .arg)) ρ := by
  apply Realizes.lam
  rintro x _ ⟨a,b,rfl,ha,_⟩
  exact ⟨_,Eval.left .arg,ha⟩

theorem pp_right (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow (RPP R S) (fun _ => S)) (@PProd.snd α β) (.lam (.snd .arg)) ρ := by
  apply Realizes.lam
  rintro x _ ⟨a,b,rfl,_,hb⟩
  exact ⟨_,Eval.right .arg,hb⟩


section
variable {α : Type u}
theorem sub_val (R : Rel α) (p : α → Prop) (ρ : T) :
    Realizes (Arrow (RS R p) (fun _ => R)) (@Subtype.val α p) (.lam .arg) ρ := by
  apply Realizes.lam
  exact fun _ _ h => ⟨_,.arg,h⟩

theorem sub_mk (R : Rel α) (p : α → Prop) (ρ : T) :
    Realizes (Arrow R (fun a => Arrow (Erased (p a)) (fun _ => RS R p)))
      (@Subtype.mk α p) (.lam (.lam (.fst .outer))) ρ := by
  apply Realizes.lam
  intro a x hx
  apply Realizes.lam
  exact fun _ _ _ => ⟨x,Eval.left .outer,hx⟩

end

theorem fin_val (n : ℕ) (ρ : T) :
    Realizes (Arrow (RF n) (fun _ => RN)) (@Fin.val n) (.lam .arg) ρ := by
  apply Realizes.lam
  exact fun _ _ h => ⟨_,.arg,h⟩

theorem fin_mk (n : ℕ) (ρ : T) :
    Realizes (Arrow RN (fun a => Arrow (Erased (a < n)) (fun _ => RF n)))
      (@Fin.mk n) (.lam (.lam (.fst .outer))) ρ := by
  apply Realizes.lam
  intro a x hx
  apply Realizes.lam
  exact fun _ _ _ => ⟨x,Eval.left .outer,hx⟩

theorem prod_rec {A : Type u} {B : Type v} (R : Rel A) (S : Rel B)
    {motive : A × B → Sort w} (Q : ∀ a, Rel (motive a)) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => Arrow S (fun b => Q (a,b)))) (fun _ =>
      Arrow (RP R S) Q)) (@Prod.rec A B motive)
      (.lam (.lam (.app (.app (.fst .outer) (.fst .arg)) (.snd .arg)))) ρ := by
  apply Realizes.lam
  intro f v hv
  apply Realizes.lam
  rintro ⟨a,b⟩ _ ⟨x,y,rfl,hx,hy⟩
  obtain ⟨g,eg,hg⟩ := hv a x hx
  obtain ⟨z,ez,hz⟩ := hg b y hy
  exact ⟨z,ez.run (eg.run (Eval.left .outer) (Eval.left .arg)) (Eval.right .arg),hz⟩

def RNBelow {M : ℕ → Sort u} (Q : ∀ i, Rel (M i)) :
    (n : ℕ) → Rel (@Nat.below M n)
  | 0 => Erased _
  | i+1 => RPP (Q i) (RNBelow Q i)

def RLBelow {A : Type v} {M : List A → Sort u} (Q : ∀ xs, Rel (M xs)) :
    (xs : List A) → Rel (@List.below A M xs)
  | [] => Erased _
  | _::xs => RPP (Q xs) (RLBelow Q xs)

theorem unit_elim (ρ : T) :
    Realizes (Erased PUnit.{u}) PUnit.unit (.literal .nil) ρ := ⟨_,.literal,rfl⟩
end BitXCode
