module

public import BitXBelow

@[expose] public section

/-!
Elimination of proof-carrying records, sums, exception results, and
dependent pairs. Indices shared by the caller and type checker are never
recomputed. Subtype and finite-index proofs have the empty representation.
-/
namespace BitXCode
set_option autoImplicit false
universe u v w

def checkedRec : T := .lam (.lam (.app (.app (.fst .outer) .arg) (.literal .nil)))

theorem sub_rec {α : Type u} (R : Rel α) (p : α → Prop) {M : Subtype p → Sort w}
    (Q : ∀ x, Rel (M x)) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => Arrow (Erased (p a)) (fun h => Q ⟨a,h⟩))) (fun _ =>
      Arrow (RS R p) Q)) (@Subtype.rec α p M) checkedRec ρ := by
  apply Realizes.lam
  intro f x hf
  apply Realizes.lam
  rintro ⟨a,h⟩ y hy
  obtain ⟨u,eu,hu⟩ := hf a y hy
  obtain ⟨z,ez,hz⟩ := hu h .nil rfl
  exact ⟨z,ez.run (eu.run (Eval.left .outer) .arg) .literal,hz⟩

theorem fin_rec (n : ℕ) {M : Fin n → Sort w} (Q : ∀ x, Rel (M x)) (ρ : T) :
    Realizes (Arrow (Arrow RN (fun a => Arrow (Erased (a < n)) (fun h => Q ⟨a,h⟩))) (fun _ =>
      Arrow (RF n) Q)) (@Fin.rec n M) checkedRec ρ := by
  apply Realizes.lam
  intro f x hf
  apply Realizes.lam
  rintro ⟨a,h⟩ y hy
  obtain ⟨u,eu,hu⟩ := hf a y hy
  obtain ⟨z,ez,hz⟩ := hu h .nil rfl
  exact ⟨z,ez.run (eu.run (Eval.left .outer) .arg) .literal,hz⟩

theorem unit_rec {M : PUnit.{u} → Sort w} (Q : ∀ x, Rel (M x)) (ρ : T) :
    Realizes (Arrow (Q .unit) (fun _ => Arrow (Erased PUnit.{u}) Q))
      (@PUnit.rec M) (.lam (.lam (.fst .outer))) ρ := by
  apply Realizes.lam
  intro x v h
  apply Realizes.lam
  rintro ⟨⟩ _ _
  exact ⟨_,Eval.left .outer,h⟩

section
variable {α : Type u} {β : Type v}

def RSum (R : Rel α) (S : Rel β) : Rel (Sum α β)
  | .inl a, x => ∃ v, x = .pair (.bit false) v ∧ R a v
  | .inr b, x => ∃ v, x = .pair (.bit true) v ∧ S b v

def RExcept (R : Rel α) (S : Rel β) : Rel (Except α β)
  | .error a, x => ∃ v, x = .pair (.bit false) v ∧ R a v
  | .ok b, x => ∃ v, x = .pair (.bit true) v ∧ S b v

def tagged (b : Bool) : T := .lam (.mk (.literal (.bit b)) .arg)

theorem sum_inl (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow R (fun _ => RSum R S)) (@Sum.inl α β) (tagged false) ρ := by
  apply Realizes.lam
  intro a v h
  exact ⟨_,.mk .literal .arg,_,rfl,h⟩

theorem sum_inr (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow S (fun _ => RSum R S)) (@Sum.inr α β) (tagged true) ρ := by
  apply Realizes.lam
  intro a v h
  exact ⟨_,.mk .literal .arg,_,rfl,h⟩

theorem except_error (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow R (fun _ => RExcept R S)) (@Except.error α β) (tagged false) ρ := by
  apply Realizes.lam
  intro a v h
  exact ⟨_,.mk .literal .arg,_,rfl,h⟩

theorem except_ok (R : Rel α) (S : Rel β) (ρ : T) :
    Realizes (Arrow S (fun _ => RExcept R S)) (@Except.ok α β) (tagged true) ρ := by
  apply Realizes.lam
  intro a v h
  exact ⟨_,.mk .literal .arg,_,rfl,h⟩

def tagRecCode : T := .lam (.lam (.lam
  (.branch (.fst .arg) (.app (index 2) (.snd .arg)) (.app (index 1) (.snd .arg)))))

theorem sum_rec (R : Rel α) (S : Rel β) {M : Sum α β → Sort w}
    (Q : ∀ x, Rel (M x)) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => Q (.inl a))) (fun _ =>
      Arrow (Arrow S (fun b => Q (.inr b))) (fun _ => Arrow (RSum R S) Q)))
      (@Sum.rec α β M) tagRecCode ρ := by
  apply Realizes.lam
  intro left l hl
  apply Realizes.lam
  intro right r hr
  apply Realizes.lam
  intro s x hx
  cases s with
  | inl a =>
    obtain ⟨v,rfl,h⟩ := hx
    obtain ⟨y,ey,hy⟩ := hl a v h
    exact ⟨y,.no (Eval.left .arg) (ey.run (lookup_frame 2 l rfl) (Eval.right .arg)),hy⟩
  | inr b =>
    obtain ⟨v,rfl,h⟩ := hx
    obtain ⟨y,ey,hy⟩ := hr b v h
    exact ⟨y,.yes (Eval.left .arg) (ey.run (lookup_frame 1 r rfl) (Eval.right .arg)),hy⟩

theorem except_rec (R : Rel α) (S : Rel β) {M : Except α β → Sort w}
    (Q : ∀ x, Rel (M x)) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => Q (.error a))) (fun _ =>
      Arrow (Arrow S (fun b => Q (.ok b))) (fun _ => Arrow (RExcept R S) Q)))
      (@Except.rec α β M) tagRecCode ρ := by
  apply Realizes.lam
  intro left l hl
  apply Realizes.lam
  intro right r hr
  apply Realizes.lam
  intro s x hx
  cases s with
  | error a =>
    obtain ⟨v,rfl,h⟩ := hx
    obtain ⟨y,ey,hy⟩ := hl a v h
    exact ⟨y,.no (Eval.left .arg) (ey.run (lookup_frame 2 l rfl) (Eval.right .arg)),hy⟩
  | ok b =>
    obtain ⟨v,rfl,h⟩ := hx
    obtain ⟨y,ey,hy⟩ := hr b v h
    exact ⟨y,.yes (Eval.left .arg) (ey.run (lookup_frame 1 r rfl) (Eval.right .arg)),hy⟩
end

section
variable {α : Sort u} {β : α → Sort v}

def RPSigma (R : Rel α) (S : ∀ a, Rel (β a)) : Rel (PSigma β) :=
  fun a x => ∃ u v, x = .pair u v ∧ R a.1 u ∧ S a.1 a.2 v

theorem psigma_mk (R : Rel α) (S : ∀ a, Rel (β a)) (ρ : T) :
    Realizes (Arrow R (fun a => Arrow (S a) (fun _ => RPSigma R S)))
      (@PSigma.mk α β) pairCode ρ := by
  apply Realizes.lam
  intro a x h
  apply Realizes.lam
  intro b y k
  exact ⟨_,.mk (Eval.left .outer) .arg,_,_,rfl,h,k⟩

theorem psigma_fst (R : Rel α) (S : ∀ a, Rel (β a)) (ρ : T) :
    Realizes (Arrow (RPSigma R S) (fun _ => R)) (@PSigma.fst α β) (.lam (.fst .arg)) ρ := by
  apply Realizes.lam
  rintro _ _ ⟨x,y,rfl,h,_⟩
  exact ⟨_,Eval.left .arg,h⟩

theorem psigma_snd (R : Rel α) (S : ∀ a, Rel (β a)) (ρ : T) :
    Realizes (Arrow (RPSigma R S) (fun x => S x.1)) (@PSigma.snd α β) (.lam (.snd .arg)) ρ := by
  apply Realizes.lam
  rintro _ _ ⟨x,y,rfl,_,h⟩
  exact ⟨_,Eval.right .arg,h⟩

theorem psigma_rec (R : Rel α) (S : ∀ a, Rel (β a)) {M : PSigma β → Sort w}
    (Q : ∀ x, Rel (M x)) (ρ : T) :
    Realizes (Arrow (Arrow R (fun a => Arrow (S a) (fun b => Q ⟨a,b⟩))) (fun _ =>
      Arrow (RPSigma R S) Q)) (@PSigma.rec α β M)
      (.lam (.lam (.app (.app (.fst .outer) (.fst .arg)) (.snd .arg)))) ρ := by
  apply Realizes.lam
  intro f v h
  apply Realizes.lam
  rintro ⟨a,b⟩ _ ⟨x,y,rfl,hx,hy⟩
  obtain ⟨g,eg,hg⟩ := h a x hx
  obtain ⟨z,ez,hz⟩ := hg b y hy
  exact ⟨z,ez.run (eg.run (Eval.left .outer) (Eval.left .arg)) (Eval.right .arg),hz⟩

end
end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.psigma_rec
