module

public import BitXBelow

@[expose] public section

namespace BitXCode
universe u

def Fields (P : T → Prop) (c ρ : T) := ∃ v, Eval c ρ v ∧ P v

def more (P Q : T → Prop) (v : T) := P v.left ∧ Q v.right

theorem pack_empty (ρ : T) : Fields (fun _ => True) (.literal .nil) ρ :=
  ⟨_,.literal,trivial⟩

theorem pack (P Q : T → Prop) (c d ρ : T) (hp : Fields P c ρ) (hq : Fields Q d ρ) :
    Fields (more P Q) (.mk c d) ρ := by
  obtain ⟨x,e,h⟩ := hp
  obtain ⟨y,f,k⟩ := hq
  exact ⟨_,.mk e f,h,k⟩

theorem unpackL (P Q : T → Prop) (c ρ : T) (h : Fields (more P Q) c ρ) :
    Fields P (.fst c) ρ := by
  obtain ⟨x,e,p,q⟩ := h
  exact ⟨_,.fst e,p⟩

theorem unpackR (P Q : T → Prop) (c ρ : T) (h : Fields (more P Q) c ρ) :
    Fields Q (.snd c) ρ := by
  obtain ⟨x,e,p,q⟩ := h
  exact ⟨_,.snd e,q⟩

theorem restore {α : Sort u} (R : Rel α) (a : α) (c ρ : T)
    (h : Fields (R a) c ρ) : Realizes R a c ρ := h

theorem dec_intro (p : Prop) (ρ : T) :
    Realizes (Arrow RB (fun b => Arrow (Erased (b.Reflects p)) (fun _ => RD p)))
      (@Decidable.intro p) (.lam (.lam (.fst .outer))) ρ := by
  apply Realizes.lam
  intro b v h
  apply Realizes.lam
  exact fun _ _ _ => ⟨_,Eval.left .outer,h⟩

theorem dec_rec (p : Prop) {M : Decidable p → Sort u}
    (Q : ∀ a, Rel (M a)) (ρ : T) :
    Realizes (Arrow (Arrow RB (fun b => Arrow (Erased (b.Reflects p))
      (fun h => Q (.intro b h)))) (fun _ => Arrow (RD p) Q))
      (@Decidable.rec p M) (.lam (.lam (.app (.app (.fst .outer) .arg) (.literal .nil)))) ρ := by
  apply Realizes.lam
  intro f v hv
  apply Realizes.lam
  rintro ⟨b,h⟩ t ht
  obtain ⟨g,eg,hg⟩ := hv b t ht
  obtain ⟨y,ey,hy⟩ := hg h .nil rfl
  exact ⟨y,ey.run (eg.run (Eval.left .outer) .arg) .literal,hy⟩

theorem dec_val (p : Prop) (ρ : T) :
    Realizes (Arrow (RD p) (fun _ => RB)) (@Decidable.decide p) (.lam .arg) ρ :=
  decide_rule p ρ

end BitXCode
