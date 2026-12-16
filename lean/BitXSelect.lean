module

public import BitXStruct

@[expose] public section

/-! A sum of records uses its constructor number followed by fields.
Selection evaluates only the branch named by the tag. -/
namespace BitXCode
universe u v

theorem eq_rule {A : Sort u} {a : A} (M : (b : A) → a = b → Sort v)
    (R : ∀ b h, Rel (M b h)) (x : M a rfl) {b} (h : a = b) {c ρ}
    (pf : Realizes (R a rfl) x c ρ) : Realizes (R b h) (@Eq.rec A a M x b h) c ρ := by
  cases h
  exact pf

def variantTag (k : ℕ) (v : T) := v = T.tag k

theorem tag_rule (k : ℕ) (ρ : T) : Fields (variantTag k) (.literal (.tag k)) ρ :=
  ⟨_,.literal,rfl⟩

def selectTag (s : T) : List T → T
  | [] => .literal .nil
  | c::cs => .branch s c (selectTag (.snd s) cs)

def selectAt : List T → ℕ → T
  | [], _ => .literal .nil
  | c::_, 0 => c
  | _::cs, k+1 => selectAt cs k

theorem select_eval {v ρ : T} (s : T) (cs : List T) (k : ℕ)
    (tag : Eval s ρ (.tag k)) (ev : Eval (selectAt cs k) ρ v) :
    Eval (selectTag s cs) ρ v := by
  induction cs generalizing k s with
  | nil => exact ev
  | cons c cs ih =>
    cases k with
    | zero => exact .no tag ev
    | succ k => exact .yes tag (ih (.snd s) k (.snd tag) ev)

theorem select_rule (P : T → Prop) (s : T) (cs : List T) (k : ℕ) (ρ : T)
    (ht : Fields (variantTag k) s ρ) (hc : Fields P (selectAt cs k) ρ) :
    Fields P (selectTag s cs) ρ := by
  obtain ⟨v,e,h⟩ := ht
  obtain ⟨x,ex,hx⟩ := hc
  change v = .tag k at h
  subst v
  exact ⟨x,select_eval s cs k e ex,hx⟩

theorem impossible {A : Sort u} (R : Rel A) (a : A) (h : False) (ρ : T) :
    Realizes R a (.literal .nil) ρ := h.elim

end BitXCode
