module

public import BitYGuard

@[expose] public section

/-! Curried unary and binary adapters for programs selected from uniform
visit bounds. The syntax and exponent are fixed before receiving arguments. -/
namespace BitYSeed
open BitXCode BitYFeasible BitYCost
noncomputable section

variable {S : Type} {e : S → T} {w : S → ℕ} {x : S → T}

theorem uniform (h : Fast e w x) : ∃ p : T, ∃ m : ℕ,
    ∀ s c, Within p (.pair (e s) c) (x s) ((w s+2)^m) := by
  obtain ⟨p,_,⟨m,b⟩,ev⟩ := h
  exact ⟨p,m,fun s c => (ev s c).mono (b s)⟩

def body (h : Fast e w x) := Classical.choose (uniform h)
def exp (h : Fast e w x) := Classical.choose (Classical.choose_spec (uniform h))
theorem priced (h : Fast e w x) (s : S) (c : T) :
    Within (body h) (.pair (e s) c) (x s) ((w s+2)^exp h) :=
  Classical.choose_spec (Classical.choose_spec (uniform h)) s c

def ctx (s : ℕ × ℕ) := T.pair (num s.1) (num s.2)
def wt (s : ℕ × ℕ) := s.1+s.2.size
abbrev Unary (f : ℕ → ℕ) := Fast num Nat.size (fun N => num (f N))
abbrev Binary (x : ℕ → ℕ → T) := Fast ctx wt (fun s => x s.1 s.2)

theorem natural : Num num Nat.size (fun N : ℕ => N) := ⟨Small.scale,Fast.input⟩
theorem firstArg : Bounded ctx wt Prod.fst := by
  have b : Small wt Prod.fst := Small.scale.mono (fun _ => Nat.le_add_right _ _)
  exact ⟨Num.of_small b (Fast.left (y:=fun s => num s.2) Fast.input),b⟩
theorem secondArg : Num ctx wt Prod.snd :=
  ⟨Small.scale.mono (fun _ => Nat.le_add_left _ _),
    Fast.right (x:=fun s => num s.1) Fast.input⟩

variable {f : ℕ → ℕ} {g : ℕ → ℕ → T} {p q ρ : T} {N k i j : ℕ}

def unary (h : Unary f) := T.lam (body h)
def curried (h : Binary g) := T.app (.lam (body h)) (.mk (.fst .outer) .arg)
def binary (h : Binary g) := T.lam (.lam (curried h))

theorem unary_count (h : Unary f) (a : Within p ρ (num N) i) :
    Within (.app (unary h) p) ρ (num (f N)) (i+(N.size+2)^exp h+2) :=
  (Within.app .lam a (priced h N _)).mono (by omega)

theorem core_count (h : Binary g) (k N : ℕ) (ρ : T) :
    Within (curried h) (.pair (num N) (.pair (curried h)
      (.pair (num k) (.pair (.lam (curried h)) ρ)))) (g k N) ((k+N.size+2)^exp h+9) := by
  refine (Within.app .lam (Within.outer.left.mk Within.arg) (priced h (k,N) _)).mono ?_
  unfold wt
  dsimp only
  omega

theorem binary_count (h : Binary g) (a : Within p ρ (num k) i) (b : Within q ρ (num N) j) :
    Within (.app (.app (binary h) p) q) ρ (g k N) (i+j+(k+N.size+2)^exp h+13) :=
  (Within.app (Within.app .lam a .lam) b (core_count h k N ρ)).mono (by omega)

theorem unary_rule (h : Unary f) (ρ : T) :
    Realizes (Arrow RN fun _ => RN) f (unary h) ρ := by
  apply Realizes.lam
  rintro n _ rfl
  exact ⟨_,(priced h n _).value,rfl⟩

theorem binary_rule {A : Type} {R : Rel A} {f : ℕ → ℕ → A}
    (h : Binary g) (rel : ∀ k N, R (f k N) (g k N)) (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => R) f (binary h) ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  exact ⟨_,(core_count h k N ρ).value,rel k N⟩

end
end BitYSeed
set_option linter.hashCommand false in
#print axioms BitYSeed.binary_count
