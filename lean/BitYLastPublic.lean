module

public import BitYLastProject
public import BitYLastOutput
public import BitYFlagPublicCount

@[expose] public section

/-! A return from the public reader runs reconstruction only on the
row arm, in the environment containing those exact pivots and bits. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open ReachedPublicCursor (Public)
open BitYFlag (Response RPublic RFamily RPivots)
open Project (tag)
variable {p r f w t ρ v u x y z : T} {i j l N : ℕ}

theorem failed (a : Within p ρ f i)
    (c : Call f w (.pair (.pair v t) .nil) j) (eq : v.left=.tag 0) :
    Output (applyTo p r) ρ w (i+j+1200) := by
  have h := within_eval% loop.right.right.right at (mapEnv f r w ρ) using [BitYResume.go c,tag eq 3]
  exact .inr ⟨_,_,(via a h).mono (by omega)⟩

theorem factor (a : Within p ρ f i)
    (c : Call f w (.pair (.pair v t) .nil) j) (eq : v.left=.tag 2) :
    Output (applyTo p r) ρ w (i+j+1200) := by
  have h := within_eval% loop.right.right.right at (mapEnv f r w ρ) using [BitYResume.go c,tag eq 3]
  exact .inr ⟨_,_,(via a h).mono (by omega)⟩

theorem reconstruct (a : Within p ρ f i)
    (c : Call f w (.pair (.pair v t) .nil) j) (eq : v.left=.tag 1)
    (b : Within r (lastEnv r v ρ) u l) :
    Output (applyTo p r) ρ w (i+j+l+1200) := by
  have h := within_eval% loop.right.right.right at (mapEnv f r w ρ)
    using [BitYResume.go c,tag eq 3,b]
  exact .inr ⟨_,_,(via a h).mono (by omega)⟩

def Terminal (r ρ : T) (q : Option (Public N N.size × List Bool)) (y : T) (l : ℕ) :=
  ∀ x t, q=some (.row x,t) → ∃ u, Within r (lastEnv r y.left.left ρ) u l

theorem consume {q : Option (Public N N.size × List Bool)}
    (a : Within p ρ f i) (c : Call f w y j) (eq : Response N N.size q y)
    (term : Terminal r ρ q y l) : Output (applyTo p r) ρ w (i+j+l+1200) := by
  cases q with
  | none =>
    change y=.nil at eq
    subst y
    exact .inl ((noRead a c).mono (by omega))
  | some q =>
    obtain ⟨q,t⟩ := q
    obtain ⟨_,rfl,v,g,rfl,h,_⟩ := eq
    cases q with
    | failed => exact (failed a c h.1).mono (by omega)
    | factor => exact (factor a c h.1).mono (by omega)
    | row x =>
      obtain ⟨u,b⟩ := term x t rfl
      exact reconstruct a c h.1 b

end
end BitYLast
#print axioms BitYLast.consume
