module

public import BitGenusThetaDisplaySheet

@[expose] public section

/-! Match all normalized sections at once, including those with
nontrivial odd part. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

namespace Display
variable {j : k →+* K} {P : k → K} (D : Display X j P)
variable {Z : Type} (E : Display Z j P)

def pull (e : X ≃ Z) : (Z → K) →ₗ[K] (X → K) where
  toFun f := f ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compare :
    ∃ e : X ≃ Z, (∀ x, E.q (e x) = D.q x) ∧ (∀ x, e (D.i x) = E.i (e x)) ∧
      ∀ f ∈ D.W, ∃ g ∈ E.W, ∀ x, g (e x) = f x := by
  obtain ⟨a,ha⟩ := D.many.nonempty
  obtain ⟨b,hb,ba⟩ := D.many.exists_notMem_finite (Set.finite_singleton a)
  change b ≠ a at ba
  obtain ⟨y,h⟩ := D.modelY (a := a) (b := b) ha hb ba.symm
  obtain ⟨w,l⟩ := E.modelY (a := a) (b := b) ha hb ba.symm
  choose m q r using h.match_point l
  have bij : Function.Bijective m := by
    constructor
    · intro x z e
      exact h.inj (by rw [← q x,e,q]) (by rw [← r x,e,r])
    intro z
    obtain ⟨x,hx,v⟩ := l.match_point h z
    exact ⟨x,l.inj ((q x).trans hx) ((r x).trans v)⟩
  let e := Equiv.ofBijective m bij
  refine ⟨e,q,fun x => l.inj ?_ ?_,?_⟩
  · change E.q (m (D.i x)) = E.q (E.i (m x))
    rw [q,D.same,E.same,q]
  · change w (m (D.i x)) = w (E.i (m x))
    rw [r,h.odd,l.odd,r]
  let U := D.W ⊓ E.W.map (pull e)
  have mem {f : X → K} (hf : f ∈ D.W) {g : Z → K} (hg : g ∈ E.W) (eq : ∀ x, g (m x) = f x) :
      f ∈ U := ⟨hf,⟨g,hg,funext eq⟩⟩
  have quad : D.HasQuads U := fun s t u v st uv =>
    mem (D.quad s t u v st uv) (E.quad s t u v st uv) (fun x => by rw [q])
  have f := mem h.first.mem.1 l.first.mem.1 (fun x => by rw [q,r])
  have g := mem h.second.mem.1 l.second.mem.1 (fun x => by rw [q,r])
  obtain ⟨x,hx⟩ := D.onto (some a)
  obtain ⟨z,hz⟩ := D.onto (some b)
  have eq : U = D.W := D.span inf_le_left quad ⟨f,h.first.mem.2⟩ ⟨g,h.second.mem.2⟩
    (h.first.vanish hx) (h.first.nonzero hz hb ba) (h.second.nonzero hx ha ba.symm) (h.second.vanish hz)
  intro v hv
  have hu : v ∈ U := eq.symm ▸ hv
  obtain ⟨u,mu,eu⟩ := hu.2
  exact ⟨u,mu,fun x => congrFun eu x⟩

end Display
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Display.compare
