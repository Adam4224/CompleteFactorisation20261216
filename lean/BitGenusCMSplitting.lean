module

public import BitGenusCMHyperplanes

@[expose] public section

/-! A persistent two-generator relation implies a linear dimension bound. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}

namespace Hilbert


def space (W : G → I → K) (d : ℕ) : Submodule K (G → K) where
  carrier := {f | Rep W d f}
  zero_mem' := Rep.zero W d
  add_mem' := fun a b => a.add b
  smul_mem' := fun a _ h => h.scalar a

def Split (W : G → I → K) (n : ℕ) (u v : G → K) :=
  ∀ m, n ≤ m → ∀ f, Rep W (m+1) f →
    ∃ a b, Rep W m a ∧ Rep W m b ∧ ∀ x, f x = a x * u x + b x * v x

variable {u v : G → K} {n : ℕ}

theorem remainder (s : Split W n u v) (hv : Rep W 1 v) (k : ℕ)
    (hf : Rep W (n+k+1) f) :
    ∃ a b, Rep W (n+k) a ∧ Rep W n b ∧ f = a*u+b*v^(k+1) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨a,b,t,g,e⟩ := s n le_rfl f hf
    exact ⟨_,_,t,g,by rw [pow_one];exact funext e⟩
  | succ k ih =>
    obtain ⟨a,b,t,g,e⟩ := s (n+(k+1)) (by omega) f hf
    obtain ⟨l,r,c,w,h⟩ := ih g
    refine ⟨a+l*v,r,t.add (c.mul hv),w,?_⟩
    rw [show f = a*u+b*v from funext e,h]
    ring

theorem linear_step (s : Split W n u v) (hv : Rep W 1 v) (k : ℕ)
    {M : Type} [AddCommGroup M] [Module K M] (L : M →ₗ[K] (G → K))
    (hL : ∀ f, Rep W (n+k) f → ∃ x, L x = f) :
    ∃ A : (M × space W n) →ₗ[K] (G → K), ∀ f, Rep W (n+(k+1)) f → ∃ x, A x = f := by
  let A : (M × space W n) →ₗ[K] (G → K) := {
    toFun x := L x.1 * u + x.2.val * v^(k+1)
    map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,Submodule.coe_add]; ring
    map_smul' c x := by simp [smul_add] }
  refine ⟨A,fun f hf => ?_⟩
  obtain ⟨a,b,p,q,r⟩ := remainder s hv k hf
  obtain ⟨x,e⟩ := hL a p
  exact ⟨(x,⟨b,q⟩),by change L x*u+b*v^(k+1) = f; rw [e,r]⟩
end Hilbert

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Hilbert.linear_step
