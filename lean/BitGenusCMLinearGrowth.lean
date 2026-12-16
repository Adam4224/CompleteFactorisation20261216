module

public import BitGenusCMSplitting

@[expose] public section

/-! Linear growth would follow from the existence of two disjoint hyperplane sections. -/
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


variable {u v : G → K} {n : ℕ}
open Model

theorem present [Module.Finite K (space W n)] (s : Split W n u v) (hv : Rep W 1 v) (k : ℕ) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M) (_ : Module.Finite K M)
      (L : M →ₗ[K] (G → K)), finrank K M = (k+1)*finrank K (space W n) ∧
        ∀ f, Rep W (n+k) f → ∃ x, L x = f := by
  induction k with
  | zero =>
    exact ⟨space W n,inferInstance,inferInstance,inferInstance,(space W n).subtype,by simp,
      fun f h => ⟨⟨f,h⟩,rfl⟩⟩
  | succ k ih =>
    obtain ⟨M,ag,modK,fin,L,e,g⟩ := ih
    obtain ⟨A,z⟩ := linear_step s hv k L g
    exact ⟨M × space W n,inferInstance,inferInstance,inferInstance,A,
      by rw [Module.finrank_prod,e];ring,z⟩

theorem finite_space (h : ∀ n m, Rank W n m → m ≤ 256*(n+1)^2) (n : ℕ) :
    Module.Finite K (space W n) := by
  let B := Basis.ofVectorSpace K (space W n)
  let J := Basis.ofVectorSpaceIndex K (space W n)
  have t : Finite J := by
    by_contra! inf
    let k := 256*(n+1)^2+1
    let a : Fin k ↪ J := (Fin.valEmbedding).trans (Infinite.natEmbedding J)
    have li := (B.linearIndependent.comp a a.injective).map'
      (space W n).subtype (Submodule.ker_subtype _)
    have := h n k ⟨Fin k,inferInstance,_,Fintype.card_fin _,fun i => (B (a i)).property,li⟩
    unfold k at this
    omega
  exact Module.Finite.of_basis B

theorem linear (h : ∀ n m, Rank W n m → m ≤ 256*(n+1)^2)
    (s : Split W n u v) (hv : Rep W 1 v) :
    ∃ C, ∀ a b, Rank W a b → b ≤ C*(a+1) := by
  let := finite_space h n
  let c := finrank K (space W n)
  refine ⟨256*(n+1)^2+c,fun a b r => ?_⟩
  by_cases e : a < n
  · exact (h _ _ r).trans (le_trans (by gcongr : 256*(a+1)^2 ≤ 256*(n+1)^2)
      (by nlinarith))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  obtain ⟨M,ag,modK,fin,L,w,t⟩ := present s hv k
  obtain ⟨Z,inst,F,rfl,p,li⟩ := r
  choose g u using fun i => t _ (p i)
  have z : LinearIndependent K g := LinearIndependent.of_comp L (by
    rw [show L ∘ g = F from funext u];exact li)
  have y := z.fintype_card_le_finrank
  rw [w] at y
  exact y.trans (by unfold c; nlinarith [Nat.zero_le (n*finrank K (space W n))])
end Hilbert

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Hilbert.linear
