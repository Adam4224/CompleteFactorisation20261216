module

public import BitGenusThetaPartsLift

@[expose] public section

/-! Pulling coefficients back by inverse Frobenius preserves weights.
This supplies the original local-data interface. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark Polynomial Module
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
variable {U K : Type} [Field K]
namespace Quintic

theorem Weight.map {a : K[X]} {d n : ℕ} (h : Weight a d n) (σ : K →+* K) :
    Weight (a.map σ) d n := by
  rcases h with rfl|h
  · exact .inl (Polynomial.map_zero _)
  have e := natDegree_map_le (p := a) (f := σ)
  right
  omega

variable {p : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K]
variable {x y : U → K}

theorem galois (F : U → U)
    (hx : ∀ u, x (F u) = frobenius K p (x u)) (hy : ∀ u, y (F u) = y u ^ p)
    (n : ℕ) : ∀ g ∈ pole x y n, ∃ h ∈ pole x y n, ∀ u, g (F u) = frobenius K p (h u) := by
  rintro g ⟨a,b,ha,hb,e⟩
  let σ := (frobeniusEquiv K p).symm.toRingHom
  have inv : (frobenius K p).comp σ = RingHom.id K := by
    ext t
    exact (frobeniusEquiv K p).apply_symm_apply t
  have eval (a : K[X]) (t : K) :
      frobenius K p ((a.map σ).eval t) = a.eval (frobenius K p t) := by
    rw [← eval_map_apply,Polynomial.map_map,inv,Polynomial.map_id]
  refine ⟨fun u => (a.map σ).eval (x u) + (b.map σ).eval (x u) * y u,
    ⟨_,_,ha.map σ,hb.map σ,fun _ => rfl⟩,?_⟩
  intro u
  rw [e,hx,hy,map_add,map_mul,eval,eval]
  rfl

theorem local_data {D : Curve} {B : Line p K D} {r : Mark D}
    {y : Away r → K} (Q : Quintic (B.x r) y (affineFlip r))
    (hy : ∀ u, y (affineF r u) = y u ^ p) : Nonempty (B.LocalData r) :=
  ⟨Q.filtration,Classical.choice Q.parts,Q.zero_bound,Q.stable,
    galois (affineF r) (B.x_frob r) hy 5⟩

end Quintic
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Quintic.local_data
