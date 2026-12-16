module

public import BitGenusCMPrincipalChain

@[expose] public section

/-! An infinite set of projective points meets each hyperplane after taking its algebraic closure. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


namespace HomRing
variable {W : G → I → K} {D : Model W} {S : Set D.Carrier}

def hull (D : Model W) (S : Set D.Carrier) :=
  {x | ∀ ⦃d⦄ ⦃F : (I → K) → K⦄, Form d F → (∀ y ∈ S, F (D.vec y) = 0) → F (D.vec x) = 0}

theorem meet_hyper [IsAlgClosed K] (fin : FiniteCoords W) (inf : S.Infinite)
    {F} (u : Form 1 F) : ∃ y ∈ hull D S, F (D.vec y) = 0 := by
  let := finite fin
  let := Algebra.FiniteType.isNoetherianRing K (ring W)
  obtain ⟨T,sub,c⟩ := select fin inf
  obtain ⟨x,hx⟩ := c.1.nonempty
  obtain ⟨ψ,eq⟩ := extend ((D.vcone x).smul 0)
  have h : ray D x < RingHom.ker ψ := by
    refine lt_of_le_not_ge (fun a ha => on_ray.mp ha 0 ψ eq) fun g => ?_
    obtain ⟨i,ne⟩ := Function.ne_iff.mp (D.vne x)
    exact ne ((lift_ray x (Form.coord i)).mp (g (by
      rw [RingHom.mem_ker,eval_form,eq,zero_smul];rfl)))
  let := c.prime
  let : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  by_contra miss
  apply principal_chain _ _ _ (c.below hx) h (lift W u)
    (by rw [RingHom.mem_ker,eval_form,eq,u.scale,pow_one,zero_mul])
  intro J pj l m a ha
  rw [← pj.radical]
  refine zeros (K := K) J _ fun φ g => ?_
  by_cases nz : atPoint φ = 0
  · obtain ⟨p,t,_⟩ := series a (D.vec x) (pieces a).choose_spec
    rw [t 0 φ (by rw [nz,zero_smul]),← t 0 ψ eq]
    exact ha
  let y : D.Carrier := point (cone φ) nz
  obtain ⟨b,_,e⟩ := norm_spec (atPoint φ)
  change D.vec y = _ at e
  apply False.elim
  apply miss
  refine ⟨y,?_,by rw [e,u.scale,← eval_form φ u,g _ m,mul_zero]⟩
  intro d H v r
  have w : lift W v ∈ vanish D T := mem_vanish.mpr fun z hz => (lift_ray z v).mpr (r z (sub hz))
  rw [e,v.scale,← eval_form φ v,g _ (l w),mul_zero]
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.meet_hyper
