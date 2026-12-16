module

public import BitGenusCMOneComponent

@[expose] public section

/-! A hyperplane cannot cut an affine cone of dimension at least two down to its vertex. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


theorem principal_chain {A : Type} [CommRing A] [IsNoetherianRing A]
    (P Q R : Ideal A) [P.IsPrime] [Q.IsPrime] [R.IsPrime] (h : P < Q) (g : Q < R)
    (f : A) (hf : f ∈ R)
    (unique : ∀ J : Ideal A, J.IsPrime → P ≤ J → f ∈ J → R ≤ J) : False := by
  let π := Ideal.Quotient.mk P
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have ker : RingHom.ker π = P := by ext; exact Ideal.Quotient.eq_zero_iff_mem
  have eq (U : Ideal A) (hu : P ≤ U) : Ideal.comap π (Ideal.map π U) = U := by
    rw [Ideal.comap_map_of_surjective π surj]
    exact sup_eq_left.mpr (show RingHom.ker π ≤ U by rw [ker];exact hu)
  let := Ideal.map_isPrime_of_surjective surj (show RingHom.ker π ≤ Q by rw [ker];exact h.le)
  let := Ideal.map_isPrime_of_surjective surj (show RingHom.ker π ≤ R by rw [ker];exact (h.trans g).le)
  have a : ⊥ < Ideal.map π Q := by
    apply bot_lt_iff_ne_bot.mpr
    intro e
    have t := eq Q h.le
    rw [e] at t
    exact h.ne (ker.symm.trans t)
  have b : Ideal.map π Q < Ideal.map π R := by
    refine lt_of_le_not_ge (Ideal.map_mono g.le) fun u => g.not_ge ?_
    have := Ideal.map_le_iff_le_comap.mp u
    rwa [eq Q h.le] at this
  have l := Ideal.height_add_one_le_of_lt_of_isPrime a
  have m := Ideal.height_add_one_le_of_lt_of_isPrime b
  have two : 2 ≤ (Ideal.map π R).height :=
    (show 2 = (0 : ENat)+1+1 by norm_num).le.trans
      ((add_le_add_left ((add_le_add_left bot_le 1).trans l) 1).trans m)
  apply (show ¬ (2:ENat) ≤ 1 by norm_num)
  apply two.trans
  refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
    (Ideal.span {π f}) _ ⟨⟨inferInstance,(Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_map_of_mem π hf)⟩,?_⟩
  rintro J ⟨pj,le⟩ _
  apply Ideal.map_le_iff_le_comap.mpr
  apply unique _ (pj.comap π) _ ((Ideal.span_singleton_le_iff_mem J).mp le)
  exact fun x hx => show π x ∈ J by rw [show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J.zero_mem
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.principal_chain
