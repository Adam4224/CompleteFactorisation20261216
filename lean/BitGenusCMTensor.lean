module

public import BitGenusCMPairing

@[expose] public section

/-! A finite decomposition of the transposition operator bounds the
square of the dimension of the space spanned by the kernel columns.
The argument does not assume that the indexing set of points is finite. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods


namespace Tensor
variable {k X I T : Type} [Field k]

def box (v : I → X → k) (p : I × I) (z : X × X) := v p.1 z.1 * v p.2 z.2

theorem box_independent [Fintype I] {v : I → X → k} (h : LinearIndependent k v) :
    LinearIndependent k (box v) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g e p
  have a (y : X) : ∑ i, (∑ j, g (i,j) * v j y) • v i = 0 := by
    funext x
    have r := congrFun e (x,y)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,box,
      Fintype.sum_prod_type] at r
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Finset.sum_mul]
    convert r using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply h (fun j => g (p.1,j)) _ p.2
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact h _ (a y) p.1

variable [Fintype T] {P : X → X → k} {B : T → X → X → k} {c : k}

def eval (B : T → X → X → k) : (T → k) →ₗ[k] (X × X → k) where
  toFun g z := ∑ t, B t z.1 z.2 * g t
  map_add' g h := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a g := by
    ext
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem bound [Fintype I] (hc : c ≠ 0) (sym : ∀ x y, P x y = P y x)
    (flip : ∀ u v x y, ∑ t, B t u y * B t v x = c * (P u x * P y v))
    (a : I → X) (h : LinearIndependent k (P ∘ a)) :
    Fintype.card I * Fintype.card I ≤ Fintype.card T := by
  let d (p : I × I) (t : T) := c⁻¹ * B t (a p.2) (a p.1)
  have e : eval B ∘ d = box (P ∘ a) := by
    funext p z
    change (∑ t, B t z.1 z.2 * (c⁻¹ * B t (a p.2) (a p.1))) =
      P (a p.1) z.1 * P (a p.2) z.2
    simp_rw [mul_left_comm _ c⁻¹,← Finset.mul_sum,flip,inv_mul_cancel_left₀ hc]
    rw [sym z.1,sym z.2]
  have ind : LinearIndependent k d := LinearIndependent.of_comp (eval B)
    (e.symm ▸ box_independent h)
  simpa using ind.fintype_card_le_finrank

theorem small (hc : c ≠ 0) (sym : ∀ x y, P x y = P y x)
    (flip : ∀ u v x y, ∑ t, B t u y * B t v x = c * (P u x * P y v))
    (size : Fintype.card T = 16) :
    Module.Finite k (Submodule.span k (Set.range P)) ∧
    finrank k (Submodule.span k (Set.range P)) ≤ 4 := by
  obtain ⟨I,a,_,e,h⟩ := exists_linearIndependent' k P
  have : Finite I := by
    by_contra! inf
    let b : Fin 5 ↪ I := (Fin.valEmbedding).trans (Infinite.natEmbedding I)
    have q := bound hc sym flip (a ∘ b) (h.comp b b.injective)
    rw [size,Fintype.card_fin] at q
    omega
  let := Fintype.ofFinite I
  rw [← e,finrank_span_eq_card h]
  have q := bound hc sym flip a h
  rw [size] at q
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_range _),by nlinarith⟩

end Tensor
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Tensor.small
