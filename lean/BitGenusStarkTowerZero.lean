module

public import BitGenusQuarticZeroStripIdeal
public import BitGenusStarkSubfield
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Astra 6.2. Conjugate fields have the same native ideal series.
The biquadratic identity extends to the punctured plane for continuations
of these series. Two conjugate zeros then force a zero in the base field
whenever the corresponding zero upstairs would have to be simple. -/
noncomputable section
namespace BitGenusStarkTowerZero

open Set Filter NumberField BitGenusQuarticZeroStripIdeal
open scoped Topology NumberField BigOperators

private def integerEquiv {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (e : A ≃ₐ[ℚ] B) :
    𝓞 A ≃+* 𝓞 B where
  toFun x := ⟨e x.val, IsIntegral.map e.toAlgHom x.property⟩
  invFun x := ⟨e.symm x.val, IsIntegral.map e.symm.toAlgHom x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

theorem equiv_series {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (e : A ≃ₐ[ℚ] B) (s : ℂ) : value A s = value B s := by
  let f := integerEquiv e
  let E := (Ideal.relIsoOfBijective f.toRingHom f.bijective).symm.toEquiv
  have bot : E ⊥ = ⊥ := Ideal.map_bot
  let F : {I : Ideal (𝓞 A) // I ≠ ⊥} ≃ {I : Ideal (𝓞 B) // I ≠ ⊥} :=
    E.subtypeEquiv fun I => ⟨fun h eq => h (E.injective (eq.trans bot.symm)),
      fun h eq => h ((congrArg E eq).trans bot)⟩
  have normEq (I : {I : Ideal (𝓞 A) // I ≠ ⊥}) :
      Ideal.absNorm I.val = Ideal.absNorm (F I).val := by
    simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I.val (F I).val f rfl).toEquiv
  unfold value
  calc
    (∑' I, term A s I) = ∑' I, term B s (F I) := by
      apply tsum_congr
      intro I
      simp only [term, normEq I]
    _ = ∑' J, term B s J := F.tsum_eq (term B s)

/-- A holomorphic continuation of the actual ideal series off its pole. -/
structure IsContinuation (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ)
  agrees : ∀ s : ℂ, 1 < s.re → Z s = value K s

private theorem continuation_unique {F G : ℂ → ℂ}
    (f : DifferentiableOn ℂ F ({1}ᶜ : Set ℂ))
    (g : DifferentiableOn ℂ G ({1}ᶜ : Set ℂ))
    (right : ∀ z : ℂ, 1 < z.re → F z = G z) : EqOn F G ({1}ᶜ : Set ℂ) := by
  have op : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have conn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  apply (f.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq (g.analyticOnNhd op) conn
    (z₀ := (2 : ℂ))
  · norm_num
  · have opRight : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have two : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
      change (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [opRight.mem_nhds two] with z hz
    exact right z hz

theorem equiv_zeta {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (e : A ≃ₐ[ℚ] B) {Z W : ℂ → ℂ} (zetaA : IsContinuation A Z)
    (zetaB : IsContinuation B W) {s : ℂ} (off : s ≠ 1) : Z s = W s := by
  apply continuation_unique zetaA.holomorphic zetaB.holomorphic _ off
  intro z hz
  rw [zetaA.agrees z hz, zetaB.agrees z hz, equiv_series e z]

theorem inherits {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (M : Fin 3 → IntermediateField K L) [∀ j, NumberField (M j)]
    {N E : ℂ → ℂ} {Z : Fin 3 → ℂ → ℂ} (n : IsContinuation L N)
    (e : IsContinuation K E) (m : ∀ j, IsContinuation (M j) (Z j))
    (series : ∀ t : ℂ, 1 < t.re → value L t * value K t ^ 2 = ∏ j, value (M j) t)
    (conj : (M 0) ≃ₐ[ℚ] (M 1)) {s : ℂ} (off : s ≠ 1)
    (root : Z 0 s = 0) (simple : N s = 0 → deriv N s ≠ 0) : E s = 0 := by
  have identity := BitGenusStarkSubfield.continue_identity n.holomorphic e.holomorphic
    (m 0).holomorphic (m 1).holomorphic (m 2).holomorphic
    (differentiableOn_const (c := (1 : ℂ))) (by
      intro t ht
      rw [n.agrees t ht, e.agrees t ht, (m 0).agrees t ht, (m 1).agrees t ht, (m 2).agrees t ht,
        mul_one]
      simpa only [Fin.prod_univ_three] using series t ht)
  have nh := isOpen_compl_singleton.mem_nhds (show s ∈ ({1}ᶜ : Set ℂ) from off)
  have germ := Filter.eventually_of_mem nh identity
  have root' : Z 1 s = 0 := (equiv_zeta conj (m 0) (m 1) off).symm.trans root
  exact BitGenusStarkSubfield.inherits_from_germ
    ((n.holomorphic s off).differentiableAt nh) ((e.holomorphic s off).differentiableAt nh)
    (((m 0).holomorphic s off).differentiableAt nh) (((m 1).holomorphic s off).differentiableAt nh)
    (((m 2).holomorphic s off).differentiableAt nh) (differentiableAt_const (1 : ℂ))
    germ root root' simple

end BitGenusStarkTowerZero

set_option linter.hashCommand false in
#print axioms BitGenusStarkTowerZero.inherits
