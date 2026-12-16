module
public import RiemannJensen.Dedekind.ContinuedZeta
@[expose] public section

/-! Astra 6.2. Conjugate fields have the same continued Dedekind zeta
function. Two conjugate zeros in a biquadratic tower force a double zero
upstairs unless the base field already has the zero. -/
noncomputable section
namespace GenusStarkTowerZero
open RiemannJensen NumberField
open scoped Topology

theorem equiv_series {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (e : A ≃ₐ[ℚ] B) (s : ℂ) : dedekindZeta A s = dedekindZeta B s := by
  let f := RingOfIntegers.mapRingEquiv e.toRingEquiv
  let E := (Ideal.relIsoOfBijective f.toRingHom f.bijective).symm.toEquiv
  have hn (I : Ideal (𝓞 A)) : Ideal.absNorm I = Ideal.absNorm (E I) := by
    simp only [Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (Ideal.quotientEquiv I (E I) f rfl).toEquiv
  have counts (n : ℕ) :
      Nat.card {I : Ideal (𝓞 A) // Ideal.absNorm I = n} =
      Nat.card {I : Ideal (𝓞 B) // Ideal.absNorm I = n} := by
    apply Nat.card_congr (E.subtypeEquiv (fun I => by rw [← hn I]))
  unfold dedekindZeta
  simp only [counts]

theorem equiv_zeta {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (e : A ≃ₐ[ℚ] B) {s : ℂ} (off : s ≠ 1) :
    analyticDedekindZeta A s = analyticDedekindZeta B s := by
  apply continuation_unique_off_one _ _ (analyticDedekindZeta_holomorphic A)
    (analyticDedekindZeta_holomorphic B) _ (show s ∈ ({1}ᶜ : Set ℂ) from off)
  intro z hz
  rw [analyticDedekindZeta_eq_raw A z hz, analyticDedekindZeta_eq_raw B z hz]
  exact equiv_series e z

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem inherits (M : Fin 3 → IntermediateField K L)
    (series : ∀ t : ℂ, 1 < t.re → dedekindZeta L t * dedekindZeta K t ^ 2 =
      ∏ j, dedekindZeta (M j) t)
    (conj : (M 0) ≃ₐ[ℚ] (M 1)) {s : ℂ} (off : s ≠ 1)
    (root : analyticDedekindZeta (M 0) s = 0)
    (simple : analyticDedekindZeta L s = 0 → deriv (analyticDedekindZeta L) s ≠ 0) :
    analyticDedekindZeta K s = 0 := by
  let Z (i : Fin 3) := analyticDedekindZeta (M i)
  have identity := continuation_unique_off_one
    (fun t => analyticDedekindZeta L t * analyticDedekindZeta K t ^ 2)
    (fun t => Z 0 t * Z 1 t * Z 2 t)
    ((analyticDedekindZeta_holomorphic L).mul ((analyticDedekindZeta_holomorphic K).pow 2))
    (((analyticDedekindZeta_holomorphic (M 0)).mul (analyticDedekindZeta_holomorphic (M 1))).mul
      (analyticDedekindZeta_holomorphic (M 2))) (by
      intro t ht
      dsimp only [Z]
      simp only [analyticDedekindZeta_eq_raw _ t ht, rawDedekindZeta]
      simpa [Fin.prod_univ_three,mul_assoc] using series t ht)
  have nh := isOpen_compl_singleton.mem_nhds (show s ∈ ({1}ᶜ : Set ℂ) from off)
  have germ : analyticDedekindZeta L * analyticDedekindZeta K ^ 2 =ᶠ[𝓝 s]
      Z 0 * Z 1 * Z 2 := Filter.eventually_of_mem nh identity
  have z₀ : Z 0 s = 0 := root
  have z₁ : Z 1 s = 0 := (equiv_zeta conj off).symm.trans root
  by_contra base
  have value := germ.self_of_nhds
  change analyticDedekindZeta L s * analyticDedekindZeta K s ^ 2 = Z 0 s * Z 1 s * Z 2 s at value
  rw [z₀,zero_mul,zero_mul] at value
  have zeroL := (mul_eq_zero.mp value).resolve_right (pow_ne_zero _ base)
  have diff (F : Type) [Field F] [NumberField F] :=
    ((analyticDedekindZeta_holomorphic F) s off).differentiableAt nh
  have left := (diff L).hasDerivAt.mul ((diff K).hasDerivAt.pow 2)
  have right := (((diff (M 0)).hasDerivAt.mul (diff (M 1)).hasDerivAt).mul
    (diff (M 2)).hasDerivAt).deriv
  have eq := germ.deriv_eq
  change deriv (analyticDedekindZeta L * analyticDedekindZeta K ^ 2) s =
    deriv (analyticDedekindZeta (M 0) * analyticDedekindZeta (M 1) * analyticDedekindZeta (M 2)) s at eq
  rw [left.deriv, right] at eq
  simp only [Pi.pow_apply,Pi.mul_apply,zeroL,root,show analyticDedekindZeta (M 1) s = 0 from z₁,
    zero_mul,mul_zero,add_zero,zero_add] at eq
  exact (mul_ne_zero (simple zeroL) (pow_ne_zero 2 base)) eq

end GenusStarkTowerZero
#print axioms GenusStarkTowerZero.inherits
