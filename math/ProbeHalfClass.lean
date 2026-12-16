module

public import ProbeGlobalBounds
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

/-! Astra 6.2. The ordinary class-group map for the everywhere-even
Selmer subgroup, including its exact unit kernel. -/

noncomputable section
namespace ProbeHalfClass
open IsDedekindDomain FractionalIdeal PublicFieldSquares
open scoped NumberField Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

local notation "R" => (𝓞 K)
local notation "FI" => FractionalIdeal R⁰ K
local notation "H₀" => @selmerGroup R _ _ K _ _ _ (∅ : Set (HeightOneSpectrum R)) 2

abbrev q : Kˣ →* SquareClass K := QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range
abbrev PI := toPrincipalIdeal R K

theorem principal_count (v : HeightOneSpectrum R) (u : Kˣ) :
    FractionalIdeal.count K v (PI (K := K) u : FI) =
      -Multiplicative.toAdd (v.valuationOfNeZero u) := by
  let a := IsLocalization.sec R⁰ (u : K)
  have eq : (u : K) = IsLocalization.mk' K a.1 a.2 :=
    IsLocalization.eq_mk'_iff_mul_eq.mpr (IsLocalization.sec_spec R⁰ (u : K))
  have h : (PI (K := K) u : FI) =
      FractionalIdeal.spanSingleton R⁰ ((algebraMap R K) (a.2 : R))⁻¹ * ↑(Ideal.span {a.1}) := by
    rw [coe_toPrincipalIdeal, coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, eq]
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v (PI (K := K) u).ne_zero h]
  change _ = -(-_ - (-_ : ℤ))
  ring

theorem square_injective : Function.Injective (fun J : FIˣ => J^2) := by
  intro I J h
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  apply finprod_congr
  intro v
  congr 1
  have h' := congrArg (fun U : FIˣ => FractionalIdeal.count K v (U : FI)) h
  simp only [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, Nat.cast_ofNat] at h'
  omega

theorem principal_half (u : Kˣ) (even : q u ∈ H₀) :
    ∃ J : FIˣ, J^2 = PI (K := K) u := by
  let I : FI := PI (K := K) u
  let exps (v : HeightOneSpectrum R) := FractionalIdeal.count K v I / 2
  have sup : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, exps v = 0 := by
    filter_upwards [FractionalIdeal.finite_factors I] with v h
    simp [exps, h]
  let J : FI := ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FI)^exps v
  have jnz : J ≠ 0 := by
    change (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FI)^exps v) ≠ 0
    rw [finprod_eq_prod_of_mulSupport_subset (s := sup.toFinset)]
    · exact Finset.prod_ne_zero_iff.mpr (fun v _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot))
    · intro v hv
      by_contra h
      have hzero : exps v = 0 := by
        by_contra nz
        exact h (sup.mem_toFinset.mpr nz)
      exact hv (by change (v.asIdeal : FI)^exps v = 1; rw [hzero, zpow_zero])
  have vp (v : HeightOneSpectrum R) : 2 * exps v = FractionalIdeal.count K v I := by
    have h : (2 : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) :=
      ProbeLocalRepresentative.valuation_even v u (even v (Set.notMem_empty v))
    have h' : (2 : ℤ) ∣ FractionalIdeal.count K v I := by
      change (2 : ℤ) ∣ FractionalIdeal.count K v (PI (K := K) u : FI)
      rw [principal_count, dvd_neg]
      exact h
    change 2 * (FractionalIdeal.count K v I / 2) = FractionalIdeal.count K v I
    exact Int.mul_ediv_cancel' h'
  refine ⟨Units.mk0 J jnz, ?_⟩
  apply Units.ext
  change J^2 = I
  have inz : I ≠ 0 := (PI (K := K) u).ne_zero
  rw [← finprod_heightOneSpectrum_factorization' K (pow_ne_zero _ jnz),
      ← finprod_heightOneSpectrum_factorization' K inz]
  apply finprod_congr
  intro v
  rw [FractionalIdeal.count_pow]
  change (v.asIdeal : FI)^(2 * FractionalIdeal.count K v J) = (v.asIdeal : FI)^(FractionalIdeal.count K v I)
  rw [show FractionalIdeal.count K v J = exps v from FractionalIdeal.count_finprod K v exps sup, vp]

private theorem equiv_mk_simple (I : FIˣ) :
    ClassGroup.equiv K (ClassGroup.mk K I) = QuotientGroup.mk' (PI (K := K)).range I := by
  rw [ClassGroup.equiv_mk]
  congr 1
  apply Units.ext
  rw [Units.coe_mapEquiv, canonicalEquiv_self]
  rfl

private theorem class_principal (u : Kˣ) : ClassGroup.mk K (PI (K := K) u) = 1 := by
  apply (ClassGroup.equiv K).injective
  rw [equiv_mk_simple, _root_.map_one]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

theorem conjugate_half_class {u w : Kˣ} {I J : FIˣ}
    (hI : I^2 = PI (K := K) u) (hJ : J^2 = PI (K := K) w) (hc : q u = q w) :
    ClassGroup.mk K I = ClassGroup.mk K J := by
  have hq : q (u / w) = 1 := by rw [_root_.map_div, hc, div_self']
  obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff (u/w)).mp hq
  change t^2 = u/w at ht
  have prod : w*t^2 = u := by rw [ht, mul_div_cancel]
  have eq : I = J * PI (K := K) t := square_injective (by
    change I^2 = (J * PI (K := K) t)^2
    rw [mul_pow, hI, hJ, ← map_pow, ← _root_.map_mul, prod])
  rw [eq, _root_.map_mul, class_principal, mul_one]

def repr (c : H₀) : Kˣ := (QuotientGroup.mk_surjective c.val).choose
theorem repr_spec (c : H₀) : q (repr c) = c.val :=
  (QuotientGroup.mk_surjective c.val).choose_spec
def half (c : H₀) : FIˣ :=
  (principal_half (repr c) ((repr_spec c).symm ▸ c.property)).choose
theorem half_spec (c : H₀) : (half c)^2 = PI (K := K) (repr c) :=
  (principal_half (repr c) ((repr_spec c).symm ▸ c.property)).choose_spec

def halfClass : H₀ →* ClassGroup R where
  toFun c := ClassGroup.mk K (half c)
  map_one' := by
    change ClassGroup.mk K (half 1) = 1
    rw [← _root_.map_one (ClassGroup.mk (K := K))]
    apply conjugate_half_class (half_spec _) (w := 1)
    · rw [one_pow, _root_.map_one]
    · rw [repr_spec, _root_.map_one]; rfl
  map_mul' c d := by
    rw [← (ClassGroup.mk (K := K)).map_mul]
    apply conjugate_half_class (half_spec _) (w := repr c * repr d)
    · rw [mul_pow, half_spec, half_spec, _root_.map_mul]
    · rw [repr_spec, _root_.map_mul, repr_spec, repr_spec]
      rfl

theorem halfClass_two_torsion (c : H₀) : (halfClass c)^2 = 1 := by
  change (ClassGroup.mk K (half c))^2 = 1
  rw [← map_pow, half_spec, class_principal]

theorem halfClass_ker : (halfClass (K := K)).ker = (selmerGroup.fromUnit (n := 2)).range := by
  ext c
  constructor
  · intro h
    change ClassGroup.mk K (half c) = 1 at h
    have m : QuotientGroup.mk' (PI (K := K)).range (half c) = 1 := by
      simpa only [equiv_mk_simple, _root_.map_one] using congrArg (ClassGroup.equiv K) h
    obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff (half c)).mp m
    have square : PI (K := K) (repr c / t^2) = 1 := by
      rw [_root_.map_div, map_pow, ht, half_spec, div_self']
    have spans : FractionalIdeal.spanSingleton R⁰ (1 : K) =
        FractionalIdeal.spanSingleton R⁰ ((repr c / t^2 : Kˣ) : K) := by
      rw [spanSingleton_one, ← coe_toPrincipalIdeal, square]
      rfl
    obtain ⟨w, hw⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp spans
    have unit : Units.map (algebraMap R K).toMonoidHom w = repr c / t^2 := by
      apply Units.ext
      change algebraMap R K (w : R) = ((repr c / t^2 : Kˣ) : K)
      simpa only [Units.smul_def, Algebra.smul_def, mul_one] using hw
    refine ⟨w, Subtype.ext ?_⟩
    change q (Units.map (algebraMap R K).toMonoidHom w) = c.val
    have tq : q (t^2 : Kˣ) = 1 := by
      change (QuotientGroup.mk (t^2) : SquareClass K) = 1
      exact (QuotientGroup.eq_one_iff (t^2)).mpr ⟨t, rfl⟩
    rw [unit, _root_.map_div, tq, _root_.div_one, repr_spec]
  · rintro ⟨w, rfl⟩
    change ClassGroup.mk K (half (selmerGroup.fromUnit w)) = 1
    rw [← _root_.map_one (ClassGroup.mk (K := K))]
    apply conjugate_half_class (half_spec _) (w := Units.map (algebraMap R K).toMonoidHom w)
    · rw [one_pow]
      symm
      apply toPrincipalIdeal_eq_iff.mpr
      change FractionalIdeal.spanSingleton R⁰ (algebraMap R K (w : R)) = (1 : FI)
      rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr (Units.isUnit w)]
      rfl
    · rw [repr_spec]
      rfl

end ProbeHalfClass

#print axioms ProbeHalfClass.principal_half
#print axioms ProbeHalfClass.halfClass_two_torsion
#print axioms ProbeHalfClass.halfClass_ker
