module

public import ProbeClassTest
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

/-! Astra 6.2. An even-valuation square class at a probe prime has an
integral representative that is a unit at that very prime. -/

noncomputable section
namespace ProbeLocalRepresentative
open IsDedekindDomain
open scoped nonZeroDivisors NumberField Classical

section Local
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem integral_valuation_one_iff {a : R} :
    v.valuation K (algebraMap R K a) = 1 ↔ a ∉ v.asIdeal :=
  v.valuation_eq_one_iff_notMem

/-- A unit for the actual ideal valuation is a fraction of two integral
elements outside the ideal. The proof compares divisibility in the DVR. -/
theorem fraction_of_valuation_one (x : K) (hx : v.valuation K x = 1) :
    ∃ a b : R, a ∉ v.asIdeal ∧ b ∉ v.asIdeal ∧
      x * algebraMap R K b = algebraMap R K a := by
  letI : v.asIdeal.IsPrime := v.isPrime
  let L := Localization.AtPrime v.asIdeal
  letI : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot L
  have den (b : v.asIdeal.primeCompl) : IsUnit (algebraMap R K (b : R)) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hzero : (b : R) = 0 := (IsFractionRing.injective R K) (hz.trans (map_zero _).symm)
    exact b.property (hzero ▸ v.asIdeal.zero_mem)
  let j : L →+* K := IsLocalization.lift den
  have jm (a : R) : j (algebraMap R L a) = algebraMap R K a :=
    IsLocalization.lift_eq den a
  have frac (c : L) (hc : v.valuation K (j c) = 1) :
      ∃ a b : R, a ∉ v.asIdeal ∧ b ∉ v.asIdeal ∧
        j c * algebraMap R K b = algebraMap R K a := by
    obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj v.asIdeal.primeCompl c
    change c * algebraMap R L (b : R) = algebraMap R L a at he
    have mapped := congrArg j he
    simp only [map_mul, jm] at mapped
    have ha : v.valuation K (algebraMap R K a) = 1 := by
      rw [← mapped, map_mul, hc, one_mul]
      exact (integral_valuation_one_iff v).mpr b.property
    exact ⟨a, b, (integral_valuation_one_iff v).mp ha, b.property, mapped⟩
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj R⁰ x
  change x * algebraMap R K (s : R) = algebraMap R K r at hrs
  have hsn : algebraMap R K (s : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property
  obtain ⟨c, h | h⟩ := ValuationRing.cond (algebraMap R L r) (algebraMap R L (s : R))
  · have mapped := congrArg j h
    simp only [map_mul, jm] at mapped
    have prod : x * j c = 1 := by
      apply mul_right_cancel₀ hsn
      calc
        x * j c * algebraMap R K (s : R) =
            (x * algebraMap R K (s : R)) * j c := by ring
        _ = 1 * algebraMap R K (s : R) := by rw [hrs, mapped, one_mul]
    have vc : v.valuation K (j c) = 1 := by
      have hval := congrArg (v.valuation K) prod
      simpa only [map_mul, hx, one_mul, map_one] using hval
    obtain ⟨a, b, ha, hb, eq⟩ := frac c vc
    exact ⟨b, a, hb, ha, by rw [← eq, ← mul_assoc, prod, one_mul]⟩
  · have mapped := congrArg j h
    simp only [map_mul, jm] at mapped
    have eq : j c = x := by
      apply mul_right_cancel₀ hsn
      rw [mul_comm (j c), mapped, hrs]
    simpa only [eq] using frac c (eq.symm ▸ hx)

end Local

section Classes
open PublicFieldSquares
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem valuation_even (x : Kˣ) (h : v.valuationOfNeZeroMod 2 (QuotientGroup.mk x) = 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero x) := by
  change (((Multiplicative.toAdd (v.valuationOfNeZero x) : ℤ) : ZMod 2) = 0) at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h

private theorem square_class_of_square (t : Kˣ) :
    (QuotientGroup.mk (t ^ 2) : SquareClass K) = 1 :=
  (QuotientGroup.eq_one_iff (t ^ 2)).mpr ⟨t, rfl⟩

theorem integral_rep_of_even (x : Kˣ)
    (h : v.valuationOfNeZeroMod 2 (QuotientGroup.mk x) = 1) :
    ∃ a : 𝓞 K, ∃ y : Kˣ, (y : K) = algebraMap (𝓞 K) K a ∧
      (QuotientGroup.mk y : SquareClass K) = QuotientGroup.mk x ∧ a ∉ v.asIdeal := by
  obtain ⟨m, hm⟩ := valuation_even v x h
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have πne : π ≠ 0 := (Valuation.ne_zero_iff _).mp (hπ.trans_ne WithZero.coe_ne_zero)
  let πu := Units.mk0 π πne
  have πval : Multiplicative.toAdd (v.valuationOfNeZero πu) = -1 := by
    apply congrArg Multiplicative.toAdd
    apply WithZero.coe_inj.mp
    rw [v.valuationOfNeZero_eq]
    exact hπ
  let z := x * (πu ^ m)^2
  have vz : v.valuation K (z : K) = 1 := by
    rw [← v.valuationOfNeZero_eq, ← WithZero.coe_one]
    apply WithZero.coe_inj.mpr
    apply Multiplicative.toAdd.injective
    simp only [z, map_mul, map_zpow, map_pow, toAdd_mul, Int.toAdd_zpow, Int.toAdd_pow,
      πval, hm, toAdd_one, zsmul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨a, b, ha, hb, eq⟩ := fraction_of_valuation_one v (z : K) vz
  have bn : algebraMap (𝓞 K) K b ≠ 0 := by
    intro hz
    have hbz : b = 0 := IsFractionRing.injective (𝓞 K) K (hz.trans (map_zero _).symm)
    exact hb (hbz ▸ v.asIdeal.zero_mem)
  let bu := Units.mk0 (algebraMap (𝓞 K) K b) bn
  refine ⟨a * b, z * bu^2, ?_, ?_, ?_⟩
  · change (z : K) * (algebraMap (𝓞 K) K b)^2 = algebraMap (𝓞 K) K (a * b)
    rw [pow_two, ← mul_assoc, eq, map_mul]
  · let q := QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range
    have strip (t u : Kˣ) : q (t * u^2) = q t := by
      have square : q (u^2) = q 1 := (square_class_of_square u).trans (map_one q).symm
      calc
        q (t * u^2) = q t * q (u^2) := map_mul q _ _
        _ = q t * q 1 := congrArg (fun c => q t * c) square
        _ = q (t * 1) := (map_mul q _ _).symm
        _ = q t := congrArg q (mul_one t)
    change q (z * bu^2) = q x
    exact (strip z bu).trans (strip x (πu ^ m))
  · intro hab
    exact (v.isPrime.mem_or_mem hab).elim ha hb

theorem integral_rep_of_supported (S : Set (HeightOneSpectrum (𝓞 K)))
    (c : SquareClass K) (hc : c ∈ @selmerGroup (𝓞 K) _ _ K _ _ _ S 2)
    (hv : v ∉ S) :
    ∃ a : 𝓞 K, ∃ y : Kˣ, (y : K) = algebraMap (𝓞 K) K a ∧
      (QuotientGroup.mk y : SquareClass K) = c ∧ a ∉ v.asIdeal := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact integral_rep_of_even v x (hc v hv)

end Classes
end ProbeLocalRepresentative

#print axioms ProbeLocalRepresentative.fraction_of_valuation_one
#print axioms ProbeLocalRepresentative.integral_rep_of_supported
