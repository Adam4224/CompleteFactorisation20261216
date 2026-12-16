module

public import BitGenusIdealZeta

@[expose] public section

/-! Astra 6.2. The real Dedekind series of an actual quadratic field is
bounded by the square of the rational zeta series at every s > 1. -/
noncomputable section
namespace BitGenusRealZetaMajorant
open scoped NumberField

theorem quadratic (K : Type*) [Field K] [NumberField K]
    (degree : Module.finrank ℚ K = 2) {s : ℝ} (hs : 1 < s) :
    BitGenusIdealZeta.value K s ≤ (∑' n : ℕ, (n : ℝ)^(-s))^2 := by
  classical
  let D : ProbeIdealCodes.PrimeSlots (K := K) 2 := degree ▸ ProbePrimeSlots.actualSlots (K := K)
  let code (I : {J : Ideal (𝓞 K) // J ≠ ⊥}) := (D.code I.val 0, D.code I.val 1)
  have inj : Function.Injective code := by
    intro I J h
    apply Subtype.ext (D.code_injective I.property J.property _)
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  let f (n : ℕ) := (n : ℝ)^(-s)
  have sm : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hp (n) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have both := sm.mul_of_nonneg sm hp hp
  rw [pow_two, sm.tsum_mul_tsum sm both]
  apply Summable.tsum_le_tsum_of_inj code inj (fun x _ => mul_nonneg (hp _) (hp _)) _
    (BitGenusIdealZeta.summable K hs) both
  intro I
  have e := D.code_total I.val I.property
  rw [Fin.prod_univ_two] at e
  change (Ideal.absNorm I.val : ℝ)^(-s) ≤
    (D.code I.val 0 : ℝ)^(-s)*(D.code I.val 1 : ℝ)^(-s)
  rw [← e, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

end BitGenusRealZetaMajorant
set_option linter.hashCommand false in
#print axioms BitGenusRealZetaMajorant.quadratic
