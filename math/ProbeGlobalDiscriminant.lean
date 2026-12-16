module

public import ProbeDiscriminantIdeal
public import ProbeMinkowskiAllowance

@[expose] public section

/-! Astra 6.2. The integral power-basis index and the bound on the
absolute norm of the different, with the discriminant tower input explicit. -/

noncomputable section
namespace ProbeGlobalDiscriminant
open NumberField Polynomial IsDedekindDomain FiniteDimensional Matrix
open scoped NumberField Classical Matrix BigOperators

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)
local notation "d" => Module.finrank ℚ K

def orderDiscriminant (b : R) :=
  Algebra.discr ℤ (fun i : Fin d => b^(i.val))

theorem field_discr_dvd_order_discr (b : R) : NumberField.discr K ∣ orderDiscriminant b := by
  let B₀ := NumberField.RingOfIntegers.basis K
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ R) = d := by
    rw [← Module.finrank_eq_card_basis B₀]
    exact NumberField.RingOfIntegers.rank K
  let B := B₀.reindex (Fintype.equivFinOfCardEq hc)
  let a : Fin d → R := fun i => b^i.val
  let M := B.toMatrix a
  have wrote : (B : Fin d → R) ᵥ* M.map (algebraMap ℤ R) = a := B.toMatrix_map_vecMul a
  have discrEq := Algebra.discr_of_matrix_vecMul (B : Fin d → R) M
  rw [wrote, NumberField.discr_eq_discr K B] at discrEq
  refine ⟨M.det^2, ?_⟩
  change Algebra.discr ℤ a = _
  rw [discrEq, mul_comm]

theorem order_discr_sqrt_bound (b : R) (bn : orderDiscriminant b ≠ 0) :
    Real.sqrt |(NumberField.discr K : ℝ)| ≤ ⌈Real.sqrt |(orderDiscriminant b : ℝ)|⌉₊ := by
  apply le_trans _ (Nat.le_ceil _)
  apply Real.sqrt_le_sqrt
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr bn)
    (Int.natAbs_dvd_natAbs.mpr (field_discr_dvd_order_discr b))
  have hr : ((NumberField.discr K).natAbs : ℝ) ≤ ((orderDiscriminant b).natAbs : ℝ) := by exact_mod_cast h
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hr

theorem printed_class_bound (b : R) (bn : orderDiscriminant b ≠ 0)
    (D : ℕ) (hD : D ≠ 0) (degree : 2 ≤ d) :
    let X := ⌈Real.sqrt |(orderDiscriminant b : ℝ)|⌉₊
    Nat.card (@selmerGroup R _ _ K _ _ _ (ProbeMinkowskiAllowance.support (K := K) D) 2) ≤
      2^d * D^d * X * (1 + ProbeClassAllowance.bits X)^(d-1) := by
  let X := ⌈Real.sqrt |(orderDiscriminant b : ℝ)|⌉₊
  have pos : 0 < X := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast bn)))
  exact ProbeMinkowskiAllowance.printed_class_bound D X hD pos degree (order_discr_sqrt_bound b bn)

theorem printed_class_bound_strict (b : R) (bn : orderDiscriminant b ≠ 0)
    (D : ℕ) (hD : D ≠ 0) (degree : 2 ≤ d) :
    let X := ⌈Real.sqrt |(orderDiscriminant b : ℝ)|⌉₊
    Nat.card (@selmerGroup R _ _ K _ _ _ (ProbeMinkowskiAllowance.support (K := K) D) 2) <
      2^d * D^d * X * (1 + ProbeClassAllowance.bits X)^(d-1) := by
  let X := ⌈Real.sqrt |(orderDiscriminant b : ℝ)|⌉₊
  have pos : 0 < X := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast bn)))
  exact ProbeMinkowskiAllowance.printed_class_bound_strict D X hD pos degree
    (order_discr_sqrt_bound b bn)

private theorem norm_natCast (n : ℕ) : Algebra.norm ℤ (n : R) = (n : ℤ)^d := by
  rw [Algebra.norm_natCast, NumberField.RingOfIntegers.rank]

section Relative
variable {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsScalarTower (𝓞 K) (𝓞 L) L] [IsIntegralClosure (𝓞 L) (𝓞 K) L]
  [NoZeroSMulDivisors (𝓞 K) (𝓞 L)] [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem absolute_norm_dvd {r : ℕ}
    (divides : ProbeDiscriminantIdeal.differentNorm (K := K) (L := L) ∣ Ideal.span {4*(r : R)}) :
    Ideal.absNorm (ProbeDiscriminantIdeal.differentNorm (K := K) (L := L)) ∣ (4*r)^d := by
  have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp divides)
  have eq : (4 : R)*(r : R) = ((4*r : ℕ) : R) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  rwa [Ideal.absNorm_span_singleton, eq, norm_natCast, Int.natAbs_pow, Int.natAbs_natCast] at h

theorem absolute_discriminant_bound (b : R) (bn : orderDiscriminant b ≠ 0)
    {r : ℕ} (rn : r ≠ 0)
    (divides : ProbeDiscriminantIdeal.differentNorm (K := K) (L := L) ∣ Ideal.span {4*(r : R)})
    (tower : (NumberField.discr L).natAbs = (NumberField.discr K).natAbs^2 *
       Ideal.absNorm (ProbeDiscriminantIdeal.differentNorm (K := K) (L := L))) :
    (NumberField.discr L).natAbs ≤ (orderDiscriminant b).natAbs^2 * (4*r)^d := by
  have below := Nat.le_of_dvd (Int.natAbs_pos.mpr bn)
    (Int.natAbs_dvd_natAbs.mpr (field_discr_dvd_order_discr b))
  have hnorm := Nat.le_of_dvd (by positivity : 0 < (4*r)^d) (absolute_norm_dvd divides)
  rw [tower]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left below _) hnorm

end Relative
end ProbeGlobalDiscriminant

#print axioms ProbeGlobalDiscriminant.field_discr_dvd_order_discr
#print axioms ProbeGlobalDiscriminant.printed_class_bound
#print axioms ProbeGlobalDiscriminant.printed_class_bound_strict
#print axioms ProbeGlobalDiscriminant.absolute_discriminant_bound
