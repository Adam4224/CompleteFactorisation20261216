module

public import KalaiDyadicProposal
public import PrivateSplitForms
public import PrivateIdealNorm

@[expose] public section

/-! Astra 6.2. The printed centered-root filter, its output in the
actual quadratic order, and its ideal norm and invertibility certificates. -/

noncomputable section
namespace KalaiAcceptedIdeal
open scoped nonZeroDivisors

/-- The arithmetic tests on a returned pair. The order has
`θ² = D`. The positive bound on the leading coefficient is deduced below. -/
@[ext] structure Accepted (D : ℤ) where
  a : ℕ
  r : ℤ
  c : ℤ
  positive : 0 < a
  lower : -(a : ℤ) < 2 * r
  upper : 2 * r ≤ a
  equation : (a : ℤ) * c = r ^ 2 - D
  reduced : (a : ℤ) ≤ c
  boundary : (a : ℤ) = c → 0 ≤ r
  primitive : Nat.gcd (Nat.gcd a (2 * r).natAbs) c.natAbs = 1

variable {D : ℤ}

theorem Accepted.divides (x : Accepted D) : (x.a : ℤ) ∣ x.r ^ 2 - D :=
  ⟨x.c, x.equation.symm⟩

theorem Accepted.bezout (x : Accepted D) :
    ∃ i j k : ℤ, i * (x.a : ℤ) + j * (2 * x.r) + k * x.c = 1 := by
  let g := Int.gcd (x.a : ℤ) (2 * x.r)
  have hg : g = Nat.gcd x.a (2 * x.r).natAbs := by simp [g, Int.gcd]
  have h := Int.gcd_eq_gcd_ab (g : ℤ) x.c
  have hprim : Int.gcd (g : ℤ) x.c = 1 := by
    simpa [Int.gcd, hg] using x.primitive
  rw [hprim, Int.natCast_one] at h
  have hfirst : (g : ℤ) = (x.a : ℤ) * Int.gcdA (x.a : ℤ) (2 * x.r) +
      (2 * x.r) * Int.gcdB (x.a : ℤ) (2 * x.r) := Int.gcd_eq_gcd_ab _ _
  refine ⟨Int.gcdA (x.a : ℤ) (2 * x.r) * Int.gcdA (g : ℤ) x.c,
    Int.gcdB (x.a : ℤ) (2 * x.r) * Int.gcdA (g : ℤ) x.c,
    Int.gcdB (g : ℤ) x.c, ?_⟩
  linear_combination -h - Int.gcdA (g : ℤ) x.c * hfirst

theorem Accepted.reduced_bound (x : Accepted D) : 3 * (x.a : ℤ) ^ 2 ≤ -4 * D := by
  have ha : 0 < (x.a : ℤ) := Int.natCast_pos.mpr x.positive
  have hprod := mul_le_mul_of_nonneg_left x.reduced ha.le
  have hr : (2 * x.r) ^ 2 ≤ (x.a : ℤ) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr x.upper) (show 0 ≤ (x.a : ℤ) + 2 * x.r by
      linarith only [x.lower])
    nlinarith only [h]
  nlinarith only [x.equation, hprod, hr]

theorem Accepted.leading_square_bound {N : ℕ} (x : Accepted (-(3 * (N : ℤ)))) :
    x.a ^ 2 ≤ 4 * N := by
  have h := x.reduced_bound
  exact_mod_cast (show (x.a : ℤ) ^ 2 ≤ 4 * (N : ℤ) by linarith only [h])

def Accepted.ideal (x : Accepted D) : Ideal (Zsqrtd D) :=
  QuadraticIdeals.repr D x.a x.r

theorem Accepted.index (x : Accepted D) : Nat.card (Zsqrtd D ⧸ x.ideal) = x.a :=
  QuadraticIdeals.index D x.a x.r x.divides

theorem Accepted.norm_witness (x : Accepted D) :
    PrivateIdealNorm.witness x.ideal (x.a : ℤ) := by
  obtain ⟨i, j, k, h⟩ := x.bezout
  exact PrivateIdealNorm.primitive x.a x.r x.c i j k x.equation h

theorem centered_unique {a : ℕ} (ha : 0 < a) {r s : ℤ}
    (hr₁ : -(a : ℤ) < 2 * r) (hr₂ : 2 * r ≤ a)
    (hs₁ : -(a : ℤ) < 2 * s) (hs₂ : 2 * s ≤ a)
    (h : (a : ℤ) ∣ r - s) : r = s := by
  obtain ⟨k, hk⟩ := h
  have hapos : 0 < (a : ℤ) := Int.natCast_pos.mpr ha
  by_cases hk0 : k = 0
  · rw [hk0, mul_zero] at hk
    omega
  · by_cases hkpos : 0 < k
    · have hlarge := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega) hapos.le
      linarith only [hr₂, hs₁, hk, hlarge]
    · have hsmall := mul_le_mul_of_nonneg_left (show k ≤ (-1 : ℤ) by omega) hapos.le
      linarith only [hr₁, hs₂, hk, hsmall]

theorem Accepted.ideal_injective : Function.Injective (Accepted.ideal (D := D)) := by
  intro x y h
  have ha : x.a = y.a := x.index.symm.trans
    ((congrArg (fun I : Ideal (Zsqrtd D) => Nat.card (Zsqrtd D ⧸ I)) h).trans y.index)
  have hmem : QuadraticIdeals.shift D x.r ∈ x.ideal :=
    (le_sup_right : Ideal.span {QuadraticIdeals.shift D x.r} ≤ x.ideal)
      (Ideal.subset_span (Set.mem_singleton _))
  have hdvd : (y.a : ℤ) ∣ x.r - y.r := by
    rw [h] at hmem
    simpa [QuadraticIdeals.shift] using
      (QuadraticIdeals.coordinates D y.a y.r y.divides _).mp hmem
  have hr : x.r = y.r := centered_unique x.positive x.lower x.upper
    (ha ▸ y.lower) (ha ▸ y.upper) (ha ▸ hdvd)
  have hc : x.c = y.c := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr x.positive.ne')
    rw [x.equation, hr, ha, y.equation]
  exact Accepted.ext ha hr hc

theorem split_accepted {M p : ℕ} (hp : 0 < p) {r : ℤ} (h : PrivateSplitForms.good M p r) :
    ∃ x : Accepted (-(M : ℤ)), x.a = p ∧ x.r = r := by
  obtain ⟨_, hlo, hhi, c, heq, hlt, hprim⟩ := h
  refine ⟨⟨p, r, c, hp, hlo, hhi, ?_, hlt.le, ?_, hprim⟩, rfl, rfl⟩
  · simpa using heq
  · intro he
    exact (hlt.ne he).elim

section Fractional
variable [IsDomain (Zsqrtd D)]

theorem Accepted.fractional_isUnit (x : Accepted D) :
    IsUnit (x.ideal : FractionalIdeal (Zsqrtd D)⁰ (FractionRing (Zsqrtd D))) := by
  have ha : (x.a : Zsqrtd D) ≠ 0 := Nat.cast_ne_zero.mpr x.positive.ne'
  exact (QuadraticIdeals.unitsOfProduct x.ideal (PrivateIdealNorm.conjugate x.ideal)
    (x.a : Zsqrtd D) ha x.norm_witness).1

def Accepted.unitIdeal (x : Accepted D) := x.fractional_isUnit.unit

theorem Accepted.integral_eq (x : Accepted D) :
    (x.unitIdeal : FractionalIdeal (Zsqrtd D)⁰ (FractionRing (Zsqrtd D))) = x.ideal :=
  IsUnit.unit_spec _

def Accepted.classOf (x : Accepted D) : ClassGroup (Zsqrtd D) :=
  ClassGroup.mk (FractionRing (Zsqrtd D)) x.unitIdeal

end Fractional

theorem accepted_pair_mass {N K : ℕ} (x : Accepted (-(3 * (N : ℤ))))
    (hK : Nat.sqrt (4 * N) ≤ 2 ^ K) {s : ℕ} (hs : 0 < s)
    (hsBound : s ≤ 4 * KalaiDyadicProposal.multiplicity x.a) :
    KalaiDyadicProposal.rootMass K x.a s
      ((Nat.le_sqrt.mpr (by simpa only [pow_two] using x.leading_square_bound)).trans hK) =
      1 / (4 * KalaiDyadicProposal.denominator K) :=
  KalaiDyadicProposal.thinned_root_mass K x.a s _ hs hsBound

end KalaiAcceptedIdeal

#print axioms KalaiAcceptedIdeal.Accepted.leading_square_bound
#print axioms KalaiAcceptedIdeal.Accepted.ideal_injective
#print axioms KalaiAcceptedIdeal.split_accepted
#print axioms KalaiAcceptedIdeal.Accepted.fractional_isUnit
#print axioms KalaiAcceptedIdeal.accepted_pair_mass
