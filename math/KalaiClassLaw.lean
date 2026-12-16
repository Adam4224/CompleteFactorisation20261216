module

public import KalaiRootCRT
public import KalaiClassSurjectivity

@[expose] public section

/-! Astra 6.2. Exact finite mass on actual reduced classes and independent
class arrays, using the CRT count for the thinning coin. -/

noncomputable section
namespace KalaiClassLaw
open Finset KalaiAcceptedIdeal KalaiDyadicProposal
open scoped Classical BigOperators

abbrev disc (N : ℕ) : ℤ := -(3 * (N : ℤ))
abbrev Reduced (N : ℕ) := Accepted (disc N)
abbrev cap (N : ℕ) := Nat.sqrt (4 * N)

def pairBounds (N : ℕ) : Finset (ℕ × ℤ) :=
  Icc 1 (cap N) ×ˢ Icc (-(cap N : ℤ)) (cap N : ℤ)

def pairBound {N : ℕ} (x : Reduced N) : pairBounds N := by
  have hx : x.a ≤ cap N := Nat.le_sqrt.mpr
    (by simpa only [pow_two] using x.leading_square_bound)
  have hcast : (x.a : ℤ) ≤ (cap N : ℤ) := by exact_mod_cast hx
  have hl : -(cap N : ℤ) ≤ x.r := by linarith only [hcast, x.lower]
  have hu : x.r ≤ (cap N : ℤ) := by linarith only [hcast, x.upper]
  exact ⟨(x.a, x.r), mem_product.mpr ⟨mem_Icc.mpr ⟨x.positive, hx⟩, mem_Icc.mpr ⟨hl, hu⟩⟩⟩

theorem pairBound_injective (N : ℕ) : Function.Injective (pairBound (N := N)) := by
  intro x y h
  have ha := congrArg (fun p : pairBounds N => p.val.1) h
  have hr := congrArg (fun p : pairBounds N => p.val.2) h
  change x.a = y.a at ha
  change x.r = y.r at hr
  have hc : x.c = y.c := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr x.positive.ne')
    rw [x.equation, ha, hr, y.equation]
  exact Accepted.ext ha hr hc

instance (N : ℕ) : Fintype (Reduced N) :=
  Fintype.ofInjective pairBound (pairBound_injective N)

theorem nonempty_reduced {N : ℕ} (hN : 0 < N) : Nonempty (Reduced N) := by
  exact ⟨⟨1, 0, 3 * (N : ℤ), by decide, by decide, by decide, by simp [disc],
    by omega, fun _ => by decide, by simp⟩⟩

/-- The coin bound for all proposed leading coefficients. -/
def RootBound (N : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ cap N →
    KalaiRootCRT.count (disc N) a ≤ 4 * KalaiDyadicProposal.multiplicity a

theorem coin_bound {N : ℕ} (h : RootBound N) (x : Reduced N) :
    KalaiRootCRT.count (disc N) x.a ≤ 4 * KalaiDyadicProposal.multiplicity x.a :=
  h x.a x.positive (Nat.le_sqrt.mpr (by simpa only [pow_two] using x.leading_square_bound))

def pairMass {N : ℕ} (K : ℕ) (hK : cap N ≤ 2 ^ K) (x : Reduced N) : ℝ :=
  rootMass K x.a (KalaiRootCRT.count (disc N) x.a)
    ((Nat.le_sqrt.mpr (by simpa only [pow_two] using x.leading_square_bound)).trans hK)

theorem pair_mass {N K : ℕ} (hK : cap N ≤ 2 ^ K) (h : RootBound N) (x : Reduced N) :
    pairMass K hK x = 1 / (4 * denominator K) :=
  accepted_pair_mass x hK (KalaiRootCRT.accepted_count_pos x) (coin_bound h x)

def proposalSuccess {N : ℕ} (K : ℕ) (hK : cap N ≤ 2 ^ K) : ℝ :=
  ∑ x : Reduced N, pairMass K hK x

theorem proposal_success {N K : ℕ} (hK : cap N ≤ 2 ^ K) (h : RootBound N) :
    proposalSuccess K hK = (Fintype.card (Reduced N) : ℝ) / (4 * denominator K) := by
  simp only [proposalSuccess, pair_mass hK h, sum_const, card_univ, nsmul_eq_mul, mul_one_div]

def classMass {N : ℕ} [IsDomain (Zsqrtd (disc N))] (K : ℕ) (hK : cap N ≤ 2 ^ K)
    (t : ClassGroup (Zsqrtd (disc N))) : ℝ :=
  ∑ x : Reduced N, if x.classOf = t then pairMass K hK x else 0

theorem class_mass {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
    (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (h : RootBound N)
    (t : ClassGroup (Zsqrtd (disc N))) :
    classMass K hK t = 1 / (4 * denominator K) := by
  have hD : disc N < 0 := by dsimp [disc]; have := Int.natCast_pos.mpr hN; linarith
  obtain ⟨x, hx⟩ := KalaiClassSurjectivity.class_surjective hD t
  rw [← hx, classMass]
  simp only [(KalaiClassDistinct.class_injective hD.le).eq_iff]
  rw [sum_ite_eq', if_pos (mem_univ _), pair_mass hK h]

private theorem normalized_mass {N K : ℕ}
    (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (h : RootBound N) :
    (1 / (4 * denominator K)) / proposalSuccess K hK = 1 / (Fintype.card (Reduced N) : ℝ) := by
  rw [proposal_success hK h]
  have hd : 0 < denominator K :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr (labels_nonempty K))) (by positivity)
  letI := nonempty_reduced hN
  have hc : (Fintype.card (Reduced N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp [hd.ne', hc]

theorem completed_pair_mass {N K : ℕ} (hN : 0 < N) (hK : cap N ≤ 2 ^ K)
    (h : RootBound N) (x : Reduced N) :
    pairMass K hK x / proposalSuccess K hK = 1 / (Fintype.card (Reduced N) : ℝ) := by
  rw [pair_mass hK h]
  exact normalized_mass hN hK h

theorem completed_class_mass {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
    (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (h : RootBound N)
    (t : ClassGroup (Zsqrtd (disc N))) :
    classMass K hK t / proposalSuccess K hK = 1 / (Fintype.card (Reduced N) : ℝ) := by
  rw [class_mass hN hK h]
  exact normalized_mass hN hK h

theorem independent_array_mass {N K : ℕ} [IsDomain (Zsqrtd (disc N))]
    (hN : 0 < N) (hK : cap N ≤ 2 ^ K) (h : RootBound N)
    {ι : Type*} [Fintype ι] (t : ι → ClassGroup (Zsqrtd (disc N))) :
    (∏ i, classMass K hK (t i) / proposalSuccess K hK) =
      1 / (Fintype.card (Reduced N) : ℝ) ^ Fintype.card ι := by
  simp only [completed_class_mass hN hK h, prod_const, card_univ, div_pow, one_pow]

end KalaiClassLaw

#print axioms KalaiClassLaw.proposal_success
#print axioms KalaiClassLaw.class_mass
#print axioms KalaiClassLaw.completed_class_mass
#print axioms KalaiClassLaw.independent_array_mass
