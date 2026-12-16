module

public import MainRoutedOwnNative

@[expose] public section

/-! Astra 6.2. Exact counting on the completed unmarked draw for the
first three printed source windows. -/
noncomputable section
namespace MainRoutedOwnCount
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule
open MainRoutedOwnNative OriginalMainLocalCount FifthOwnFieldCount
open FifthOwnRationalPopulation (fieldHeight workScale)
open scoped Classical Topology BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def count (N n : ℕ) (win : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (a : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈MainRoutedRaw.rationalPoints N win p Q r,ordinary N n win Q r f v a

theorem countTape (N n : ℕ) (win : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) :
    DyadicSearchLaw.completed (count N n win p Q r f) xs=
      ((MainRoutedRaw.ordinaryPoints N n win p Q r f xs).card:ℝ) := by
  unfold DyadicSearchLaw.completed MainRoutedRaw.ordinaryPoints
  by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · rw [if_pos h,if_pos h]
    unfold count ordinary ScalarPopulations.ordinary
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
  · simp only [if_neg h,card_empty,Nat.cast_zero]


theorem meanSumIdentity (N n : ℕ) (win : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2)) :
    MainRoutedRaw.μ N n win p Q r f =
      ∑v∈MainRoutedRaw.rationalPoints N win p Q r,finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (ordinary N n win Q r f v) := by
  rw [←meanSum]
  unfold MainRoutedRaw.μ finiteMean
  exact congrArg _ (funext (fun xs => (countTape N n win p Q r f xs).symm))

/-- The native mean remains valid when an arbitrarily large share of
the original rational environments has few points. Every completed
tape contributes its actual count and every exhausted tape gives zero. -/
theorem trueMean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ∀ A : FixedBase N n Q r,
    let S := MainRoutedRaw.rationalPoints N win p Q r
    let k := OriginalMainScalarObservation.scalarConstant (1/512)
    k*exp (-(965/1000:ℝ)*H N)*(S.card:ℝ)≤
      k*(∑v∈S,MainRoutedOwnNative.density N win Q r v) ∧
    k*(∑v∈S,MainRoutedOwnNative.density N win Q r v)≤MainRoutedRaw.μ N n win p Q r A.form := by
  filter_upwards [MainRoutedOwnNative.trueScalarMean rh grh] with N localMean
  intro n win p Q r degree early tag rough hQ hr A S k
  have constant0 : 0≤k := by
    change (0:ℝ)≤exp (-(16*Real.pi))*(1/512)/8
    exact div_nonneg (mul_nonneg (exp_pos _).le (by norm_num)) (by norm_num)
  have onPoint (v) (hv : v∈S) := localMean n win p Q r degree early tag rough hQ hr A v hv
  refine ⟨?_,?_⟩
  · have z : (∑_v∈S,exp (-(965/1000:ℝ)*H N))≤∑v∈S,MainRoutedOwnNative.density N win Q r v :=
      sum_le_sum fun v hv => (onPoint v hv).1
    simp only [sum_const,nsmul_eq_mul] at z
    have zz := mul_le_mul_of_nonneg_left z constant0
    exact (show k*exp (-(965/1000:ℝ)*H N)*(S.card:ℝ)=
      k*((S.card:ℝ)*exp (-(965/1000:ℝ)*H N)) by ring).le.trans zz
  · rw [meanSumIdentity, mul_sum]
    exact sum_le_sum fun v hv => (onPoint v hv).2

end MainRoutedOwnCount
#print axioms MainRoutedOwnCount.trueMean
