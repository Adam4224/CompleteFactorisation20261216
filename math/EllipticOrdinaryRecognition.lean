module

public import EllipticOrdinarySecondary
public import EllipticFundamentalCharacter

@[expose] public section

/-! Astra 6.2. Use the ordinary part of the Deuring identity for both
physical elliptic populations. The target removes only trace zero and
uses the one-sided Epstein bound with the native Kronecker characters. -/
noncomputable section
namespace EllipticOrdinaryRecognition
open Real Finset EllipticClassNumberTarget EllipticEpsteinTarget EllipticKroneckerEulerLaws
open EllipticFundamentalCharacter
open EllipticOrdinaryTarget (OrdinaryDeuring ordinary_of_nonzero)
open EllipticOrdinarySecondary FastEllipticPublished FastEllipticTargetOnly
open GuardedEllipticTrial GuardedEllipticProbability
open scoped Classical BigOperators
set_option maxHeartbeats 7000000

/-- Keep the same published factor `|S|−2`, although GRH leaves at most
one trace to remove from the central set. -/
theorem target (grh : CharacterAbel.GRH) (deuring : OrdinaryDeuring) :
    TargetTriples triplePrice := by
  intro p _ p3 S central
  let U:=S.erase (p+1)
  have subset : U⊆S := erase_subset _ _
  have size : (S.card:ℝ)-2≤U.card := by
    have step : S.card≤U.card+1 := by
      by_cases h : p+1∈S
      · exact (card_erase_add_one h).symm.le
      · rw [show U=S from Finset.erase_eq_of_notMem h]; omega
    have cast : (S.card:ℝ)≤(U.card:ℝ)+1 := by exact_mod_cast step
    linarith only [cast]
  let price := triplePrice*(p:ℝ)^2*sqrt (p:ℝ)/log (p:ℝ)
  have p1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have price0 : 0≤price := by
    dsimp only [price]
    exact div_nonneg (mul_nonneg (mul_nonneg triplePrice_pos.le (sq_nonneg _)) (sqrt_nonneg _)) (log_pos p1).le
  have each (m : ℕ) (hm : m∈U) : price≤(Nat.card (ModelOrders p {m}):ℝ) :=
    lowerAtOrder grh deuring (primeLaw nativeCharacters) p p3 (central m (subset hm))
      (ordinary_of_nonzero Fact.out (central m (subset hm)) (ne_of_mem_erase hm))
  calc
    _ = ((S.card:ℝ)-2)*price := by dsimp only [price]; ring
    _ ≤ (U.card:ℝ)*price := mul_le_mul_of_nonneg_right size price0
    _ = ∑ _m∈U,price := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑m∈U,(Nat.card (ModelOrders p {m}):ℝ) := sum_le_sum each
    _ ≤ ∑m∈S,(Nat.card (ModelOrders p {m}):ℝ) :=
      sum_le_sum_of_subset_of_nonneg subset (fun _ _ _=>by positivity)
    _ = _ := by rw [rawOrderSum,Nat.cast_sum]

def constant : ℝ := min triplePrice (1/73728)

theorem constant_pos : 0<constant := lt_min triplePrice_pos (by norm_num)

/-- Both exact original triples at a common constant. The ordinary class
identity is the only geometric statement used for either population. -/
theorem both (grh : CharacterAbel.GRH) (deuring : OrdinaryDeuring) :
    PublishedTriples constant := by
  constructor
  · intro p _ p3 S sc
    have p1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
    have ls := log_pos p1
    by_cases card : 2≤S.card
    · have size : 0≤(S.card:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast card)
      have initial := mul_le_mul_of_nonneg_right (min_le_left triplePrice (1/73728)) size
      have hs := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right initial (sq_nonneg (p:ℝ))) (sqrt_nonneg (p:ℝ))
      exact (div_le_div_of_nonneg_right hs ls.le).trans (target grh deuring p p3 S sc)
    · have size : (S.card:ℝ)-2≤0 := sub_nonpos.mpr (by exact_mod_cast (show S.card≤2 by omega))
      have sign := mul_nonpos_of_nonneg_of_nonpos constant_pos.le size
      have h := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg sign (sq_nonneg (p:ℝ))) (sqrt_nonneg (p:ℝ))) ls.le
      exact h.trans (Nat.cast_nonneg _)
  · intro q _ q3 r rp
    calc
      _ ≤ (1/73728:ℝ)*(q:ℝ)^3 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (q:ℝ)^3/73728 := by ring
      _ ≤ _ := secondary deuring q q3 r rp

end EllipticOrdinaryRecognition
set_option linter.hashCommand false in
#print axioms EllipticOrdinaryRecognition.target
set_option linter.hashCommand false in
#print axioms EllipticOrdinaryRecognition.both
