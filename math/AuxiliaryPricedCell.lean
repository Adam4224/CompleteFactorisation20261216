module

public import AuxiliaryRankPrice

@[expose] public section

/-! Astra 6.2. Sufficient numerical prices on each actual good
auxiliary tape give the printed stopped counts under guarded recognition. -/
noncomputable section
namespace AuxiliaryPricedCell
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales OriginalMainCalibration PhysicalPointTest
open FifthChildRationalPopulation (rankSpace rawBox)
open AuxiliaryPrintedNativeMoments (hits lowerConstant)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySearchCalibration (meanFloorConstant meanFloorConstant_pos)
open FifthPrintedStoppedSource
open scoped Topology Classical BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

theorem prices {D P Z C : Finset (ℕ×ℕ)} {I : ℕ} {u μ m δ : ℝ}
    (ipos : 0<I) (μpos : 0<μ)
    (mean : meanFloorConstant*(m*δ)≤μ)
    (point : (2*meanFloorConstant)*((P.card:ℝ)*δ)≤μ)
    (density : (4/meanFloorConstant)*u≤(I:ℝ)*(m*δ))
    (ref : 1≤(I:ℝ)*((2*meanFloorConstant)*δ))
    (good : μ/4≤(C.card:ℝ)) (upper : (Z.card:ℝ)≤3*μ/2)
    (rank : (rankSpace D.card:ℝ)≤4*u+2) :
    P.card≤4*I*C.card ∧ Z.card≤16*C.card ∧ rankSpace D.card≤256*I*C.card := by
  have I1 : 1≤(I:ℝ) := by exact_mod_cast ipos
  have cpos : 0<C.card := by
    exact Nat.cast_pos.mp ((div_pos μpos (by norm_num)).trans_le good)
  have IC : 1≤(I:ℝ)*C.card := by
    exact one_le_mul_of_one_le_of_one_le I1 (by exact_mod_cast cpos)
  have m0 := meanFloorConstant_pos
  have p : (P.card:ℝ)≤(I:ℝ)*μ := by
    have a := mul_le_mul_of_nonneg_right ref (Nat.cast_nonneg P.card)
    have b := mul_le_mul_of_nonneg_left point (Nat.cast_nonneg I)
    nlinarith only [a,b]
  have cb : (Z.card:ℝ)≤16*C.card := by linarith only [upper,good,(show (0:ℝ)≤C.card from Nat.cast_nonneg _)]
  have comp : 4*u≤(I:ℝ)*μ := by
    have a := mul_le_mul_of_nonneg_right density m0.le
    have b := mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg I)
    have e : (4/meanFloorConstant)*u*meanFloorConstant=4*u := by
      rw [mul_right_comm,div_mul_cancel₀ _ m0.ne']
    rw [e] at a
    calc
      _ ≤ _ := a
      _ ≤ _ := by simpa only [mul_comm meanFloorConstant,mul_assoc] using b
  have rc : (rankSpace D.card:ℝ)≤256*(I:ℝ)*C.card := by
    have u := mul_le_mul_of_nonneg_left good (show (0:ℝ)≤I from Nat.cast_nonneg _)
    nlinarith only [rank,comp,u,IC]
  refine ⟨?_,by exact_mod_cast cb,by exact_mod_cast rc⟩
  have pc : (P.card:ℝ)≤4*(I:ℝ)*C.card := by
    have c := mul_le_mul_of_nonneg_left good (show (0:ℝ)≤I from Nat.cast_nonneg _)
    nlinarith only [p,c,IC]
  exact_mod_cast pc

theorem stopped {D P Z C : Finset (ℕ×ℕ)} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : Gates D P Z C trial)
    (P_D : P⊆D) (Z_P : Z⊆P) (C_Z : C⊆Z) (step : History→Block D G→History) (N : ℕ) (h : History)
    (price : P.card≤4*AuxiliaryStoppedQuota.inverse N*C.card ∧ Z.card≤16*C.card ∧
      rankSpace D.card≤256*AuxiliaryStoppedQuota.inverse N*C.card) :
    16*2^N.size*(N.size+1)*stoppedFailures (blocks D G) trial step
      (AuxiliaryStoppedQuota.raw N) (AuxiliaryStoppedQuota.algebraic N) (AuxiliaryStoppedQuota.verified N) h
      ≤(blocks D G).length^(AuxiliaryStoppedQuota.raw N) :=
  pricedRanks law P_D Z_P C_Z step N (AuxiliaryStoppedQuota.inverse N) (AuxiliaryStoppedQuota.inverse N)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) h price.1 price.2.1 price.2.2

end AuxiliaryPricedCell
#print axioms AuxiliaryPricedCell.prices
#print axioms AuxiliaryPricedCell.stopped
