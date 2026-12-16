module

public import MainFivePrivateClasses
public import PrivateFiveEntropy
public import PrivateActualCapacity

@[expose] public section

/-! Astra 6.2. Explicit lower bound for the first successful private
draw on a single original main field including all five balanced windows. -/
noncomputable section
namespace MainFivePhysicalMass
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization FifthOwnRationalPopulation MainRoutedSchedule
open MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open PrivateWindowPopulations PrivateWindowMinimum KalaiClassLaw
open FifthCleanOctaves (onField fieldMono)
open scoped Classical BigOperators Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000
abbrev k := MainRoutedSchedule.count
def numerator (N : ℕ) := ∏ j : Fin 5,(2*radius N j+1)^(k N j)*2^(k N j*centre N j)
def denominator (N : ℕ) := ∏ j : Fin 5,(2*k N j*radius N j+1)*
  ((k N j).factorial*(64*topBits N)^(k N j))

private theorem denPos {N : ℕ} (h : 0<topBits N) : 0<denominator N := by
  exact Finset.prod_pos (fun j _ => Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.mul_pos (by decide : 0<64) h))))

theorem finite : ∀ᶠ N : ℕ in atTop, numerator N ≤ denominator N * choices (@capacity N) := by
  filter_upwards [PrivateActualCapacity.bands] with N price
  exact PrivateFiveEntropy.finiteCharge capacity (fun _ => 64*topBits N) price.1
    (fun i => (price.2 i).1) (fun i => (price.2 i).2)

def firstHit {N K : ℕ} (hK : cap N ≤ 2^K) (S : PrivateWindowPopulations.Mask N) :=
  ∑' t : ℕ, ∑ z ∈ represented S, (1-KalaiPhysicalFilter.physicalAcceptMass hK)^t*
    KalaiPhysicalFilter.physicalPairMass hK z

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n K : ℕ) (hK : cap N≤2^K),(deg : n+2=mainDegree N) → Odd N →
      (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (mo : F.Monic) (ir : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A:=asInternal deg mo ir fd base
      let u:=originalSampler N large sp
      onField u N n (fun Q r xs=>if firstHit hK (MainFivePrivateClasses.mask A base.form Q r xs) <
          numerator N / ((denominator N:ℝ)*Fintype.card (Reduced N)) then 1 else 0) ≤
        (D N)^(-2*B N)+1/16 := by
  filter_upwards [MainFivePrivateClasses.supply rh grh,finite,MainRoutedSchedule.smallTime,
    eventually_gt_atTop (0:ℕ)] with N all charge big pos
  intro n K hK deg odd rough F mo ir fd base large sp A u
  let mask := MainFivePrivateClasses.mask A base.form
  apply le_trans (fieldMono u N n _ (fun Q r xs=>if (represented (mask Q r xs)).card <
    choices (@capacity N) then 1 else 0) _) (all n deg odd rough F mo ir fd base large sp)
  intro Q _ r _ xs
  by_cases notEnough : (represented (mask Q r xs)).card < choices (@capacity N)
  · rw [if_pos notEnough]
    split <;> norm_num
  · have terms := charge.trans (Nat.mul_le_mul_left _ (le_of_not_gt notEnough))
    have counts : (numerator N:ℝ) ≤ (denominator N:ℝ)*(represented (mask Q r xs)).card := by exact_mod_cast terms
    have tpos : 0<topBits N := by have := big.1; omega
    have den : 0<(denominator N:ℝ) := Nat.cast_pos.mpr (denPos tpos)
    have cls : (0:ℝ)<Fintype.card (Reduced N) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_reduced pos))
    have lower : (numerator N:ℝ)/((denominator N:ℝ)*Fintype.card (Reduced N)) ≤ firstHit hK (mask Q r xs) := by
      rw [firstHit,(actualMass pos hK (mask Q r xs)).tsum_eq,← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ den).mpr (by linarith only [counts])) cls.le
    rw [if_neg notEnough,if_neg (not_lt.mpr lower)]

end MainFivePhysicalMass
#print axioms MainFivePhysicalMass.physical
