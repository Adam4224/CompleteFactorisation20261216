module

public import MainActualRecursiveMass

@[expose] public section

/-! Astra 6.2. Simultaneous finite-depth certificates on the actual
public field. An unfinished branch consumes a failure at its last level. -/
noncomputable section
namespace MainActualRecursiveTree
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open OriginalMainRootedResidual OriginalMainLocalCount MainActualRecursiveMass MainActualDescentDepth
open MainParentChildExchange FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def failedTree {N n : ℕ} (A : BaseFamily N n) : ℕ→ℕ→Mask
  | 0, _ => fun _ _ _ _ _=>True
  | h+1,e => extend e A (failedTree A h (step N e))

theorem capShift (N e h : ℕ) : capAt N (step N e) h=capAt N e (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (step N) ih

theorem chargeNonneg : 0≤chargeConstant := by
  unfold chargeConstant OriginalMainScalarObservation.scalarConstant
  exact div_nonneg (by norm_num) (div_nonneg
    (div_nonneg (mul_nonneg (exp_pos _).le (by norm_num)) (by norm_num))
    (mul_nonneg (by norm_num) ((exp_pos _).le.trans (le_max_left _ _))))

theorem gainOne {N : ℕ} (d0 : 0≤D N) : 1≤gain N := by
  unfold gain
  exact le_add_of_nonneg_right (mul_nonneg chargeNonneg (rpow_nonneg d0 _))

theorem gridMono {N e j : ℕ} (d0 : 0≤D N) (le : e≤j) : gridCost N e≤gridCost N j := by
  unfold gridCost
  apply mul_le_mul_of_nonneg_left (add_le_add_right (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) le))) _)
  exact mul_nonneg (by norm_num [MainMarkedGridException.constant]) (rpow_nonneg d0 _)

theorem unitNonneg {N e : ℕ} (d0 : 0≤D N) : 0≤unitCost N e := by
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have rat : NumericalPrimeBands.ratio<1 := exp_lt_one_iff.mpr (by linarith only [l2])
  have lg : 0≤log ((2^e:ℕ):ℝ) := log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_pow' e 1))
  unfold unitCost recognitionCost gridCost residualCost
  have gc : 0≤3+2*MainMarkedGridException.constant := by norm_num [MainMarkedGridException.constant]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (by norm_num) (sub_nonneg.mpr rat.le))) (exp_pos _).le)
    (mul_nonneg (mul_nonneg gc (rpow_nonneg d0 _)) (add_nonneg zero_le_one lg)))
    (mul_nonneg (mul_nonneg chargeNonneg (rpow_nonneg d0 _)) (rpow_nonneg d0 _))

theorem finite (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N →
    (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
    ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (h e : ℕ),baseBits N≤e → e≤firstBits N → capAt N e h=baseBits N →
    let u := originalSampler N large sp
    total e u A (failedTree A h e)≤(h:ℝ)*(gain N)^h*unitCost N (firstBits N) := by
  filter_upwards [oneStep rh grh,printedStep,geometry] with N native cut geom
  intro n deg rough A large sp h
  let u := originalSampler N large sp
  let g := gain N
  let R := unitCost N (firstBits N)
  have d0 : 0≤D N := zero_le_one.trans geom.1
  have g1 : 1≤g := gainOne d0
  have R0 : 0≤R := unitNonneg d0
  induction h with
  | zero =>
    intro e _ _ endpoint
    change e=baseBits N at endpoint
    subst e
    simp [total,MainPrintedCapPartition.bandMass,PrimeCharacteristic.primes]
  | succ h ih =>
    intro e elo ehi reached
    let b := step N e
    have blo : baseBits N≤b := le_max_left _ _
    have bhi : b≤e := (cut e elo ehi).2.2.1
    have hchild := ih b blo (bhi.trans ehi) ((capShift N e h).trans reached)
    have top := native n e deg elo ehi rough A large sp (failedTree A h b)
    have mono : unitCost N e≤R := add_le_add_left (add_le_add_right (gridMono d0 ehi) _) _
    have q := add_le_add mono (mul_le_mul_of_nonneg_left hchild (zero_le_one.trans g1))
    have one : R≤g^(h+1)*R := le_mul_of_one_le_left R0 (one_le_pow₀ (n := _) g1)
    change total e u A (failedTree A (h+1) e)≤_ at top
    refine (top.trans q).trans ?_
    change R+g*((h:ℝ)*g^h*R)≤((h+1:ℕ):ℝ)*g^(h+1)*R
    rw [Nat.cast_add_one,pow_succ] at *
    nlinarith only [one]

theorem allLevels (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
    ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      total e (originalSampler N large sp) A (failedTree A N.size.size e)≤
      (N.size.size:ℝ)*(gain N)^N.size.size*unitCost N (firstBits N) := by
  filter_upwards [finite rh grh,terminal] with N tree stop
  intro n e deg elo ehi rough A large sp
  exact tree n deg rough A large sp _ e elo ehi (stop e elo ehi)

end MainActualRecursiveTree
#print axioms MainActualRecursiveTree.allLevels
