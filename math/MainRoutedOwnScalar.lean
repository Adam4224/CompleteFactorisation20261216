module

public import OriginalMainOrdinaryScalarLower

@[expose] public section

/-! Astra 6.2. The modulus-one scalar observation on an ordinary
main source, before any child is selected. -/
noncomputable section
namespace MainRoutedOwnScalar
open Finset Filter Real FifthWindowCase FifthIncoming
open OriginalMainScalarObservation ScalarConditioned GaussianFibres
open scoped Classical BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def unmarked (F h : ℤ) (hn : h≠0) : Root :=
  ⟨F,h,1,0,F,by decide,hn,⟨1,0,by ring⟩,by ring⟩

theorem allLabels (F h : ℤ) (hn : h≠0) : (unmarked F h hn).allowed=Set.univ := by
  ext j
  change (1:ℤ)∣F+h*j ↔ True
  simp

theorem tapeObservation (n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (hn : FifthSourceIdealPair.multiplier Q r v≠0) (x : Fin (n+2)→ℤ) :
    let R := unmarked (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v) hn
    (R.divide (ScalarCoefficientPlane.target n v.1 v.2 x)).natAbs=FifthOwnFieldCount.fieldValue n Q r f v x := by
  intro R
  unfold FifthOwnFieldCount.fieldValue
  rw [FifthSourceIdealPair.listedObservation]
  dsimp only [R,unmarked,Root.divide]
  rw [Int.ediv_one]

theorem finiteAt {n Q r j σ : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (vb : 0<v.2) (prim : v.1.Coprime v.2) (hn : FifthSourceIdealPair.multiplier Q r v≠0)
    (large : 64≤j) (sp : 0<σ) (dim : n+2≤j)
    (fine : FifthSourceIdealPair.scalarError v (σ:ℝ)<1)
    (factor : (1+FifthSourceIdealPair.scalarError v (σ:ℝ))^(n+1)/
      (1-FifthSourceIdealPair.scalarError v (σ:ℝ))^(n+1)≤2)
    (z : ℕ) (δ d : ℝ) :
    let R := unmarked (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v) hn
    let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
    let T := FifthSourceIdealPair.dividedWidth R S
    let h := (R.h.natAbs:ℝ)
    let c := FifthSourceIdealPair.center R
    let J := GaussianSlice.window T h R.x₀ c 4
    let G := ScalarPopulations.ordinary z
    thetaError (T/h)≤1/2 →
    δ*d*(T/h)≤∑i∈J,G (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs →
    2*exp (-((j:ℝ)^10))≤scalarConstant δ*d →
    scalarConstant δ*d≤DyadicCoefficientDraw.tape σ j (n+2)
      (DyadicSearchLaw.completed (fun x => G (FifthOwnFieldCount.fieldValue n Q r f v x))) := by
  intro R S T h c J G flat count error
  let g := fun x => G (FifthOwnFieldCount.fieldValue n Q r f v x)
  let F := fun a : ℤ => G a.natAbs
  let φ := ScalarCoefficientPlane.target n v.1 v.2
  have σ1 : 1≤(σ:ℝ) := Nat.one_le_cast.mpr sp
  have h0 : 0<h := Nat.cast_pos.mpr (Int.natAbs_pos.mpr R.hn)
  have S0 : 0<S := mul_pos (Nat.cast_pos.mpr sp)
    (mul_pos (pow_pos (Nat.cast_pos.mpr vb) _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have T0 : 0<T := div_pos (mul_pos S0 (by simpa only [h,Nat.cast_natAbs,Int.cast_abs] using h0))
    (Int.cast_pos.mpr R.qpos)
  have f01 (i : ℤ) : 0≤F i ∧ F i≤1 := PhysicalSignedPhase.Test.unit (.ordinary (y:=z)) _
  have g01 (x : Fin (n+2)→ℤ) : 0≤g x ∧ g x≤1 := PhysicalSignedPhase.Test.unit (.ordinary (y:=z)) _
  have gU : ∀x,|g x|≤1 := fun x => (abs_of_nonneg (g01 x).1).le.trans (g01 x).2
  have k := scalarLower v vb prim σ1 R fine factor F f01
  change (1/2:ℝ)*FibreWeights.mean (R.gaussianWeight S) (fun i => F (R.value i))≤
    FibreWeights.conditioned (CoefficientLaw.raw σ) φ R.allowed (fun j => F (R.divide j)) at k
  rw [oriented R S F,show R.allowed=Set.univ from allLabels _ _ _] at k
  have plain : FibreWeights.conditioned (CoefficientLaw.raw σ) φ Set.univ (fun j => F (R.divide j))=
      FibreWeights.mean (CoefficientLaw.raw σ) (fun x => F (R.divide (φ x))) := by
    simp only [FibreWeights.conditioned,FibreWeights.mean,Set.indicator_univ,mul_one]
  rw [plain] at k
  have form : (fun x => F (R.divide (φ x)))=g := by
    funext x
    exact congrArg G (tapeObservation n Q r f v hn x)
  rw [form] at k
  have gauss := gaussianLower T0 h0 R.x₀ c flat J (fun i hi => (GaussianSlice.windowIff h0 _).mp hi)
    (fun i => F (PhysicalCentralRows.physical R.x₀ R.h.natAbs i)) (fun _ => f01 _)
  have Tdiv := div_pos T0 h0
  have estimate : 2*scalarConstant δ*d≤FibreWeights.mean (CoefficientLaw.raw σ) g := by
    have ab := mul_le_mul_of_nonneg_left gauss (by norm_num : (0:ℝ)≤1/2)
    have exp0 := (exp_pos (-(16*Real.pi))).le
    have c := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left count exp0)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) Tdiv.le)
    have p := mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤1/2)
    have r : 2*scalarConstant δ*d=(1/2:ℝ)*(exp (-(16*Real.pi))*(δ*d*(T/h))/(2*(T/h))) := by
      unfold scalarConstant
      field_simp [T0.ne',h0.ne']
      ring
    rw [r]
    exact p.trans (ab.trans k)
  have dist := (abs_le.mp (DyadicSearchLaw.originalSigned j σ (n+2) large sp dim g gU)).1
  change -(2*exp (-((j:ℝ)^10)))≤DyadicCoefficientDraw.tape σ j (n+2)
    (DyadicSearchLaw.completed g)-FibreWeights.mean (CoefficientLaw.raw σ) g at dist
  linarith only [estimate,dist,error]

#print axioms MainRoutedOwnScalar.finiteAt
end MainRoutedOwnScalar
