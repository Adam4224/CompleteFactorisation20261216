module

public import FifthOwnSeparated
public import FifthOwnProxy
public import FifthOwnProxyLaw
public import FifthSourcePositiveRows

@[expose] public section

/-! Astra 6.2. The original own-source count and its signed expansion
on one bounded coefficient draw for the whole field. -/
noncomputable section
namespace FifthOwnFieldCount
set_option maxRecDepth 6000
open Filter Real Finset FifthIncoming FifthWindowCase FifthSourcePairCase FifthOwnSeparated
open scoped Topology
open scoped BigOperators Classical

abbrev coordinate (σ j : ℕ) :=
  SamplerTransfer.draw (FiniteGaussianCost.points σ j)
    (fun a => (DyadicCoefficientDraw.weight σ j a:ℝ)) (DyadicCoefficientDraw.proposalSize σ j) (j^24)

/-- Exhaustion assigns zero to the entire observation of this field. -/
def finiteMean (σ j d : ℕ) (f : (Fin d→ℤ)→ℝ) : ℝ :=
  DyadicCoefficientDraw.tape σ j d (DyadicSearchLaw.completed f)

private theorem vectorAdd (σ j d : ℕ) (f g : List (Option ℤ)→ℝ) :
    DyadicCoefficientDraw.tape σ j d (fun a => f a+g a)=
      DyadicCoefficientDraw.tape σ j d f+DyadicCoefficientDraw.tape σ j d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    change coordinate σ j (fun z => DyadicCoefficientDraw.tape σ j d (fun a => f (z::a)+g (z::a))) = _
    simp_rw [ih (fun a => f (_::a)) (fun a => g (_::a))]
    exact drawAdd _ _ _ _ _ _

private theorem vectorScale (σ j d : ℕ) (b : ℝ) (f : List (Option ℤ)→ℝ) :
    DyadicCoefficientDraw.tape σ j d (fun a => b*f a)=b*DyadicCoefficientDraw.tape σ j d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    change coordinate σ j (fun z => DyadicCoefficientDraw.tape σ j d (fun a => b*f (z::a))) = _
    simp_rw [ih (fun a => f (_::a))]
    exact drawMul _ _ _ _ _ _

theorem meanAdd (σ j d : ℕ) (f g : (Fin d→ℤ)→ℝ) :
    finiteMean σ j d (fun a => f a+g a)=finiteMean σ j d f+finiteMean σ j d g := by
  unfold finiteMean
  rw [show DyadicSearchLaw.completed (fun a => f a+g a)=
      (fun a => DyadicSearchLaw.completed f a+DyadicSearchLaw.completed g a) from by
    funext a
    unfold DyadicSearchLaw.completed
    by_cases yes : a=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d a)
    · simp only [if_pos yes]
    · simp only [if_neg yes,zero_add]]
  exact vectorAdd _ _ _ _ _

theorem meanScale (σ j d : ℕ) (b : ℝ) (f : (Fin d→ℤ)→ℝ) :
    finiteMean σ j d (fun a => b*f a)=b*finiteMean σ j d f := by
  unfold finiteMean
  rw [show DyadicSearchLaw.completed (fun a => b*f a)=
      (fun a => b*DyadicSearchLaw.completed f a) from by
    funext a
    unfold DyadicSearchLaw.completed
    by_cases yes : a=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d a)
    · simp only [if_pos yes]
    · simp only [if_neg yes,mul_zero]]
  exact vectorScale _ _ _ _ _

theorem meanZero (σ j d : ℕ) : finiteMean σ j d (fun _ => 0)=0 := by
  simpa only [zero_mul] using meanScale σ j d 0 (fun _ => 0)

theorem meanSum {ι : Type*} (σ j d : ℕ) (S : Finset ι) (f : ι→(Fin d→ℤ)→ℝ) :
    finiteMean σ j d (fun a => ∑ i∈S,f i a)=∑ i∈S,finiteMean σ j d (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using meanZero σ j d
  | @insert i S hi ih => simp only [sum_insert hi,meanAdd,ih]

theorem tapeOrdered {σ j d : ℕ} (sp : 0<σ) (jp : 0<j) (f g : List (Option ℤ)→ℝ)
    (le : ∀a,f a≤g a) : DyadicCoefficientDraw.tape σ j d f≤DyadicCoefficientDraw.tape σ j d g := by
  obtain ⟨capacity,_⟩ := DyadicCoefficientDraw.proposal_bounds sp jp
  let S := FiniteGaussianCost.points σ j
  let w := fun a => (DyadicCoefficientDraw.weight σ j a:ℝ)
  let M := (DyadicCoefficientDraw.proposalSize σ j:ℝ)
  have w0 : ∀a∈S,0≤w a := fun a ha => (DyadicCoefficientDraw.weights sp ha).1
  have w1 (a : ℤ) (ha : a∈S) : w a≤1 :=
    (sub_nonneg.mp (DyadicCoefficientDraw.weights sp ha).2.1).trans
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)))
  have card : (S.card:ℝ)≤M := by dsimp only [S,M]; exact_mod_cast capacity
  have cap : (∑ a∈S,w a)≤M := ((sum_le_sum (s:=S) w1).trans_eq (by simp)).trans card
  have mp : 0<M := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have monotone (u v : Option ℤ→ℝ) (h : ∀a,u a≤v a) : coordinate σ j u≤coordinate σ j v :=
    FiniteGaussianRoot.ordered _ _ _ _ mp w0 cap u v h
  exact FiniteGaussianRoot.listOrdered _ monotone d f g le

theorem meanMono {σ j d : ℕ} (sp : 0<σ) (jp : 0<j) (f g : (Fin d→ℤ)→ℝ) (le : ∀a,f a≤g a) :
    finiteMean σ j d f≤finiteMean σ j d g := by
  apply tapeOrdered sp jp
  intro a
  unfold DyadicSearchLaw.completed
  by_cases yes : a=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d a)
  · simp only [if_pos yes]
    exact le _
  · simp only [if_neg yes,le_refl]

theorem vectorConst (σ j d : ℕ) (t : ℝ) :
    DyadicCoefficientDraw.tape σ j d (fun _ => t)=t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change coordinate σ j (fun _ => DyadicCoefficientDraw.tape σ j d (fun _ => t))=t
    rw [ih]
    exact drawConst _ _ _ _ _

theorem tapeOne (σ j d : ℕ) : DyadicCoefficientDraw.tape σ j d (fun _ => 1)=1 :=
  vectorConst σ j d 1

def completedProbability (σ j d : ℕ) (event : (Fin d→ℤ)→Prop) : ℝ :=
  finiteMean σ j d (fun a => if event a then 1 else 0)

def probabilityWithExhaustion (σ j d : ℕ) (event : (Fin d→ℤ)→Prop) : ℝ :=
  DyadicCoefficientDraw.tape σ j d (fun xs =>
    if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
    then (if event (PhysicalFiniteSampler.decode d xs) then 1 else 0) else 1)

theorem completionLeOne {σ j d : ℕ} (sp : 0<σ) (jp : 0<j) : finiteMean σ j d (fun _ => 1)≤1 := by
  have bound := tapeOrdered (d:=d) sp jp (DyadicSearchLaw.completed (fun _ : Fin d→ℤ => 1)) (fun _ => 1)
    (fun a => by unfold DyadicSearchLaw.completed; split <;> norm_num)
  rw [vectorConst] at bound
  exact bound

theorem probabilityWithExhaustionEq (σ j d : ℕ) (event : (Fin d→ℤ)→Prop) :
    probabilityWithExhaustion σ j d event=completedProbability σ j d event+1-finiteMean σ j d (fun _ => 1) := by
  let A := DyadicSearchLaw.completed (fun a => if event a then (1:ℝ) else 0)
  let B := DyadicSearchLaw.completed (fun _ : Fin d→ℤ => (1:ℝ))
  let K := fun xs => if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
    then (if event (PhysicalFiniteSampler.decode d xs) then (1:ℝ) else 0) else 1
  have eq : (fun xs => K xs+B xs)=(fun xs => A xs+1) := by
    funext a
    dsimp only [K,B,A,DyadicSearchLaw.completed]
    by_cases yes : a=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d a)
    · simp only [if_pos yes]
    · simp only [if_neg yes,zero_add,add_zero]
  have value := congrArg (DyadicCoefficientDraw.tape σ j d) eq
  rw [vectorAdd,vectorAdd,vectorConst] at value
  change DyadicCoefficientDraw.tape σ j d K=DyadicCoefficientDraw.tape σ j d A+1-
    DyadicCoefficientDraw.tape σ j d B
  linarith only [value]

theorem probabilityWithExhaustionMono {σ j d : ℕ} (sp : 0<σ) (jp : 0<j)
    (P Q : (Fin d→ℤ)→Prop) (h : ∀a,P a → Q a) :
    probabilityWithExhaustion σ j d P≤probabilityWithExhaustion σ j d Q := by
  apply tapeOrdered sp jp
  intro xs
  by_cases ok : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
  · simp only [if_pos ok]
    by_cases hit : P (PhysicalFiniteSampler.decode d xs)
    · simp only [if_pos hit,if_pos (h _ hit),le_refl]
    · rw [if_neg hit]; split <;> norm_num
  · simp only [if_neg ok,le_refl]

/-- Both tails of the measured count. The same count is zero on a
failed draw both inside this test and in its mean. -/
def twoSidedProbability (σ j d : ℕ) (count : (Fin d→ℤ)→ℝ) : ℝ :=
  let μ := finiteMean σ j d count
  DyadicCoefficientDraw.tape σ j d (fun xs => if μ/2 < |DyadicSearchLaw.completed count xs-μ| then 1 else 0)

theorem twoSidedOnCompletion (σ j d : ℕ) (count : (Fin d→ℤ)→ℝ) (pos : 0<finiteMean σ j d count) :
    twoSidedProbability σ j d count=
      probabilityWithExhaustion σ j d (fun a => finiteMean σ j d count/2 < |count a-finiteMean σ j d count|) := by
  dsimp only [twoSidedProbability,probabilityWithExhaustion]
  apply congrArg (DyadicCoefficientDraw.tape σ j d)
  funext a
  unfold DyadicSearchLaw.completed
  by_cases ok : a=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d a)
  · simp only [if_pos ok]
  · simp only [if_neg ok,zero_sub,abs_neg,abs_of_pos pos,if_pos (by linarith only [pos] :
      finiteMean σ j d count/2<finiteMean σ j d count)]

theorem exhaustionBound (σ j d : ℕ) (big : 64≤j) (sp : 0<σ) (small : d≤j) :
    1-finiteMean σ j d (fun _ => 1)≤2*exp (-(j:ℝ)^10) := by
  have s1 : (1:ℝ)≤σ := by exact_mod_cast sp
  have pos : 0<∑' a : Fin d→ℤ,CoefficientLaw.raw (σ:ℝ) a :=
    FibreWeights.positive (CoefficientLaw.summable s1) (fun _ => (exp_pos _).le)
      (j:=fun _ => 0) (exp_pos _)
  have ideal : FibreWeights.mean (CoefficientLaw.raw (σ:ℝ)) (fun _ : Fin d→ℤ => 1)=1 := by
    unfold FibreWeights.mean
    simp only [mul_one,div_self pos.ne']
  have bound := DyadicSearchLaw.originalSigned j σ d big sp small (fun _ => 1) (by norm_num)
  rw [ideal] at bound
  have lower := (abs_le.mp bound).1
  change -(2*exp (-(j:ℝ)^10))≤finiteMean σ j d (fun _ => 1)-1 at lower
  linarith only [lower]

theorem markov {σ j d : ℕ} (sp : 0<σ) (jp : 0<j) (f : (Fin d→ℤ)→ℝ) (f0 : ∀a,0≤f a)
    {t : ℝ} (tp : 0<t) : completedProbability σ j d (fun a => t<f a)≤finiteMean σ j d f/t := by
  have point (a : Fin d→ℤ) : (if t<f a then (1:ℝ) else 0)≤t⁻¹*f a := by
    rw [mul_comm,←div_eq_mul_inv]
    split
    · exact (one_le_div tp).mpr (le_of_lt (by assumption))
    · exact div_nonneg (f0 a) tp.le
  have le := meanMono sp jp _ _ point
  change completedProbability σ j d (fun a => t<f a)≤_ at le
  rwa [meanScale,mul_comm,←div_eq_mul_inv] at le

abbrev actualMean (N n : ℕ) := finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)

/-- Exact integer observation at one original point of the fixed-prime
population, before applying a smoothness indicator. -/
def fieldValue (n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : ℕ :=
  (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) v).natAbs

def pointCount (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : ℝ :=
  FifthRetainedPair.ordinary N (fieldValue n Q r f v a)

def pointProxy (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : ℝ :=
  FifthOwnProxy.proxy N (FifthSourceUnit.step Q r v).natAbs (ownRadius N n Q r v) C (fieldValue n Q r f v a)

def pointResidual (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : ℝ :=
  ownResidual N n Q r C f v (VectorCoefficientLaw.listed a)

def count (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) (a : Fin (n+2)→ℤ) : ℝ :=
  ∑ v∈S,pointCount N n Q r f v a

def proxy (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) (a : Fin (n+2)→ℤ) : ℝ :=
  ∑ v∈S,pointProxy N n Q r C f v a

def residual (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) (a : Fin (n+2)→ℤ) : ℝ :=
  ∑ v∈S,pointResidual N n Q r C f v a

private theorem sumPairs {ι κ : Type*} (S : Finset ι) (T : Finset κ) (F : ι×κ→ℝ) :
    ∑ x∈S.product T,F x=∑ v∈S,∑ w∈T,F (v,w) := by
  change ∑ x∈S ×ˢ T,F x=∑ v∈S,∑ w∈T,F (v,w)
  exact Finset.sum_product S T F

theorem countDecompose (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (a : Fin (n+2)→ℤ) : count N n Q r f S a=proxy N n Q r C f S a+residual N n Q r C f S a := by
  unfold count proxy residual
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold pointCount pointProxy pointResidual ownResidual FifthOwnProxy.proxy fieldValue
  ring

theorem signedSquare (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) :
    actualMean N n (fun a => (residual N n Q r C f S a)^2)=
      ∑ vw∈S.product S,actualMean N n (ownProduct N n Q r C f vw.1 vw.2) := by
  rw [←meanSum]
  congr 1
  funext a
  unfold residual ownProduct pointResidual
  rw [sq,Finset.sum_mul,sumPairs]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

private theorem residualBound (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2))
    (S : Finset (ℕ×ℕ)) (a : Fin (n+2)→ℤ) : |residual N n Q r C f S a|≤S.card := by
  unfold residual
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun v _ => FifthRetainedPair.rangeUnit N _ _ C _)).trans_eq (by simp)

private theorem idealScale {d : ℕ} (σ : ℕ) (t : ℝ) (f : (Fin d→ℤ)→ℝ) :
    FibreWeights.mean (CoefficientLaw.raw (σ:ℝ)) (fun a => t*f a)=
      t*FibreWeights.mean (CoefficientLaw.raw (σ:ℝ)) f := by
  unfold FibreWeights.mean
  simp_rw [show ∀x y : ℝ,x*(t*y)=t*(x*y) by intros; ring]
  rw [tsum_mul_left,mul_div_assoc]

set_option maxHeartbeats 1000000 in
/-- Charge the entire signed square once after normalizing by the
square of the actual fixed-prime population size. -/
theorem squareTransfer (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (small : n+2≤N.size) :
    |actualMean N n (fun a => (residual N n Q r C f S a)^2)-
      FibreWeights.mean (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N:ℝ))
        (fun a => (residual N n Q r C f S a)^2)|≤2*(S.card:ℝ)^2*exp (-((N.size:ℝ)^10)) := by
  let b := (S.card:ℝ)^2
  let G (a : Fin (n+2)→ℤ) := (residual N n Q r C f S a)^2
  by_cases em : S=∅
  · subst S
    simp [residual,meanZero,FibreWeights.mean]
  have bp : 0<b := sq_pos_of_pos (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr em)))
  let J (a : Fin (n+2)→ℤ) := G a/b
  have unit (a : Fin (n+2)→ℤ) : |J a|≤1 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) bp.le)]
    apply (div_le_one bp).mpr
    rw [←sq_abs (residual N n Q r C f S a)]
    exact pow_le_pow_left₀ (abs_nonneg _) (residualBound N n Q r C f S a) 2
  have err := DyadicSearchLaw.originalSigned _ _ _ large sp small J unit
  have same : (fun a => b*J a)=G := funext (fun a => mul_div_cancel₀ (G a) bp.ne')
  change |actualMean N n G-FibreWeights.mean (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N:ℝ)) G|≤_
  unfold actualMean
  rw [←same,meanScale,idealScale,←mul_sub,abs_mul,abs_of_pos bp]
  simpa only [b,finiteMean,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left err bp.le

def slopeGap (v w : ℕ×ℕ) : ℝ := |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|

def diagonalPairs (S : Finset (ℕ×ℕ)) := (S.product S).filter (fun vw => vw.1=vw.2)

def closePairs (N : ℕ) (S : Finset (ℕ×ℕ)) := (S.product S).filter (fun vw =>
  vw.1≠vw.2 ∧ slopeGap vw.1 vw.2<1/(ShortDescent.angleBins N:ℝ))

def farPairs (N : ℕ) (S : Finset (ℕ×ℕ)) := (S.product S).filter (fun vw =>
  vw.1≠vw.2 ∧ 1/(ShortDescent.angleBins N:ℝ)≤slopeGap vw.1 vw.2)

def density (N n Q r : ℕ) (v : ℕ×ℕ) : ℝ := FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊

private theorem densityNonneg (N n Q r : ℕ) (v : ℕ×ℕ) : 0≤density N n Q r v := by
  unfold density FifthRadialDensity.ρ PhysicalSmoothProjection.density SmoothRatios.Ψ
  positivity

def referenceMass (N n Q r : ℕ) (S : Finset (ℕ×ℕ)) : ℝ := ∑v∈S,density N n Q r v

def pairContribution (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2))
    (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))) : ℝ :=
  ∑ vw∈T,actualMean N n (ownProduct N n Q r C f vw.1 vw.2)

theorem squareDecompose (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) :
    actualMean N n (fun a => (residual N n Q r C f S a)^2)=
      pairContribution N n Q r C f (diagonalPairs S)+pairContribution N n Q r C f (closePairs N S)+
        pairContribution N n Q r C f (farPairs N S) := by
  rw [signedSquare]
  unfold pairContribution diagonalPairs closePairs farPairs
  simp only [Finset.sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro vw _
  by_cases h : vw.1=vw.2
  · simp [h]
  · simp only [if_neg h,true_and,zero_add,true_iff,ne_eq,h,not_false_eq_true]
    by_cases l : slopeGap vw.1 vw.2<1/(ShortDescent.angleBins N:ℝ)
    · simp only [if_pos l,if_neg (not_le_of_gt l),if_false,add_zero,zero_add]
    · simp only [if_neg l,if_pos (le_of_not_gt l),if_false,zero_add]

theorem diagonalContribution (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ)) :
    pairContribution N n Q r C f (diagonalPairs S)=
      ∑v∈S,actualMean N n (fun a => (pointResidual N n Q r C f v a)^2) := by
  unfold pairContribution diagonalPairs
  rw [Finset.sum_filter,sumPairs]
  apply sum_congr rfl
  intro v hv
  rw [sum_eq_single v]
  · simp only [if_true,ownProduct,pointResidual,sq]
    rfl
  · intro w _ ne
    simp [Ne.symm ne]
  · exact fun h => (h hv).elim

theorem diagonalTrivial (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) :
    pairContribution N n Q r C f (diagonalPairs S)≤S.card := by
  rw [diagonalContribution]
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) (s:=S) ?_).trans_eq
  · simp
  · intro v _
    have point (a : Fin (n+2)→ℤ) : (pointResidual N n Q r C f v a)^2≤1 := by
      have unit := FifthRetainedPair.rangeUnit N (FifthSourceUnit.step Q r v).natAbs (ownRadius N n Q r v) C
        (fieldValue n Q r f v a)
      change |pointResidual N n Q r C f v a|≤1 at unit
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) unit 2).trans_eq (one_pow _)
    exact (meanMono sp jp _ _ point).trans (completionLeOne sp jp)

private theorem pointCountNonneg (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) :
    0≤pointCount N n Q r f v a := by
  unfold pointCount FifthRetainedPair.ordinary ScalarPopulations.ordinary
  split <;> norm_num

private theorem pointCountLeOne (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) :
    pointCount N n Q r f v a≤1 := by
  unfold pointCount FifthRetainedPair.ordinary ScalarPopulations.ordinary
  split <;> norm_num

set_option maxHeartbeats 1200000 in
/-- Uniform positive second moment even on a rational-bad field. The
ordinary all-angle bound is used on unequal pairs and the diagonal is
bounded by the number of points present on that field. -/
theorem ordinarySquareBound (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (K d : ℝ) (K0 : 0≤K) (d0 : 0≤d)
    (densityCap : ∀v∈S,density N n Q r v≤2*d)
    (joint : ∀v∈S,∀w∈S,v≠w → actualMean N n (fun a => pointCount N n Q r f v a*pointCount N n Q r f w a)≤
      K*(density N n Q r v*density N n Q r w)) :
    actualMean N n (fun a => (count N n Q r f S a)^2)≤(S.card:ℝ)+4*K*d^2*(S.card:ℝ)^2 := by
  have expansion : (fun a => (count N n Q r f S a)^2)=
      (fun a => ∑vw∈S.product S,pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a) := by
    funext a
    unfold count
    rw [sq,Finset.sum_mul,sumPairs]
    apply sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
  unfold actualMean
  rw [expansion,meanSum]
  let B (vw : (ℕ×ℕ)×(ℕ×ℕ)) := (if vw.1=vw.2 then (1:ℝ) else 0)+4*K*d^2
  have bound (vw : (ℕ×ℕ)×(ℕ×ℕ)) (h : vw∈S.product S) :
      actualMean N n (fun a => pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a)≤B vw := by
    obtain ⟨hv,hw⟩ := mem_product.mp h
    by_cases same : vw.1=vw.2
    · have unit (a : Fin (n+2)→ℤ) : pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a≤1 := by
        rw [same,←sq]
        exact (pow_le_pow_left₀ (pointCountNonneg N n Q r f vw.2 a) (pointCountLeOne N n Q r f vw.2 a) 2).trans_eq (one_pow _)
      exact ((meanMono sp jp _ _ unit).trans (completionLeOne sp jp)).trans (by
        dsimp only [B]; rw [if_pos same]; exact le_add_of_nonneg_right (by positivity))
    · apply (joint _ hv _ hw same).trans
      dsimp only [B]
      rw [if_neg same,zero_add]
      have price := mul_le_mul (densityCap _ hv) (densityCap _ hw) (densityNonneg N n Q r _) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left price K0]
  have total : ∑vw∈S.product S,B vw=(S.card:ℝ)+4*K*d^2*(S.card:ℝ)^2 := by
    dsimp only [B]
    rw [sum_add_distrib,sumPairs]
    have diag (v : ℕ×ℕ) (hv : v∈S) : ∑w∈S,(if v=w then (1:ℝ) else 0)=1 := by
      rw [sum_eq_single v]
      · simp
      · intro w _ n; simp [Ne.symm n]
      · exact fun h => (h hv).elim
    rw [sum_congr rfl diag]
    have card : (S.product S).card=S.card*S.card := Finset.card_product S S
    simp only [sum_const,nsmul_eq_mul,mul_one,card,Nat.cast_mul]
    ring
  exact (sum_le_sum bound).trans_eq total

/-- On a close distinct pair, the nonnegative crossed terms can be
dropped. Only the ordinary joint count and the squared proxy cap remain. -/
theorem closeUpper (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (L K : ℝ) (L0 : 0≤L)
    (cap : ∀ v∈S,∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤L*density N n Q r v)
    (joint : ∀ vw∈closePairs N S,
      actualMean N n (fun a => pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a)≤
        K*(density N n Q r vw.1*density N n Q r vw.2)) :
    pairContribution N n Q r C f (closePairs N S)≤(K+L^2)*(∑vw∈closePairs N S,density N n Q r vw.1*density N n Q r vw.2) := by
  unfold pairContribution
  rw [mul_sum]
  apply sum_le_sum
  intro vw h
  have hv := (mem_product.mp (mem_filter.mp h).1).1
  have hw := (mem_product.mp (mem_filter.mp h).1).2
  let d₁ := density N n Q r vw.1
  let d₂ := density N n Q r vw.2
  have n₁ : 0≤d₁ := densityNonneg _ _ _ _ _
  have n₂ : 0≤d₂ := densityNonneg _ _ _ _ _
  have uncross (a : Fin (n+2)→ℤ) : ownProduct N n Q r C f vw.1 vw.2 a≤
      pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a+L^2*(d₁*d₂) := by
    have e₁ : pointResidual N n Q r C f vw.1 a=pointCount N n Q r f vw.1 a-pointProxy N n Q r C f vw.1 a := by
      unfold pointResidual pointCount pointProxy ownResidual FifthOwnProxy.proxy fieldValue
      ring
    have e₂ : pointResidual N n Q r C f vw.2 a=pointCount N n Q r f vw.2 a-pointProxy N n Q r C f vw.2 a := by
      unfold pointResidual pointCount pointProxy ownResidual FifthOwnProxy.proxy fieldValue
      ring
    change pointResidual N n Q r C f vw.1 a*pointResidual N n Q r C f vw.2 a≤_
    rw [e₁,e₂]
    have nn₁ := (cap vw.1 hv a).1
    have nn₂ := (cap vw.2 hw a).1
    have cross₁ := mul_nonneg (pointCountNonneg N n Q r f vw.1 a) nn₂
    have cross₂ := mul_nonneg nn₁ (pointCountNonneg N n Q r f vw.2 a)
    have proxyPrice := mul_le_mul (cap vw.1 hv a).2 (cap vw.2 hw a).2 nn₂ (mul_nonneg L0 n₁)
    change _≤(L*d₁)*(L*d₂) at proxyPrice
    nlinarith only [cross₁,cross₂,proxyPrice]
  have bound := meanMono sp jp _ _ uncross
  rw [meanAdd] at bound
  have rest : actualMean N n (fun _ => L^2*(d₁*d₂))≤L^2*(d₁*d₂) := by
    change finiteMean _ _ _ _≤_
    rw [show (fun _ : Fin (n+2)→ℤ => L^2*(d₁*d₂))=(fun _ => (L^2*(d₁*d₂))*1) by funext;ring,meanScale]
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg L) (mul_nonneg n₁ n₂)) (completionLeOne sp jp)
  change _≤(K+L^2)*(d₁*d₂)
  have jointBound := joint vw h
  change _≤K*(d₁*d₂) at jointBound
  nlinarith only [bound,rest,jointBound]

theorem boundedContribution (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2))
    (T : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (ε : ℝ)
    (limit : ∀ vw∈T,|actualMean N n (ownProduct N n Q r C f vw.1 vw.2)|≤
      density N n Q r vw.1*density N n Q r vw.2*ε) :
    |pairContribution N n Q r C f T|≤(∑ vw∈T,density N n Q r vw.1*density N n Q r vw.2)*ε := by
  unfold pairContribution
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum limit).trans_eq (Finset.sum_mul _ _ _).symm)

theorem farBound (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (ε : ℝ) (ε0 : 0≤ε)
    (limit : ∀ v∈S,∀ w∈S,v≠w → 1/(ShortDescent.angleBins N:ℝ)≤slopeGap v w →
      |actualMean N n (ownProduct N n Q r C f v w)|≤density N n Q r v*density N n Q r w*ε) :
    |pairContribution N n Q r C f (farPairs N S)|≤(referenceMass N n Q r S)^2*ε := by
  have point (vw : (ℕ×ℕ)×(ℕ×ℕ)) (hv : vw∈farPairs N S) :
      |actualMean N n (ownProduct N n Q r C f vw.1 vw.2)|≤density N n Q r vw.1*density N n Q r vw.2*ε := by
    obtain ⟨p,ne,gap⟩ := mem_filter.mp hv
    exact limit _ (mem_product.mp p).1 _ (mem_product.mp p).2 ne gap
  have subset : farPairs N S⊆S.product S := filter_subset _ _
  have bound : ∑ vw∈farPairs N S,density N n Q r vw.1*density N n Q r vw.2≤(referenceMass N n Q r S)^2 := by
    have big : ∑ vw∈S.product S,density N n Q r vw.1*density N n Q r vw.2=(referenceMass N n Q r S)^2 := by
      rw [referenceMass,sq,sumPairs,Finset.sum_mul]
      apply sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
    exact (sum_le_sum_of_subset_of_nonneg subset (fun vw _ _ =>
      mul_nonneg (densityNonneg N n Q r vw.1) (densityNonneg N n Q r vw.2))).trans_eq big
  exact (boundedContribution N n Q r C f _ _ point).trans (mul_le_mul_of_nonneg_right bound ε0)

set_option maxHeartbeats 1400000 in
/-- The far part of the square for the complete population at the fixed
rational prime. Every term uses the same field tape and the same base. -/
theorem roughFar (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop,∀ (n Q r : ℕ), n+2=mainDegree N →
      (∀ l : ℕ, l.Prime → l≤roughCutoff N → ¬l∣N) →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M →
      ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
      ∃ c e : ℕ→ℤ,
        FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
        (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧ (∀ j,0≤e j ∧ e j≤1) ∧
        let f := fixed n Q r c e
        FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b ∧
        ∀ (P p y : ℕ), p∈sourcePrimes P → p≤roughCutoff N → y≤roughCutoff N →
        let S := ownPoints y M V p Q r
        |pairContribution N n Q r C f (farPairs N S)|≤(referenceMass N n Q r S)^2*exp (-(76*ShortDescent.rate N)) := by
  filter_upwards [roughFiniteSeparated rh grh C Cp] with N separated
  intro n Q r degree rough M V hQ hr b monic binary bd
  with_reducible
    obtain ⟨c,e,anchor,digits,bits,eval,form,pair⟩ := separated n Q r degree rough hQ hr b monic binary bd
  refine ⟨c,e,anchor,digits,bits,eval,form,?_⟩
  intro P p y hp pl yl S
  apply farBound N n Q r C (fixed n Q r c e) S _ (exp_pos _).le
  intro v hv w hw ne gap
  unfold slopeGap at gap
  with_reducible
    simpa only [actualMean,finiteMean,density] using pair P p y hp pl yl v w hv hw ne gap

theorem squareUpper (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (L K ε : ℝ) (L0 : 0≤L)
    (cap : ∀ v∈S,∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤L*density N n Q r v)
    (joint : ∀ vw∈closePairs N S,
      actualMean N n (fun a => pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a)≤
        K*(density N n Q r vw.1*density N n Q r vw.2))
    (far : |pairContribution N n Q r C f (farPairs N S)|≤(referenceMass N n Q r S)^2*ε) :
    actualMean N n (fun a => (residual N n Q r C f S a)^2)≤
      S.card+(K+L^2)*(∑vw∈closePairs N S,density N n Q r vw.1*density N n Q r vw.2)+
        (referenceMass N n Q r S)^2*ε := by
  rw [squareDecompose]
  exact add_le_add (add_le_add (diagonalTrivial N n Q r C f S sp jp)
    (closeUpper N n Q r C f S sp jp L K L0 cap joint)) ((le_abs_self _).trans far)

def exceptionalMass (N n Q r : ℕ) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (a : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈S,if E v a then density N n Q r v else 0

private theorem exceptionalNonneg (N n Q r : ℕ) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (a : Fin (n+2)→ℤ) :
    0≤exceptionalMass N n Q r S E a := by
  unfold exceptionalMass
  apply sum_nonneg
  intro v _
  split
  · exact densityNonneg N n Q r v
  · exact le_rfl

/-- Use the same field tape for every point. A single-point exception
bound with exhaustion also bounds its completed contribution. -/
theorem exceptionMassBound (N n Q r : ℕ) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (ε : ℝ)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size)
    (prob : ∀v∈S,probabilityWithExhaustion (ShortScorePhysicalWidth.sigma N) N.size (n+2) (E v)≤ε) :
    actualMean N n (exceptionalMass N n Q r S E)≤referenceMass N n Q r S*ε := by
  unfold actualMean exceptionalMass referenceMass
  rw [meanSum,sum_mul]
  apply sum_le_sum
  intro v hv
  have scaled : (fun a => if E v a then density N n Q r v else 0)=
      (fun a => density N n Q r v*(if E v a then 1 else 0)) := by
    funext a
    split <;> simp_all
  rw [scaled,meanScale]
  refine mul_le_mul_of_nonneg_left ?_ (densityNonneg N n Q r v)
  have bound := prob v hv
  rw [probabilityWithExhaustionEq] at bound
  have tail := completionLeOne (d:=n+2) sp jp
  change completedProbability (ShortScorePhysicalWidth.sigma N) N.size (n+2) (E v)≤ε
  linarith only [bound,tail]

def pointBad (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : Prop :=
  let X := ownRadius N n Q r v
  let h := (FifthSourceUnit.step Q r v).natAbs
  PhysicalScalarException.event h (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048)
    (FifthOwnProxyLaw.threshold N X) X
      (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) v)

def proxyCap (N : ℕ) (C : ℝ) := 2*(IntegerInputScales.D N)^(64*(C+2)+1)

set_option maxHeartbeats 1200000 in
/-- The scalar proxy and its exceptional event at every original point,
on the same bounded field tape used for the exact count. -/
theorem ownScalar (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀(n Q r P p y : ℕ) (c e : ℕ→ℤ), n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N →
      (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) → (∀j,0≤e j ∧ e j≤1) →
      let f := fixed n Q r c e
      ∀v∈ownPoints y M V p Q r,
        0<density N n Q r v ∧
        (∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤proxyCap N C*density N n Q r v) ∧
        (∀a,¬pointBad N n Q r f v a → |pointProxy N n Q r C f v a-density N n Q r v|≤density N n Q r v/64) ∧
        probabilityWithExhaustion (ShortScorePhysicalWidth.sigma N) N.size (n+2) (pointBad N n Q r f v)≤
          exp (-(70*ShortDescent.rate N)) := by
  filter_upwards [FifthOwnProxyLaw.ownControl rh C Cp] with N proxyLaw
  intro n Q r P p y c e deg M V hQ hr hp anchor digits bits f v hv
  with_reducible
    obtain ⟨bad,positive,values⟩ := proxyLaw n Q r P p y c e deg hQ hr hp anchor digits bits v hv
  refine ⟨positive,?_,?_,?_⟩
  · intro a
    have data := values (VectorCoefficientLaw.listed a)
    simpa only [DyadicSearchLaw.completed,PhysicalFiniteSampler.inverse,if_true,pointProxy,fieldValue,proxyCap,density]
      using And.intro data.1 data.2.1
  · intro a no
    have bound := (values (VectorCoefficientLaw.listed a)).2.2
    simp only [DyadicSearchLaw.completed,FifthOwnProxyLaw.failedOr,PhysicalFiniteSampler.inverse,if_true] at bound
    have e0 : FifthOwnProxyLaw.exceptional N (FifthSourceUnit.step Q r v).natAbs (ownRadius N n Q r v)
        (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) v)=0 := by
      unfold FifthOwnProxyLaw.exceptional PhysicalScalarException.test
      exact if_neg no
    rw [e0,mul_zero,add_zero] at bound
    exact bound
  · exact bad

set_option maxHeartbeats 1200000 in
/-- The diagonal is negligible at the actual exponential rational
population, using only the lower bound on each point's reference density. -/
theorem diagonalPrice (rh : RiemannHypothesis) (κ : ℝ) (κp : 0<κ) : ∀ᶠ N : ℕ in atTop,
    ∀ (n Q r P p y : ℕ), n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      let S := ownPoints y M V p Q r
      exp (κ*ShortScoreDenominator.W N)≤(S.card:ℝ) →
      let D := referenceMass N n Q r S
      0<D ∧ (S.card:ℝ)≤D^2*exp (-(65*ShortDescent.rate N)) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp IntegerInputScales.Dtop
  filter_upwards [ownDensityFloor rh,IntegerInputScales.geometry,grows.eventually_ge_atTop (4161/κ)]
    with N floor geo large
  intro n Q r P p y deg M V hQ hr hp S size D
  let H := IntegerInputScales.H N
  let R := ShortDescent.rate N
  let A := (IntegerInputScales.D N)^(1/3:ℝ)
  have t0 := (zero_lt_one.trans_le geo.1).le
  have l0 := (zero_lt_one.trans_le geo.2.1).le
  have H0 : 0≤H := mul_nonneg (rpow_nonneg t0 _) l0
  have WH : ShortScoreDenominator.W N=A*H := by
    dsimp only [A,H,ShortScoreDenominator.W,IntegerInputScales.H]
    rw [←mul_assoc,←rpow_add (zero_lt_one.trans_le geo.1)]
    norm_num
  have rH : R≤H := (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1/3)).trans
    (le_mul_of_one_le_right (rpow_nonneg t0 _) geo.2.1)
  have large' : (4161:ℝ)≤κ*A := by
    have h := (div_le_iff₀ κp).mp large
    simpa only [A,Function.comp_apply,mul_comm] using h
  have budget : 4096*H+65*R≤κ*ShortScoreDenominator.W N := by
    rw [WH,←mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right large' H0,rH]
  have sz : exp (4096*H+65*R)≤(S.card:ℝ) := (exp_le_exp.mpr budget).trans size
  have cp : 0<(S.card:ℝ) := (exp_pos _).trans_le sz
  have ref : (S.card:ℝ)*exp (-(2048*H))≤D := by
    dsimp only [D,referenceMass]
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro v hv
    with_reducible
      simpa only [density,H] using floor n P p Q r y deg hQ hr hp v hv
  have basep := mul_pos cp (exp_pos (-(2048*H)))
  have power := pow_le_pow_left₀ basep.le ref 2
  have first : (S.card:ℝ)≤((S.card:ℝ)*exp (-(2048*H)))^2*exp (-(65*R)) := by
    have e : (S.card:ℝ)*exp (-(4096*H+65*R))≥1 := by
      rw [exp_neg,←div_eq_mul_inv]
      exact (one_le_div (exp_pos _)).mpr sz
    calc
      _ ≤ (S.card:ℝ)*((S.card:ℝ)*exp (-(4096*H+65*R))) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left e cp.le
      _ = _ := by
        have he : (exp (-(2048*H)))^2*exp (-(65*R))=exp (-(4096*H+65*R)) := by
          rw [←exp_nat_mul,←exp_add]
          congr 1
          push_cast
          ring
        rw [mul_pow,mul_assoc,he]
        ring
  exact ⟨basep.trans_le ref,first.trans (mul_le_mul_of_nonneg_right power (exp_pos _).le)⟩

set_option maxHeartbeats 1200000 in
private theorem tailPrices (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    let L := proxyCap N C
    let R := ShortDescent.rate N
    0≤L ∧ (L+1)*exp (-(70*R))≤exp (-(69*R)) ∧
    3*exp (-(65*R))≤1/512 ∧ exp (-(69*R))≤1/32 ∧
    2*exp (-((N.size:ℝ)^10))+192*exp (-(65*R))+8*exp (-(69*R))≤exp (-(64*R)) := by
  let a := 64*(C+2)+1
  have debt := IntegerInputScales.Dtop.eventually (TiltedLimits.logBudget (a+2) (by norm_num : (0:ℝ)<13/100))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp IntegerInputScales.Dtop
  filter_upwards [debt,grows.eventually_ge_atTop 200,IntegerInputScales.Dtop.eventually_ge_atTop (exp 1),
    coefficientPrices,IntegerInputScales.geometry] with N cost large dBig coeff geo
  intro L R
  obtain ⟨j64,_,_,_,_,Rcap⟩ := coeff
  have R200 : 200≤R := large
  have d0 := zero_lt_one.trans_le geo.1
  have lD : 1≤log (IntegerInputScales.D N) := (log_exp (1:ℝ)).symm.trans_le (log_le_log (exp_pos _) dBig)
  have a0 : 0≤a := by dsimp only [a]; linarith only [Cp]
  have power : 1≤(IntegerInputScales.D N)^a := one_le_rpow geo.1 a0
  have cL : L=2*(IntegerInputScales.D N)^a := rfl
  have log3 : log 3≤2 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have z : L+1≤exp R := calc
    _ ≤ 3*(IntegerInputScales.D N)^a := by rw [cL]; linarith only [power]
    _ = exp (log 3+a*log (IntegerInputScales.D N)) := by
      rw [exp_add,exp_log (by norm_num : (0:ℝ)<3),rpow_def_of_pos d0,mul_comm a]
    _ ≤ _ := exp_le_exp.mpr (by change (a+2)*log (IntegerInputScales.D N)≤R at cost; linarith only [cost,lD,log3])
  have exc : (L+1)*exp (-(70*R))≤exp (-(69*R)) :=
    (mul_le_mul_of_nonneg_right z (exp_pos (-(70*R))).le).trans_eq
      (by rw [←exp_add,show R+ -(70*R)= -(69*R) by ring])
  have sqTiny : 3*exp (-(65*R))≤1/512 := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith only [R200,add_one_le_exp (65*R)]
  have exTiny : exp (-(69*R))≤1/32 := by
    rw [exp_neg,←one_div]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith only [R200,add_one_le_exp (69*R)]
  let j := (N.size:ℝ)
  have jl : 64≤j := by dsimp only [j]; exact_mod_cast j64
  have j0 : 0≤j := by linarith only [jl]
  have j2 := mul_le_mul_of_nonneg_right jl j0
  have j3 := mul_le_mul_of_nonneg_right j2 j0
  have j3' := mul_le_mul_of_nonneg_left j2 (by norm_num : (0:ℝ)≤64)
  have gain : 1+70*R≤j^10 := by
    have med : 1+70*R≤j^3 := by dsimp only [j,R] at *; nlinarith only [j3,j3',jl,Rcap]
    exact med.trans (pow_le_pow_right₀ (by linarith only [jl]) (by decide))
  have fin : 2*exp (-(j^10))≤exp (-(70*R)) := calc
    _ ≤ exp 1*exp (-(j^10)) := mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
    _ ≤ _ := by rw [←exp_add]; exact exp_le_exp.mpr (by linarith only [gain])
  have one := exp_le_exp.mpr (show -(70*R)≤ -(65*R) by linarith only [R200])
  have two := exp_le_exp.mpr (show -(69*R)≤ -(65*R) by linarith only [R200])
  have fee : 201*exp (-(65*R))≤exp (-(64*R)) :=
    (mul_le_mul_of_nonneg_right (by linarith only [R200,add_one_le_exp R] : (201:ℝ)≤exp R) (exp_pos _).le).trans_eq
      (by rw [←exp_add];congr 1;ring)
  refine ⟨by rw [cL]; positivity,exc,sqTiny,exTiny,?_⟩
  change 2*exp (-(j^10))+192*exp (-(65*R))+8*exp (-(69*R))≤_
  linarith only [fin,one,two,fee]

def jointCap (N k : ℕ) : ℝ := (N.size:ℝ)^k+1

set_option maxHeartbeats 1200000 in
private theorem thinPrices (C A : ℝ) (A0 : 0≤A) (k : ℕ) : ∀ᶠ N : ℕ in atTop,
    0<(ShortDescent.angleBins N:ℝ) ∧
    (jointCap N k+(proxyCap N C)^2)*(4*A)/(ShortDescent.angleBins N:ℝ)≤exp (-(65*ShortDescent.rate N)) := by
  let α := 64*(C+2)+1
  let β := max ((2*k:ℕ):ℝ) (2*α)
  let F := 1+4*A*((3:ℝ)^k+5)
  have F1 : 1≤F := by
    dsimp only [F]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) A0) (by positivity))
  have fp := zero_lt_one.trans_le F1
  have powerLog := IntegerInputScales.Dtop.eventually (TiltedLimits.logBudget (β+log F) (by norm_num : (0:ℝ)<13/100))
  have angles := IntegerInputScales.Dtop.eventually (TiltedLimits.powers 66 (13/100) (1/6) (by norm_num))
  filter_upwards [powerLog,angles,IntegerInputScales.geometry,IntegerInputScales.Dtop.eventually_ge_atTop (exp 1),
    eventually_gt_atTop (0:ℕ)] with N price size geo logSize np
  let D := IntegerInputScales.D N
  let R := ShortDescent.rate N
  let J := (ShortDescent.angleBins N:ℝ)
  have d0 := zero_lt_one.trans_le geo.1
  have lam1 := geo.2.1
  have ln : log (N:ℝ)=D*IntegerInputScales.lam N :=
    (div_mul_cancel₀ _ (zero_lt_one.trans_le lam1).ne').symm
  have jUpper : (N.size:ℝ)≤3*D^2 := by
    have cap := IntegerInputScales.logSize np
    have lamD : IntegerInputScales.lam N≤D := geo.2.2.2.2
    have D2 : (1:ℝ)≤D^2 := one_le_pow₀ (n := _) geo.1
    nlinarith only [cap,ln,mul_le_mul_of_nonneg_left lamD d0.le,D2]
  have b₁ : ((2*k:ℕ):ℝ)≤β := le_max_left _ _
  have b₂ : 2*α≤β := le_max_right _ _
  have b0 : 0≤β := (Nat.cast_nonneg _).trans b₁
  have kp : (N.size:ℝ)^k≤((3:ℝ)^k)*D^β := calc
    _ ≤ (3*D^2)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) jUpper _
    _ = ((3:ℝ)^k)*D^((2*k:ℕ):ℝ) := by rw [mul_pow,←pow_mul,rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le geo.1 b₁) (by positivity)
  have lp : (proxyCap N C)^2≤4*D^β := calc
    _ = 4*D^(2*α) := by
      change (2*D^α)^2=_
      have h : D^α*D^α=D^(2*α) := by rw [←rpow_add d0]; congr 1; ring
      rw [←h]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le geo.1 b₂) (by norm_num)
  have joined : (jointCap N k+(proxyCap N C)^2)*(4*A)≤F*D^β := by
    have bound : jointCap N k+(proxyCap N C)^2≤((3:ℝ)^k+5)*D^β := by
      unfold jointCap
      linarith only [kp,lp,one_le_rpow geo.1 b0]
    exact (mul_le_mul_of_nonneg_right bound (by positivity)).trans
      (by dsimp only [F]; nlinarith only [rpow_nonneg d0.le β])
  have logD : 1≤log D := (log_exp (1:ℝ)).symm.trans_le (log_le_log (exp_pos _) logSize)
  have logF := log_nonneg F1
  have pay : F*D^β≤exp R := by
    rw [rpow_def_of_pos d0,←exp_log fp,←exp_add]
    apply exp_le_exp.mpr
    change (β+log F)*log D≤R at price
    linarith only [price,mul_le_mul_of_nonneg_left logD logF]
  have jbig : exp (66*R)≤J := by
    dsimp only [J,ShortDescent.angleBins]
    apply le_trans _ (Nat.le_ceil (ShortDescent.angleScale N))
    unfold ShortDescent.angleScale
    apply exp_le_exp.mpr
    have lamSq : 1≤(IntegerInputScales.lam N)^2 := one_le_pow₀ (n := _) lam1
    exact size.trans (le_mul_of_one_le_right (rpow_nonneg d0.le _) lamSq)
  have jp := (exp_pos _).trans_le jbig
  refine ⟨jp,?_⟩
  calc
    _ ≤ exp R/exp (66*R) := (div_le_div_of_nonneg_right (joined.trans pay) jp.le).trans
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) jbig)
    _ = _ := by rw [←exp_sub]; congr 1;ring

theorem weightedClose (N n Q r : ℕ) (S : Finset (ℕ×ℕ)) {d A : ℝ} (d0 : 0≤d) (A0 : 0≤A)
    (Jp : 0<(ShortDescent.angleBins N:ℝ))
    (compare : ∀v∈S,d≤density N n Q r v ∧ density N n Q r v≤2*d)
    (close : ((closePairs N S).card:ℝ)≤A*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ)) :
    (∑vw∈closePairs N S,density N n Q r vw.1*density N n Q r vw.2)≤
      (4*A)/(ShortDescent.angleBins N:ℝ)*(referenceMass N n Q r S)^2 := by
  have lower : (S.card:ℝ)*d≤referenceMass N n Q r S := by
    unfold referenceMass
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun v hv => (compare v hv).1)
  have pow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d0) lower 2
  calc
    _ ≤ ∑ _vw∈closePairs N S,(2*d)*(2*d) := by
      apply sum_le_sum
      intro vw h
      have m := mem_product.mp (mem_filter.mp h).1
      exact mul_le_mul (compare _ m.1).2 (compare _ m.2).2 ((d0.trans (compare _ m.2).1)) (by positivity)
    _ = ((closePairs N S).card:ℝ)*(2*d)*(2*d) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (A*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ))*(2*d)*(2*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right close (by positivity)) (by positivity)
    _ = (4*A)/(ShortDescent.angleBins N:ℝ)*((S.card:ℝ)*d)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pow (by positivity)

theorem proxyDeviation (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (L : ℝ)
    (cap : ∀v∈S,∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤L*density N n Q r v)
    (typical : ∀v∈S,∀a,¬E v a → |pointProxy N n Q r C f v a-density N n Q r v|≤density N n Q r v/64)
    (a : Fin (n+2)→ℤ) : |proxy N n Q r C f S a-referenceMass N n Q r S|≤
      referenceMass N n Q r S/64+(L+1)*exceptionalMass N n Q r S E a := by
  unfold proxy referenceMass exceptionalMass
  rw [←sum_sub_distrib,sum_div,mul_sum,←sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v hv
  by_cases bad : E v a
  · rw [if_pos bad]
    obtain ⟨nz,up⟩ := cap v hv a
    have d0 := densityNonneg N n Q r v
    rw [abs_le]
    constructor <;> linarith only [nz,up,d0]
  · rw [if_neg bad,mul_zero,add_zero]
    exact typical v hv a bad

set_option maxHeartbeats 1400000 in
/-- A full-count second moment from the signed square and the same
density-weighted exception mass. The completed test again charges
zero to a failed field draw. -/
theorem countSecondMoment (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (L : ℝ)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size)
    (cap : ∀v∈S,∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤L*density N n Q r v)
    (typical : ∀v∈S,∀a,¬E v a → |pointProxy N n Q r C f v a-density N n Q r v|≤density N n Q r v/64) :
    let D := referenceMass N n Q r S
    actualMean N n (fun a => (count N n Q r f S a)^2)≤
      5*D^2+(4*(L+1)^2*D)*actualMean N n (exceptionalMass N n Q r S E)+
        2*actualMean N n (fun a => (residual N n Q r C f S a)^2) := by
  intro D
  let A := exceptionalMass N n Q r S E
  let R := residual N n Q r C f S
  let Z := count N n Q r f S
  let U := proxy N n Q r C f S
  have point (a : Fin (n+2)→ℤ) : (Z a)^2≤5*D^2+(4*(L+1)^2*D)*A a+2*(R a)^2 := by
    have a0 : 0≤A a := exceptionalNonneg N n Q r S E a
    have as : A a≤D := by
      change (∑v∈S,if E v a then density N n Q r v else 0)≤∑v∈S,density N n Q r v
      apply sum_le_sum
      intro v _
      split
      · exact le_rfl
      · exact densityNonneg N n Q r v
    have un : 0≤U a := sum_nonneg (fun v hv => (cap v hv a).1)
    have ur := (abs_le.mp (proxyDeviation N n Q r C f S E L cap typical a)).2
    have uTop : U a≤(65/64)*D+(L+1)*A a := by
      change U a-D≤D/64+(L+1)*A a at ur
      linarith only [ur]
    have pU := pow_le_pow_left₀ un uTop 2
    have aSq := mul_le_mul_of_nonneg_right as a0
    have weighted := mul_le_mul_of_nonneg_left aSq (sq_nonneg (L+1))
    have eq : Z a=U a+R a := countDecompose N n Q r C f S a
    rw [eq]
    nlinarith only [pU,weighted,sq_nonneg (D),sq_nonneg (U a-R a),sq_nonneg ((65/64)*D-(L+1)*A a)]
  have bound := meanMono sp jp _ _ point
  rw [meanAdd,meanAdd] at bound
  have aScale : actualMean N n (fun a => (4*(L+1)^2*D)*A a)=(4*(L+1)^2*D)*actualMean N n A := meanScale _ _ _ _ _
  have rScale : actualMean N n (fun a => 2*(R a)^2)=2*actualMean N n (fun a => (R a)^2) := meanScale _ _ _ _ _
  have cst : actualMean N n (fun _ => 5*D^2)≤5*D^2 := by
    change finiteMean _ _ _ _≤_
    rw [show (fun _ : Fin (n+2)→ℤ => 5*D^2)=(fun _ => (5*D^2)*1) by funext;ring,meanScale]
    exact mul_le_of_le_one_right (by positivity) (completionLeOne sp jp)
  change actualMean N n (fun a => (Z a)^2)≤actualMean N n (fun _ => 5*D^2)+
    actualMean N n (fun a => (4*(L+1)^2*D)*A a)+actualMean N n (fun a => 2*(R a)^2) at bound
  rw [aScale,rScale] at bound
  exact bound.trans (add_le_add_left (add_le_add_left cst _) _)

theorem goodSecondMoment (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (L : ℝ)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size)
    (cap : ∀v∈S,∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤L*density N n Q r v)
    (typical : ∀v∈S,∀a,¬E v a → |pointProxy N n Q r C f v a-density N n Q r v|≤density N n Q r v/64) :
    let D := referenceMass N n Q r S
    (4*(L+1)^2*D)*actualMean N n (exceptionalMass N n Q r S E)≤D^2/2 →
    actualMean N n (fun a => (residual N n Q r C f S a)^2)≤D^2/4 →
    actualMean N n (fun a => (count N n Q r f S a)^2)≤6*D^2 := by
  intro D exception square
  have bound := countSecondMoment N n Q r C f S E L sp jp cap typical
  refine bound.trans ?_
  exact (add_le_add (add_le_add_right exception _) (mul_le_mul_of_nonneg_left square (by norm_num))).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
/-- Convert the shared-tape square and the density-weighted one-point
exception estimates into the probability of falling below half the
same field's own mean. Exhaustion is included as a failure of that draw. -/
theorem bothTails (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (L : ℝ) (L0 : 0≤L)
    (big : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (small : n+2≤N.size)
    (cap : ∀v∈S,∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤L*density N n Q r v)
    (typical : ∀v∈S,∀a,¬E v a → |pointProxy N n Q r C f v a-density N n Q r v|≤density N n Q r v/64)
    (dp : 0<referenceMass N n Q r S) :
    let D := referenceMass N n Q r S
    let μ := actualMean N n (count N n Q r f S)
    let M := actualMean N n (fun a => (residual N n Q r C f S a)^2)
    let B := (L+1)*actualMean N n (exceptionalMass N n Q r S E)
    M≤D^2/512 → B≤D/32 →
    (7/8)*D≤μ ∧ μ≤(35/32)*D ∧
      twoSidedProbability (ShortScorePhysicalWidth.sigma N) N.size (n+2) (count N n Q r f S)≤
        2*exp (-((N.size:ℝ)^10))+64*M/D^2+8*B/D := by
  intro D μ M B mSmall bSmall
  let σ := ShortScorePhysicalWidth.sigma N
  let j := N.size
  let d := n+2
  let R := residual N n Q r C f S
  let W := fun a => (L+1)*exceptionalMass N n Q r S E a
  have jp : 0<j := by omega
  have Dp : 0<D := dp
  have W0 (a) : 0≤W a := mul_nonneg (by linarith only [L0]) (exceptionalNonneg N n Q r S E a)
  have WB : finiteMean σ j d W=B := meanScale _ _ _ _ _
  have norm (a) : |proxy N n Q r C f S a-D|≤D/64+W a := proxyDeviation _ _ _ _ _ _ _ E L cap typical a
  have linearBound (a) : |R a|≤D/64+(16/D)*(R a)^2 := by
    apply (mul_le_mul_iff_left₀ Dp).mp
    rw [show (D/64+(16/D)*R a^2)*D=(D^2/64+16*(R a)^2) by field_simp <;> ring]
    have square := sq_nonneg (4*|R a|-D/8)
    rw [←sq_abs (R a)]
    nlinarith only [square]
  have upper (a) : count N n Q r f S a≤(33/32)*D+W a+(16/D)*(R a)^2 := by
    have h := countDecompose N n Q r C f S a
    linarith only [h,(abs_le.mp (norm a)).2,linearBound a,le_abs_self (R a)]
  have mu := meanMono sp jp _ _ upper
  change μ≤finiteMean σ j d (fun a => (33/32)*D+W a+(16/D)*(R a)^2) at mu
  rw [meanAdd,meanAdd,WB] at mu
  have cst : finiteMean σ j d (fun _ => (33/32)*D)≤(33/32)*D := by
    rw [show (fun _ : Fin d→ℤ => (33/32)*D)=(fun _ => ((33/32)*D)*1) by funext;ring,meanScale]
    exact mul_le_of_le_one_right (by linarith only [Dp]) (completionLeOne sp jp)
  have var : finiteMean σ j d (fun a => (16/D)*(R a)^2)=(16/D)*M := meanScale _ _ _ _ _
  rw [var] at mu
  have weighted := mul_le_mul_of_nonneg_left mSmall (div_nonneg (by norm_num : (0:ℝ)≤16) Dp.le)
  have weightedCap : (16/D)*M≤D/32 := weighted.trans_eq (by field_simp <;> ring)
  have muUp : μ≤(35/32)*D := by linarith only [mu,cst,weightedCap,bSmall]
  have lower (a) : (31/32)*D+ -(W a)+(-(16/D))*(R a)^2≤count N n Q r f S a := by
    have h := countDecompose N n Q r C f S a
    linarith only [h,(abs_le.mp (norm a)).1,linearBound a,neg_abs_le (R a)]
  have low := meanMono sp jp _ _ lower
  change finiteMean σ j d (fun a => (31/32)*D+ -(W a)+(-(16/D))*(R a)^2)≤μ at low
  have negW : finiteMean σ j d (fun a => -(W a))= -B := by
    rw [show (fun a => -(W a))=(fun a => (-1)*W a) by funext;ring,meanScale,WB,neg_one_mul]
  have negV : finiteMean σ j d (fun a => (-(16/D))*(R a)^2)=(-(16/D))*M :=
    meanScale σ j d (-(16/D)) (fun a => (R a)^2)
  rw [meanAdd,meanAdd,negW,negV] at low
  have debt := exhaustionBound σ j d big sp small
  have jb : (64:ℝ)≤j := by dsimp only [j]; exact_mod_cast big
  have J : (64:ℝ)≤(j:ℝ)^10 := jb.trans (le_self_pow₀ (by linarith only [jb]) (by decide))
  have e : (64:ℝ)≤exp ((j:ℝ)^10) := by linarith only [J,add_one_le_exp ((j:ℝ)^10)]
  have tiny : 2*exp (-((j:ℝ)^10))≤1/32 := by
    rw [exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [e])
  have complete : (31/32:ℝ)≤finiteMean σ j d (fun _ => 1) := by linarith only [debt,tiny]
  have cstLow : (31/32)*D*(31/32)≤finiteMean σ j d (fun _ => (31/32)*D) := by
    rw [show (fun _ : Fin d→ℤ => (31/32)*D)=(fun _ => ((31/32)*D)*1) by funext;ring,meanScale]
    exact mul_le_mul_of_nonneg_left complete (by linarith only [Dp])
  have muLow : (7/8)*D≤μ := by
    have extra : (-(16/D))*M= -((16/D)*M) := neg_mul _ _
    rw [extra] at low
    linarith only [low,cstLow,weightedCap,bSmall,Dp]
  have μp : 0<μ := by linarith only [muLow,Dp]
  refine ⟨muLow,muUp,?_⟩
  let Fail (a : Fin d→ℤ) := μ/2 < |count N n Q r f S a-μ|
  let BadR (a : Fin d→ℤ) := D^2/64<(R a)^2
  let BadW (a : Fin d→ℤ) := D/8<W a
  have imp (a) (lose : Fail a) : BadR a ∨ BadW a := by
    by_contra hn
    have hR : (R a)^2≤D^2/64 := le_of_not_gt (not_or.mp hn).1
    have hW : W a≤D/8 := le_of_not_gt (not_or.mp hn).2
    have lR : |R a|≤D/8 := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      linarith only [hR,show (D/8)^2=D^2/64 by ring]
    have h := countDecompose N n Q r C f S a
    have good : |count N n Q r f S a-μ|≤μ/2 := by
      rw [abs_le]
      constructor
      · linarith only [h,(abs_le.mp lR).1,(abs_le.mp (norm a)).1,hW,muUp,Dp]
      · linarith only [h,(abs_le.mp lR).2,(abs_le.mp (norm a)).2,hW,muLow,Dp]
    exact not_lt_of_ge good lose
  have dominate (a) : (if Fail a then (1:ℝ) else 0)≤
      (if BadR a then 1 else 0)+(if BadW a then 1 else 0) := by
    by_cases h : Fail a
    · rcases imp a h with hR|hW
      · rw [if_pos h,if_pos hR]
        split <;> norm_num
      · rw [if_pos h,if_pos hW]
        split <;> norm_num
    · rw [if_neg h]
      split <;> split <;> norm_num
  have prob := meanMono sp jp _ _ dominate
  rw [meanAdd] at prob
  change completedProbability σ j d Fail≤completedProbability σ j d BadR+completedProbability σ j d BadW at prob
  have rp := markov sp jp (fun a => (R a)^2) (fun _ => sq_nonneg _)
    (show 0<D^2/64 by positivity)
  have wp := markov sp jp W W0 (show 0<D/8 by positivity)
  change completedProbability σ j d BadR≤M/(D^2/64) at rp
  change completedProbability σ j d BadW≤finiteMean σ j d W/(D/8) at wp
  rw [WB] at wp
  rw [twoSidedOnCompletion _ _ _ _ μp]
  change probabilityWithExhaustion σ j d Fail≤_
  rw [probabilityWithExhaustionEq]
  rw [show M/(D^2/64)=64*M/D^2 by field_simp <;> ring] at rp
  rw [show B/(D/8)=8*B/D by field_simp <;> ring] at wp
  linarith only [prob,rp,wp,debt]

theorem halfMean (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (S : Finset (ℕ×ℕ))
    (E : (ℕ×ℕ)→(Fin (n+2)→ℤ)→Prop) (L : ℝ) (L0 : 0≤L)
    (big : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (small : n+2≤N.size)
    (cap : ∀v∈S,∀a,0≤pointProxy N n Q r C f v a ∧ pointProxy N n Q r C f v a≤L*density N n Q r v)
    (typical : ∀v∈S,∀a,¬E v a → |pointProxy N n Q r C f v a-density N n Q r v|≤density N n Q r v/64)
    (dp : 0<referenceMass N n Q r S) :
    let D := referenceMass N n Q r S
    let μ := actualMean N n (count N n Q r f S)
    let M := actualMean N n (fun a => (residual N n Q r C f S a)^2)
    let B := (L+1)*actualMean N n (exceptionalMass N n Q r S E)
    M≤D^2/512 → B≤D/32 →
    probabilityWithExhaustion (ShortScorePhysicalWidth.sigma N) N.size (n+2) (fun a => count N n Q r f S a<μ/2)
      ≤2*exp (-((N.size:ℝ)^10))+64*M/D^2+8*B/D := by
  intro D μ M B ms bs
  obtain ⟨lo,_,tail⟩ := bothTails N n Q r C f S E L L0 big sp small cap typical dp ms bs
  have mp : 0<μ := by linarith only [lo,dp]
  rw [twoSidedOnCompletion _ _ _ _ mp] at tail
  apply (probabilityWithExhaustionMono sp (by omega) _ _ ?_).trans tail
  intro a h
  have t := neg_abs_le (count N n Q r f S a-μ)
  linarith only [t,h]

set_option maxHeartbeats 2400000 in
/-- At a fixed rational prime and a given admitted environment, the
actual smooth count concentrates on the original bounded field draw.
The hypotheses consume the rational close-pair count, the comparable
point densities, and the positive ordinary joint bound on close pairs. -/
theorem roughCountTails (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C κ A : ℝ)
    (Cp : 0<C) (κp : 0<κ) (A0 : 0≤A) (k : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ (n Q r : ℕ), n+2=mainDegree N →
      (∀ l : ℕ, l.Prime → l≤roughCutoff N → ¬l∣N) →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M →
      ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
      ∃ c e : ℕ→ℤ,
        FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
        (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧ (∀ j,0≤e j ∧ e j≤1) ∧
        let f := fixed n Q r c e
        FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b ∧
        ∀ (P p y : ℕ), p∈sourcePrimes P → p≤roughCutoff N → y≤roughCutoff N →
        let S := ownPoints y M V p Q r
        exp (κ*ShortScoreDenominator.W N)≤(S.card:ℝ) →
        ((closePairs N S).card:ℝ)≤A*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ) →
        (∃ d : ℝ,0<d ∧ ∀ v∈S,d≤density N n Q r v ∧ density N n Q r v≤2*d) →
        (∀ vw∈closePairs N S,
          actualMean N n (fun a => pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a)≤
            jointCap N k*(density N n Q r vw.1*density N n Q r vw.2)) →
        let D := referenceMass N n Q r S
        let μ := actualMean N n (count N n Q r f S)
        (7/8)*D≤μ ∧ μ≤(35/32)*D ∧
        twoSidedProbability (ShortScorePhysicalWidth.sigma N) N.size (n+2) (count N n Q r f S)≤
          exp (-(64*ShortDescent.rate N)) := by
  filter_upwards [roughFar rh grh C Cp,ownScalar rh C Cp,coefficientPrices,diagonalPrice rh κ κp,
    tailPrices C Cp,thinPrices C A A0 k] with N far scalar sizes dia prices thin
  intro n Q r degree rough M V hQ hr b monic binary bd
  with_reducible
    obtain ⟨c,e,anchor,digits,bits,eval,form,far⟩ := far n Q r degree rough hQ hr b monic binary bd
  refine ⟨c,e,anchor,digits,bits,eval,form,?_⟩
  intro P p y hp pS yS S population close comparable joint D μ
  let f := fixed n Q r c e
  let L := proxyCap N C
  let K := jointCap N k
  let R := ShortDescent.rate N
  let E := pointBad N n Q r f
  let ms := actualMean N n (fun a => (residual N n Q r C f S a)^2)
  let bs := (L+1)*actualMean N n (exceptionalMass N n Q r S E)
  obtain ⟨jl,degreeSmall,sp,_,R1,_⟩ := sizes
  obtain ⟨L0,exceptionPrice,sqTiny,exTiny,totalPrice⟩ := prices
  obtain ⟨Jp,paidThin⟩ := thin
  have jp : 0<N.size := by omega
  have nd : n+2≤N.size := by omega
  obtain ⟨d,dp,ratio⟩ := comparable
  with_reducible
    obtain ⟨pos,diagonal⟩ := dia n Q r P p y degree hQ hr hp population
    have farBound := far P p y hp pS yS
    have controls (v : ℕ×ℕ) (hv : v∈S) := scalar n Q r P p y c e degree hQ hr hp anchor digits bits v hv
    have cap (v : ℕ×ℕ) (hv : v∈S) := (controls v hv).2.1
    have typical (v : ℕ×ℕ) (hv : v∈S) := (controls v hv).2.2.1
    have flag (v : ℕ×ℕ) (hv : v∈S) := (controls v hv).2.2.2
  have comp : (∑vw∈closePairs N S,density N n Q r vw.1*density N n Q r vw.2)≤
      (4*A)/(ShortDescent.angleBins N:ℝ)*D^2 := by
    with_reducible exact @weightedClose N n Q r S d A dp.le A0 Jp ratio close
  have k0 : 0≤K := add_nonneg (pow_nonneg (Nat.cast_nonneg N.size) k) zero_le_one
  have nonnegGain : 0≤K+L^2 := add_nonneg k0 (sq_nonneg L)
  have thinBound : (K+L^2)*(∑vw∈closePairs N S,density N n Q r vw.1*density N n Q r vw.2)≤
      D^2*exp (-(65*R)) := calc
    _ ≤ (K+L^2)*((4*A)/(ShortDescent.angleBins N:ℝ)*D^2) := mul_le_mul_of_nonneg_left comp nonnegGain
    _ = (K+L^2)*(4*A)/(ShortDescent.angleBins N:ℝ)*D^2 := by ring
    _ ≤ _ := by rw [mul_comm (D^2)]; exact mul_le_mul_of_nonneg_right paidThin (sq_nonneg _)
  with_reducible
    have square := squareUpper N n Q r C f S sp jp L K (exp (-(76*R))) L0 cap joint farBound
  have farPrice : D^2*exp (-(76*R))≤D^2*exp (-(65*R)) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by change 1≤R at R1; linarith only [R1])) (sq_nonneg _)
  have variance : ms≤D^2*(3*exp (-(65*R))) := by
    change (S.card:ℝ)≤D^2*exp (-(65*R)) at diagonal
    change ms≤(S.card:ℝ)+_+D^2*exp (-(76*R)) at square
    linarith only [square,diagonal,thinBound,farPrice]
  have exceptional := exceptionMassBound N n Q r S E (exp (-(70*R))) sp jp flag
  have exc : bs≤D*exp (-(69*R)) :=
    (mul_le_mul_of_nonneg_left exceptional (by linarith only [L0])).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left exceptionPrice pos.le)
  have smallM : ms≤D^2/512 := variance.trans (by
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left sqTiny (sq_nonneg D))
  have smallB : bs≤D/32 := exc.trans (by
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left exTiny pos.le)
  obtain ⟨lo,hi,bound⟩ := bothTails N n Q r C f S E L L0 jl sp nd cap typical pos smallM smallB
  refine ⟨lo,hi,bound.trans ?_⟩
  have priceM : 64*ms/D^2≤192*exp (-(65*R)) := (div_le_iff₀ (sq_pos_of_pos pos)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left variance (by norm_num : (0:ℝ)≤64)])
  have priceB : 8*bs/D≤8*exp (-(69*R)) := (div_le_iff₀ pos).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left exc (by norm_num : (0:ℝ)≤8)])
  change _+64*ms/D^2+8*bs/D≤_
  exact (add_le_add (add_le_add_right priceM _) priceB).trans totalPrice

set_option maxHeartbeats 2400000 in
/-- The good-fibre two-sided concentration result requires only the
two rational population bounds. The ordinary close-pair estimate and
the comparability of the actual point densities are discharged here. -/
theorem ownFieldCount (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C κ A : ℝ)
    (Cp : 0<C) (κp : 0<κ) (A0 : 0≤A) : ∀ᶠ N : ℕ in atTop,
    ∀ (n Q r : ℕ), n+2=mainDegree N →
      (∀ l : ℕ, l.Prime → l≤roughCutoff N → ¬l∣N) →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M →
      ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
      ∃ c e : ℕ→ℤ,
        FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
        (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧ (∀ j,0≤e j ∧ e j≤1) ∧
        let f := fixed n Q r c e
        FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b ∧
        ∀ (P p y : ℕ), p∈sourcePrimes P → p≤roughCutoff N → y≤roughCutoff N →
        let S := ownPoints y M V p Q r
        exp (κ*ShortScoreDenominator.W N)≤(S.card:ℝ) →
        ((closePairs N S).card:ℝ)≤A*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ) →
        let D := referenceMass N n Q r S
        let μ := actualMean N n (count N n Q r f S)
        (7/8)*D≤μ ∧ μ≤(35/32)*D ∧
        twoSidedProbability (ShortScorePhysicalWidth.sigma N) N.size (n+2) (count N n Q r f S)≤
          exp (-(64*ShortDescent.rate N)) := by
  filter_upwards [roughCountTails rh grh C κ A Cp κp A0 30760,
    FifthSourcePositiveRows.ownDensityNear rh,FifthSourcePositiveRows.ownDyadicPair rh grh,coefficientPrices]
    with N countTails comparable pair sizes
  intro n Q r degree rough M V hQ hr b monic binary bd
  obtain ⟨large,small,_,_,_,_⟩ := sizes
  with_reducible
    obtain ⟨c,e,anchor,digits,bits,eval,form,tail⟩ := countTails n Q r degree rough hQ hr b monic binary bd
    obtain ⟨_,qShort⟩ := samplingPrimeAbove N Q large small hQ
  refine ⟨c,e,anchor,digits,bits,eval,form,?_⟩
  intro P p y hp pS yS S population close
  let f := fixed n Q r c e
  have p0 : (0:ℝ)<S.card := (exp_pos _).trans_le population
  have hNonempty : S.Nonempty := card_pos.mp (Nat.cast_pos.mp p0)
  obtain ⟨v₀,hv₀⟩ := hNonempty
  let d := exp (-(log 2/2))*FifthSourcePositiveRows.boxDensity N 1
  have densityRange (v : ℕ×ℕ) (hv : v∈S) : 0<d ∧ d≤density N n Q r v ∧ density N n Q r v≤2*d := by
    with_reducible
      simpa only [density,d] using comparable n P p Q r y degree hQ hr hp v hv
  with_reducible
    have dPos : 0<d := (densityRange v₀ hv₀).1
    have range (v : ℕ×ℕ) (hv : v∈S) := (densityRange v hv).2
  have anchor' : FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N := by
    rw [←degree]; exact anchor
  have digits' (j : ℕ) (jp : 0<j) (jd : j≤mainDegree N) : |(c j:ℝ)|≤(Q:ℝ)/2 := digits j jp (degree ▸ jd)
  have unit (v : ℕ×ℕ) (hv : v∈S) : IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
    with_reducible
      exact @ownBaseUnit n y M V P p Q r N (roughCutoff N) f hp hQ hr pS yS qShort rough eval
        (form.symm ▸ binary) (form.symm ▸ monic) (form.symm ▸ bd) v hv
  have joint (vw : (ℕ×ℕ)×(ℕ×ℕ)) (h : vw∈closePairs N S) :
      actualMean N n (fun a => pointCount N n Q r f vw.1 a*pointCount N n Q r f vw.2 a)≤
        jointCap N 30760*(density N n Q r vw.1*density N n Q r vw.2) := by
    unfold closePairs at h
    with_reducible
      obtain ⟨both,ne,_⟩ := mem_filter.mp h
      obtain ⟨hv,hw⟩ := mem_product.mp both
      have bound := pair n P p Q r y c e degree hQ hr hp anchor' digits' bits vw.1 vw.2 hv hw
        (unit vw.1 hv) (unit vw.2 hw) ne
      simpa only [actualMean,finiteMean,pointCount,fieldValue,FifthRetainedPair.ordinary,jointCap,density,mul_assoc] using bound
  with_reducible
    exact tail P p y hp pS yS population close ⟨d,dPos,range⟩ joint

private theorem originalAdd (M : ℕ) (f g : ℕ→ℕ→ℝ) :
    originalMean M (fun Q r => f Q r+g Q r)=originalMean M f+originalMean M g := by
  simp only [originalMean,sum_add_distrib,add_div]

private theorem originalConst (M : ℕ) (env : 0<envSize M) (c : ℝ) :
    originalMean M (fun _ _ => c)=c := by
  unfold originalMean envSize at *
  simp only [sum_const,nsmul_eq_mul,Nat.cast_mul]
  have nz : ((fieldPrimes M).card:ℝ)*((offsets M).card:ℝ)≠0 := by exact_mod_cast env.ne'
  rw [←mul_assoc, mul_div_cancel_left₀ _ nz]

set_option maxHeartbeats 1400000 in
/-- The actual global mean is bounded below by the deterministic
box reference times the mass of admitted rational environments. -/
theorem globalMeanLower (N n M V p y : ℕ) (m d : ℝ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Good : ℕ→ℕ→Prop) (env : 0<envSize M) (mp : 0<m) (dp : 0<d)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size)
    (densityLow : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ownPoints y M V p Q r,d≤density N n Q r v)
    (goodCard : ∀Q∈fieldPrimes M,∀r∈offsets M,Good Q r → m/2≤((ownPoints y M V p Q r).card:ℝ))
    (goodMean : ∀Q∈fieldPrimes M,∀r∈offsets M,Good Q r →
      (7/8)*referenceMass N n Q r (ownPoints y M V p Q r)≤
        actualMean N n (count N n Q r (f Q r) (ownPoints y M V p Q r))) :
    let badProbability := originalMean M (fun Q r => if Good Q r then 0 else 1)
    let μ := originalMean M (fun Q r => actualMean N n (count N n Q r (f Q r) (ownPoints y M V p Q r)))
    (7/16)*(m*d)*(1-badProbability)≤μ ∧
      (badProbability≤1/4 → (m*d)/4≤μ) := by
  intro badProbability μ
  let c := (7/16)*(m*d)
  let accepted := fun Q r => if Good Q r then c else 0
  let missing := fun Q r => if Good Q r then (0:ℝ) else 1
  let full := fun Q r => actualMean N n (count N n Q r (f Q r) (ownPoints y M V p Q r))
  have point (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) : accepted Q r≤full Q r := by
    let S := ownPoints y M V p Q r
    by_cases good : Good Q r
    · have ref : (S.card:ℝ)*d≤referenceMass N n Q r S := by
        unfold referenceMass
        rw [←nsmul_eq_mul,←sum_const]
        exact sum_le_sum (densityLow Q hQ r hr)
      have enough := (mul_le_mul_of_nonneg_right (goodCard Q hQ r hr good) dp.le).trans ref
      change accepted Q r≤_
      rw [show accepted Q r=c by exact if_pos good]
      have pay := mul_le_mul_of_nonneg_left enough (by norm_num : (0:ℝ)≤7/8)
      have cLow : c≤(7/8)*referenceMass N n Q r S := by dsimp only [c]; nlinarith only [pay]
      exact cLow.trans (goodMean Q hQ r hr good)
    · rw [show accepted Q r=0 by exact if_neg good]
      have count0 (a : Fin (n+2)→ℤ) : 0≤count N n Q r (f Q r) S a :=
        sum_nonneg (fun v _ => pointCountNonneg N n Q r (f Q r) v a)
      have p := meanMono sp jp _ _ count0
      rwa [meanZero] at p
  have slice := originalMono M _ _ point
  have eq : (fun Q r => accepted Q r+c*missing Q r)=(fun _ _ => c) := by
    funext Q r
    by_cases g : Good Q r <;> simp [accepted,missing,g]
  have value := congrArg (originalMean M) eq
  rw [originalAdd,originalScale,originalConst M env] at value
  change originalMean M accepted+c*badProbability=c at value
  change originalMean M accepted≤μ at slice
  have mass : c*(1-badProbability)≤μ := by nlinarith only [value,slice]
  refine ⟨mass,?_⟩
  intro rare
  have pos : 0<m*d := mul_pos mp dp
  have factor := mul_le_mul_of_nonneg_left (show (3/4:ℝ)≤1-badProbability by linarith only [rare])
    (show 0≤c by dsimp only [c];positivity)
  dsimp only [c] at factor mass
  nlinarith only [factor,mass,pos]

theorem actualMeanNormalization {μ m d T B : ℝ} (mp : 0<m) (dp : 0<d) (B0 : 0≤B)
    (lower : (m*d)/4≤μ) (bound : T/(m*d)^2≤B) : T/μ^2≤16*B := by
  have ref := mul_pos mp dp
  have μp : 0<μ := by linarith only [ref,lower]
  have h := (div_le_iff₀ (sq_pos_of_pos ref)).mp bound
  have sq := pow_le_pow_left₀ (div_nonneg ref.le (by norm_num : (0:ℝ)≤4)) lower 2
  have line := mul_le_mul_of_nonneg_left sq (show 0≤16*B by positivity)
  exact (div_le_iff₀ (sq_pos_of_pos μp)).mpr (by nlinarith only [h,line])

set_option maxHeartbeats 1800000 in
/-- The ordinary second moment over the original rational and field
draws, with one denominator for the fixed rational prime. Rational-bad
fields enter through their actual squared population mass. -/
theorem globalSecondMoment (N n M V p y : ℕ) (m d K ε : ℝ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Good : ℕ→ℕ→Prop) (env : 0<envSize M)
    (mp : 0<m) (dp : 0<d) (K0 : 0≤K)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size)
    (densityCap : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ownPoints y M V p Q r,density N n Q r v≤2*d)
    (joint : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ownPoints y M V p Q r,∀w∈ownPoints y M V p Q r,v≠w →
      actualMean N n (fun a => pointCount N n Q r (f Q r) v a*pointCount N n Q r (f Q r) w a)≤
        K*(density N n Q r v*density N n Q r w))
    (goodCard : ∀Q∈fieldPrimes M,∀r∈offsets M,Good Q r → ((ownPoints y M V p Q r).card:ℝ)≤(5/2)*m)
    (goodMoment : ∀Q∈fieldPrimes M,∀r∈offsets M,Good Q r →
      actualMean N n (fun a => (count N n Q r (f Q r) (ownPoints y M V p Q r) a)^2)≤
        6*(referenceMass N n Q r (ownPoints y M V p Q r))^2)
    (badMoment : originalMean M (fun Q r => if Good Q r then 0 else ((ownPoints y M V p Q r).card:ℝ)^2)≤ε*m^2) :
    originalMean M (fun Q r => actualMean N n (fun a => (count N n Q r (f Q r) (ownPoints y M V p Q r) a)^2))
      /(m*d)^2≤150+((1+4*K*d^2)/d^2)*ε := by
  let S := fun Q r => ownPoints y M V p Q r
  let bad := fun Q r => if Good Q r then 0 else ((S Q r).card:ℝ)^2
  let full := fun Q r => actualMean N n (fun a => (count N n Q r (f Q r) (S Q r) a)^2)
  have H (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) :
      full Q r≤150*(m*d)^2+(1+4*K*d^2)*bad Q r := by
    let T := S Q r
    by_cases good : Good Q r
    · have base := goodMoment Q hQ r hr good
      have dn : 0≤referenceMass N n Q r T := sum_nonneg (fun v _ => densityNonneg N n Q r v)
      have ref : referenceMass N n Q r T≤(2*d)*(T.card:ℝ) := calc
        _ ≤ ∑_v∈T,(2*d) := sum_le_sum (densityCap Q hQ r hr)
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
      have upper := ref.trans (mul_le_mul_of_nonneg_left (goodCard Q hQ r hr good) (by positivity))
      have power := pow_le_pow_left₀ dn upper 2
      change full Q r≤6*(referenceMass N n Q r T)^2 at base
      simp only [bad,if_pos good,mul_zero,add_zero]
      nlinarith only [base,power]
    · have p := ordinarySquareBound N n Q r (f Q r) T sp jp K d K0 dp.le (densityCap Q hQ r hr) (joint Q hQ r hr)
      have cardSq : (T.card:ℝ)≤(T.card:ℝ)^2 := by
        by_cases em : T=∅
        · simp [em]
        · have pos : (1:ℝ)≤T.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr em)
          exact le_self_pow₀ pos (by decide)
      change full Q r≤(T.card:ℝ)+_ at p
      simp only [bad,if_neg good]
      change full Q r≤150*(m*d)^2+(1+4*K*d^2)*((T.card:ℝ)^2)
      nlinarith only [p,cardSq,sq_nonneg (m*d)]
  have a := originalMono M _ _ H
  rw [originalAdd,originalConst M env,originalScale] at a
  have b := mul_le_mul_of_nonneg_left badMoment (show 0≤1+4*K*d^2 by positivity)
  change originalMean M full/(m*d)^2≤_
  apply (div_le_iff₀ (sq_pos_of_pos (mul_pos mp dp))).mpr
  have eq : (150+((1+4*K*d^2)/d^2)*ε)*(m*d)^2=150*(m*d)^2+(1+4*K*d^2)*(ε*m^2) := by
    field_simp [dp.ne']
  rw [eq]
  linarith only [a,b]

set_option maxHeartbeats 1800000 in
/-- The positive average of the signed square on the original rational
law, including environments that fail the rational grid test. -/
theorem averagedSquare (N n M V p y : ℕ) (C L K ε d : ℝ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (L0 : 0≤L) (K0 : 0≤K) (ε0 : 0≤ε) (d0 : 0≤d)
    (cap : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ownPoints y M V p Q r,∀a,
      0≤pointProxy N n Q r C (f Q r) v a ∧ pointProxy N n Q r C (f Q r) v a≤L*density N n Q r v)
    (densityCap : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ownPoints y M V p Q r,density N n Q r v≤2*d)
    (joint : ∀Q∈fieldPrimes M,∀r∈offsets M,∀vw∈closePairs N (ownPoints y M V p Q r),
      actualMean N n (fun a => pointCount N n Q r (f Q r) vw.1 a*pointCount N n Q r (f Q r) vw.2 a)≤
        K*(density N n Q r vw.1*density N n Q r vw.2))
    (far : ∀Q∈fieldPrimes M,∀r∈offsets M,
      |pairContribution N n Q r C (f Q r) (farPairs N (ownPoints y M V p Q r))|≤
        (referenceMass N n Q r (ownPoints y M V p Q r))^2*ε) :
    let S := fun Q r => ownPoints y M V p Q r
    let m := fun Q r => ((S Q r).card:ℝ)
    let close := fun Q r => ((closePairs N (S Q r)).card:ℝ)
    originalMean M (fun Q r => actualMean N n (fun a => (residual N n Q r C (f Q r) (S Q r) a)^2))≤
      originalMean M m+(4*d^2*(K+L^2))*originalMean M close+
        (4*d^2*ε)*originalMean M (fun Q r => (m Q r)^2) := by
  intro S m close
  have localBound (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) :
      actualMean N n (fun a => (residual N n Q r C (f Q r) (S Q r) a)^2)≤
        m Q r+(4*d^2*(K+L^2))*close Q r+(4*d^2*ε)*(m Q r)^2 := by
    let T := S Q r
    have near : ∑vw∈closePairs N T,density N n Q r vw.1*density N n Q r vw.2≤(4*d^2)*close Q r := calc
      _ ≤ ∑ _vw∈closePairs N T,(2*d)*(2*d) := by
        apply sum_le_sum
        intro vw hv
        have both := mem_product.mp (mem_filter.mp hv).1
        exact mul_le_mul (densityCap Q hQ r hr _ both.1) (densityCap Q hQ r hr _ both.2)
          (densityNonneg N n Q r _) (by positivity)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; dsimp only [close,T]; ring
    have total0 : 0≤referenceMass N n Q r T := sum_nonneg (fun v _ => densityNonneg N n Q r v)
    have scale : referenceMass N n Q r T≤2*d*m Q r := calc
      _ ≤ ∑ _v∈T,2*d := sum_le_sum (densityCap Q hQ r hr)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; dsimp only [m,T]; ring
    have farDensity := pow_le_pow_left₀ total0 scale 2
    have sq := squareUpper N n Q r C (f Q r) T sp jp L K ε L0 (cap Q hQ r hr) (joint Q hQ r hr) (far Q hQ r hr)
    have paidNear := mul_le_mul_of_nonneg_left near (add_nonneg K0 (sq_nonneg L))
    have paidFar := mul_le_mul_of_nonneg_right farDensity ε0
    change actualMean N n (fun a => (residual N n Q r C (f Q r) (S Q r) a)^2)≤_ at sq
    change _≤m Q r+_+_ at sq
    nlinarith only [sq,paidNear,paidFar]
  have a := originalMono M _ _ localBound
  rwa [originalAdd,originalAdd,originalScale,originalScale] at a

end FifthOwnFieldCount
#print axioms FifthOwnFieldCount.meanMono
#print axioms FifthOwnFieldCount.signedSquare
#print axioms FifthOwnFieldCount.squareTransfer
#print axioms FifthOwnFieldCount.squareDecompose
#print axioms FifthOwnFieldCount.roughFar
#print axioms FifthOwnFieldCount.squareUpper
#print axioms FifthOwnFieldCount.halfMean
#print axioms FifthOwnFieldCount.bothTails
#print axioms FifthOwnFieldCount.roughCountTails
#print axioms FifthOwnFieldCount.ownFieldCount
#print axioms FifthOwnFieldCount.averagedSquare
#print axioms FifthOwnFieldCount.countSecondMoment
#print axioms FifthOwnFieldCount.goodSecondMoment
#print axioms FifthOwnFieldCount.globalSecondMoment
#print axioms FifthOwnFieldCount.globalMeanLower
#print axioms FifthOwnFieldCount.actualMeanNormalization
