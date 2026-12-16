module

public import LinearCoefficientFibre

@[expose] public section

/-! Astra 6.2. For one primitive point the actual homogeneous integer
evaluation covers all integers and the remaining real displacement is
its one-dimensional normal projection. -/
noncomputable section
namespace ScalarCoefficientPlane
open Finset LinearCoefficientFibre CoefficientFibres EvaluationPlane EvaluationKernel KernelSmoothing
open scoped BigOperators RealInnerProductSpace Classical Polynomial

theorem residualNorm (n : ℕ) (a b : ℤ) (hb : b≠0) (x : Space (n+1)) :
    let l := row (n+1) ((a:ℝ)/b)
    let B := columns n (realLine a b)
    ‖residual B x‖=|⟪l,x⟫|/‖l‖ := by
  intro l B
  let t := (a:ℝ)/b
  let y := residual B x
  have br : (b:ℝ)≠0 := Int.cast_ne_zero.mpr hb
  have recur (i : Fin n) : y i.succ=t*y i.castSucc := by
    have h := residual_orthogonal B x i
    change ⟪columns n (realLine a b) i,y⟫=0 at h
    rw [entries,inner_add_left,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left] at h
    simp only [starRingEnd_apply,star_trivial] at h
    dsimp only [t];field_simp [br];linarith only [h]
  have co (i : Fin (n+1)) : y i=y 0*t^(i:ℕ) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => rw [recur,ih];change t*(y 0*t^(i:ℕ))=y 0*t^((i:ℕ)+1);rw [pow_succ];ring
  have yrow : y=y 0 • l := by ext i;exact co i
  have orth (i : Fin n) : ⟪B i,l⟫=0 := by
    change ⟪columns n (realLine a b) i,l⟫=0
    rw [entries,inner_add_left,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left]
    change -(a:ℝ)*t^(i:ℕ)+(b:ℝ)*t^((i:ℕ)+1)=0
    rw [pow_succ];dsimp only [t];field_simp [br] <;> ring
  obtain ⟨z,span⟩ := residual_in_span B x
  have ip : ⟪l,x⟫=y 0*‖l‖^2 := by
    calc
      _ = ⟪x,l⟫ := real_inner_comm _ _
      _ = ⟪y,l⟫ := by conv_lhs => rw [span,inner_add_left,sum_inner];simp only [real_inner_smul_left,orth,mul_zero,sum_const_zero,add_zero]
      _ = _ := by conv_lhs => rw [yrow,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have lz : l≠0 := by
    intro zero;have h := congrArg (fun z : Space (n+1) => z 0) zero
    change t^0=(0:ℝ) at h;norm_num at h
  change ‖y‖=_
  conv_lhs => rw [yrow,norm_smul,Real.norm_eq_abs]
  rw [ip,abs_mul,show |‖l‖^2|=‖l‖^2 from abs_of_nonneg (sq_nonneg _)]
  field_simp [norm_ne_zero_iff.mpr lz] <;> ring

def target (n : ℕ) (a b : ℤ) (c : Fin (n+2)→ℤ) := homogeneous c a b

theorem targetRational {n : ℕ} (a b : ℤ) (hb : b≠0) (c : Fin (n+2)→ℤ) :
    (target n a b c:ℚ)=(b:ℚ)^(n+1)*atPoint a b (pack c) := by
  have h := physicalLinear c a b hb
  rw [BinaryCoefficientLaw.physical] at h
  exact_mod_cast h

theorem targetOnto (n : ℕ) (a b u v : ℤ) (hb : b≠0) (prim : u*a+v*b=1) :
    Function.Surjective (target n a b) := by
  intro j
  let f := PairGeometry.scale j (PairGeometry.powerLinear u v (n+1))
  let c (i : Fin (n+2)) := (polynomial f).coeff i
  have deg := (Polynomial.degree_le_of_natDegree_le (degreePolynomial f)).trans_lt
    (show ((n+1:ℕ):WithBot ℕ)<(n+2:ℕ) by exact_mod_cast (show n+1<n+2 by omega))
  have packed : pack c=polynomial f := packPolynomial _ _ deg
  have value : PairGeometry.value f a b=j := by dsimp only [f];rw [PairGeometry.scaleValue,PairGeometry.powerValue,prim,one_pow,mul_one]
  refine ⟨c,?_⟩
  have got := targetRational a b hb c
  rw [packed,←homogeneousEvaluation f a b hb,value] at got
  exact_mod_cast got

def lineWeight (n : ℕ) (a b : ℤ) (σ : ℝ) (j : ℤ) :=
  let l := row (n+2) ((a:ℝ)/b)
  let B := columns (n+1) (realLine a b)
  scaleProduct σ B*GaussianFibres.gaussian (σ*((b:ℝ)^(n+1)*‖l‖)) j

theorem actualBounds (n : ℕ) (a b u v : ℤ) (bp : 0<b) (prim : u*a+v*b=1) {σ : ℝ} (sp : 0<σ) :
    let e := GaussianFibres.thetaError (σ/Real.sqrt ((a:ℝ)^2+(b:ℝ)^2))
    let t := target n a b
    e<1 → ∀j:ℤ,(1-e)^(n+1)*lineWeight n a b σ j≤CoefficientLaw.mass (CoefficientLaw.raw σ) t j ∧
      CoefficientLaw.mass (CoefficientLaw.raw σ) t j≤(1+e)^(n+1)*lineWeight n a b σ j := by
  intro e t fine j
  obtain ⟨c,hc⟩ := targetOnto n a b u v bp.ne' prim j
  let F (c : Fin (n+2)→ℤ) := atPoint a b (pack c)
  have same (d : Fin (n+2)→ℤ) : t d=j ↔ F d=F c := by
    rw [←hc]
    have both : ((t d:ℚ)=(t c:ℚ)) ↔ t d=t c := Int.cast_inj
    rw [←both,targetRational a b bp.ne',targetRational a b bp.ne',mul_right_inj' (pow_ne_zero _ (Int.cast_ne_zero.mpr bp.ne'))]
  let ev : {d // t d=j} ≃ {d // F d=F c} := Equiv.subtypeEquivRight same
  have massEq := ev.tsum_eq (fun d : {d // F d=F c} => CoefficientLaw.raw σ d.val)
  change CoefficientLaw.mass (CoefficientLaw.raw σ) t j=CoefficientLaw.mass (CoefficientLaw.raw σ) F (F c) at massEq
  rw [massEq]
  have h := rawBounds a b u v bp.ne' prim c sp fine
  let l := row (n+2) ((a:ℝ)/b)
  let B := columns (n+1) (realLine a b)
  have norm : ‖residual B (coefficientVector c)‖ = |⟪l,coefficientVector c⟫| / ‖l‖ :=
    residualNorm (n+1) a b bp.ne' (coefficientVector c)
  have tv := physicalLinear c a b bp.ne'
  change (t c:ℝ)=(b:ℝ)^(n+1)*⟪l,coefficientVector c⟫ at tv
  have fitted : GaussianFibres.gaussian σ ‖residual B (coefficientVector c)‖=
      GaussianFibres.gaussian (σ*((b:ℝ)^(n+1)*‖l‖)) j := by
    have targetValue : (j:ℝ) = (b:ℝ)^(n+1)*⟪l,coefficientVector c⟫ :=
      (congrArg (fun k : ℤ => (k:ℝ)) hc.symm).trans tv
    rw [norm,GaussianFibres.gaussian,GaussianFibres.gaussian,targetValue]
    congr 2
    rw [div_pow,div_pow,div_pow,sq_abs]
    have b0 : (b:ℝ)≠0 := Int.cast_ne_zero.mpr bp.ne'
    have l0 : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr (rowNonzero n ((a:ℝ)/b))
    field_simp [b0,l0,sp.ne'] <;> ring
  change (1-e)^(n+1)*(scaleProduct σ B*GaussianFibres.gaussian σ ‖residual B (coefficientVector c)‖)≤_ ∧
    _≤(1+e)^(n+1)*(scaleProduct σ B*GaussianFibres.gaussian σ ‖residual B (coefficientVector c)‖) at h
  rw [fitted] at h
  exact h

end ScalarCoefficientPlane
#print axioms ScalarCoefficientPlane.actualBounds
