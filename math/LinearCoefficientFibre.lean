module

public import BinaryCoefficientLaw

@[expose] public section

/-! Astra 6.2. Exact parametrization and Gaussian mass bounds for one
evaluation of the integer coefficient polynomial at a primitive point. -/
noncomputable section
namespace LinearCoefficientFibre
open Polynomial CoefficientFibres EvaluationKernel
open scoped Polynomial BigOperators RealInnerProductSpace Classical

theorem productDegree {R : Type*} [Semiring R] {n : ℕ} (f g : R[X])
    (hf : f.natDegree ≤ 1) (hg : g.degree < n) : (f*g).degree < (n+1:ℕ) := by
  calc
    (f*g).degree ≤ f.degree + g.degree := degree_mul_le _ _
    _ ≤ (1:ℕ) + g.degree := add_le_add_left (degree_le_of_natDegree_le hf) _
    _ < (n+1:ℕ) := by
      have t := WithBot.add_lt_add_left (show (1:WithBot ℕ) ≠ ⊥ by decide) hg
      simpa [Nat.cast_add,add_comm] using t

def columns (n : ℕ) (f : ℝ[X]) (i : Fin n) : Space (n+1) :=
  coefficients (n+1) (f * X^(i:ℕ))

theorem linearSum (n : ℕ) (f : ℝ[X]) (c : Fin n → ℝ) :
    ∑ j, c j • columns n f j = coefficients (n+1) (f * pack c) := by
  simp only [pack,Finset.mul_sum,map_sum,columns, ← map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  ring

theorem linearIndependentColumns (n : ℕ) (f : ℝ[X]) (hf : f ≠ 0) (hd : f.natDegree ≤ 1) :
    LinearIndependent ℝ (columns n f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hz j
  rw [linearSum] at hz
  have hh : f * pack c = 0 := by
    apply coefficients_injective (k := n+1) _ _ _ (by rw [degree_zero]; exact WithBot.bot_lt_coe _) (by simpa using hz)
    calc
      (f*pack c).degree ≤ f.degree + (pack c).degree := degree_mul_le _ _
      _ ≤ (1:ℕ) + (pack c).degree := add_le_add_left (degree_le_of_natDegree_le hd) _
      _ < (n+1:ℕ) := by
        have ht := WithBot.add_lt_add_left (show (1:WithBot ℕ) ≠ ⊥ by decide) (packDegree c)
        simpa [Nat.cast_add,add_comm] using ht
  have hp := (mul_eq_zero.mp hh).resolve_left hf
  rw [← packCoeff c j,hp,coeff_zero]

def param {n : ℕ} (f : ℤ[X]) (c0 : Fin (n+1) → ℤ) (z : Fin n → ℤ) : Fin (n+1) → ℤ :=
  fun i => (pack c0 + f*pack z).coeff i

theorem paramPoly {n : ℕ} (f : ℤ[X]) (c0 : Fin (n+1) → ℤ) (z : Fin n → ℤ) (hd : f.natDegree ≤ 1) :
    pack (param f c0 z) = pack c0 + f * pack z :=
  packPolynomial _ _ ((degree_add_le _ _).trans_lt (max_lt (packDegree _) (productDegree _ _ hd (packDegree _))))

theorem parametrization {n : ℕ} (a b u v : ℤ) (hb : b≠0) (prim : u*a+v*b=1)
    (c0 c : Fin (n+1)→ℤ) :
    EvaluationKernel.atPoint a b (pack c)=EvaluationKernel.atPoint a b (pack c0) ↔
      ∃! z : Fin n→ℤ,param (EvaluationKernel.line a b) c0 z=c := by
  let f := EvaluationKernel.line a b
  have df : f.natDegree=1 := EvaluationKernel.degreeLine a b hb
  have nz : f≠0 := EvaluationKernel.lineNonzero a b hb
  have hdiff : EvaluationKernel.atPoint a b (pack c)=EvaluationKernel.atPoint a b (pack c0) ↔ f∣pack c-pack c0 := by
    rw [EvaluationKernel.lineDivides a b u v hb prim]
    simp only [EvaluationKernel.atPoint,eval₂_sub,sub_eq_zero]
  rw [hdiff]
  constructor
  · rintro ⟨g,hg⟩
    have gd : g.degree < n := by
      have small := (degree_sub_le (pack c) (pack c0)).trans_lt (max_lt (packDegree _) (packDegree _))
      rw [hg] at small
      by_cases z : g=0
      · rw [z,degree_zero]; exact WithBot.bot_lt_coe _
      rw [degree_eq_natDegree (mul_ne_zero nz z),natDegree_mul nz z,df,Nat.cast_lt] at small
      rw [degree_eq_natDegree z,Nat.cast_lt]
      omega
    let z : Fin n → ℤ := fun j => g.coeff j
    have gz : pack z = g := packPolynomial _ _ gd
    refine ⟨z,?_,?_⟩
    · funext j
      have e : pack c0 + f*pack z = pack c := by rw [gz,← hg]; abel
      exact (congrArg (fun t : ℤ[X] => t.coeff j) e).trans (packCoeff c j)
    · intro z' hz'
      have hh := congrArg pack hz'
      rw [paramPoly _ _ _ df.le] at hh
      have ke : f*pack z'=f*g := by rw [← hg,← hh]; abel
      have hq := mul_left_cancel₀ nz ke
      funext j
      exact (packCoeff _ j).symm.trans (congrArg (fun t : ℤ[X] => t.coeff j) hq)
  · rintro ⟨z,hz,_⟩
    use pack z
    rw [← hz,paramPoly _ _ _ df.le]
    abel


theorem paramVector {n : ℕ} (f : ℤ[X]) (df : f.natDegree ≤ 1) (c0 : Fin (n+1) → ℤ) (t : KernelSmoothing.Coords n) :
    coefficientVector (param f c0 (tupleEquiv n t)) =
      coefficientVector c0 + KernelSmoothing.vector (columns n (f.map (Int.castRingHom ℝ))) t := by
  rw [coefficientVector,paramPoly _ _ _ df,Polynomial.map_add,Polynomial.map_mul,map_pack,
    map_add,vector_sum,linearSum]
  simp only [coefficientVector,map_pack,Int.coe_castRingHom]
  rfl

def parametrizes {n : ℕ} (a b u v : ℤ) (hb : b≠0) (prim : u*a+v*b=1) (c0 : Fin (n+1)→ℤ) :
    (Fin n→ℤ) ≃ {c : Fin (n+1)→ℤ // EvaluationKernel.atPoint a b (pack c)=EvaluationKernel.atPoint a b (pack c0)} := by
  let f := EvaluationKernel.line a b
  have df := (EvaluationKernel.degreeLine a b hb).le
  have nz := EvaluationKernel.lineNonzero a b hb
  have test := parametrization a b u v hb prim c0
  have inj : Function.Injective (param f c0) := by
    intro z w h
    have eq := congrArg pack h
    rw [paramPoly _ _ _ df,paramPoly _ _ _ df] at eq
    have mult := mul_left_cancel₀ nz (add_left_cancel eq)
    funext j;simpa only [packCoeff] using congrArg (fun t : ℤ[X] => t.coeff j) mult
  let forward (z : Fin n→ℤ) := (⟨param f c0 z,(test _).mpr ⟨z,rfl,fun _ h => inj h⟩⟩ :
    {c : Fin (n+1)→ℤ // EvaluationKernel.atPoint a b (pack c)=EvaluationKernel.atPoint a b (pack c0)})
  apply Equiv.ofBijective forward
  refine ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
  rintro ⟨c,hc⟩
  obtain ⟨z,hz,_⟩ := (test c).mp hc
  exact ⟨z,Subtype.ext hz⟩

def realLine (a b : ℤ) := (EvaluationKernel.line a b).map (Int.castRingHom ℝ)

theorem entries (n : ℕ) (a b : ℤ) (i : Fin n) :
    columns n (realLine a b) i=EuclideanSpace.single i.castSucc (-(a:ℝ))+EuclideanSpace.single i.succ (b:ℝ) := by
  have h (j : Fin (n+1)) (v : ℝ) : coefficients (n+1) (monomial (j:ℕ) v)=EuclideanSpace.single j v := by
    ext k;rw [coefficients_apply,coeff_monomial,Finsupp.single_apply,PiLp.single_apply]
    have eq : (j:ℕ)=(k:ℕ) ↔ k=j := Fin.ext_iff.symm.trans eq_comm
    simp only [eq]
  have poly : realLine a b*X^(i:ℕ)=monomial (i.castSucc:ℕ) (-(a:ℝ))+monomial (i.succ:ℕ) (b:ℝ) := by
    change realLine a b*X^(i:ℕ)=monomial (i:ℕ) (-(a:ℝ))+monomial ((i:ℕ)+1) (b:ℝ)
    simp only [realLine,EvaluationKernel.line,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,
      Int.coe_castRingHom,←C_mul_X_pow_eq_monomial,map_neg,pow_succ];ring
  rw [columns,poly,map_add,h,h]

theorem normColumns (n : ℕ) (a b : ℤ) (i : Fin n) :
    ‖columns n (realLine a b) i‖^2=(a:ℝ)^2+(b:ℝ)^2 := by
  rw [entries,norm_add_sq_real]
  have ne : i.castSucc≠i.succ := fun h => by have z := congrArg Fin.val h;simp at z
  simp only [EuclideanSpace.inner_single_left,PiLp.single_apply,if_neg ne,
    PiLp.norm_single,Real.norm_eq_abs,sq_abs,neg_sq,mul_zero,add_zero,zero_add]

theorem rawBounds {n : ℕ} (a b u v : ℤ) (hb : b≠0) (prim : u*a+v*b=1) (c0 : Fin (n+1)→ℤ)
    {s : ℝ} (sp : 0<s) :
    let W := Real.sqrt ((a:ℝ)^2+(b:ℝ)^2)
    let e := GaussianFibres.thetaError (s/W)
    let basis := columns n (realLine a b)
    let F := fun c : Fin (n+1)→ℤ => EvaluationKernel.atPoint a b (pack c)
    let A := KernelSmoothing.scaleProduct s basis*GaussianFibres.gaussian s ‖KernelSmoothing.residual basis (coefficientVector c0)‖
    e<1 → (1-e)^n*A≤CoefficientLaw.mass (CoefficientLaw.raw s) F (F c0) ∧
      CoefficientLaw.mass (CoefficientLaw.raw s) F (F c0)≤(1+e)^n*A := by
  intro W e basis F A fine
  have wp : 0<W := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hb)))
  have sz (j : Fin n) : ‖basis j‖≤W := (Real.le_sqrt (norm_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).mpr (normColumns n a b j).le
  have nz : realLine a b≠0 := (Polynomial.map_ne_zero_iff (f:=Int.castRingHom ℝ) Int.cast_injective).mpr
    (EvaluationKernel.lineNonzero a b hb)
  have deg : (realLine a b).natDegree≤1 := (natDegree_map_le (f := Int.castRingHom ℝ) (p := EvaluationKernel.line a b)).trans (EvaluationKernel.degreeLine a b hb).le
  have hg := KernelSmoothing.shiftedLattice basis (linearIndependentColumns _ _ nz deg) wp sp sz fine (coefficientVector c0)
  let eqv := (tupleEquiv n).trans (parametrizes a b u v hb prim c0)
  let μ := fun c : {c // F c=F c0} => CoefficientLaw.raw s c.val
  have mt (t : KernelSmoothing.Coords n) : μ (eqv t)=KernelSmoothing.mass s basis (coefficientVector c0) t := by
    change GaussianFibres.gaussian s ‖coefficientVector (param (EvaluationKernel.line a b) c0 (tupleEquiv n t))‖=_
    rw [paramVector _ (EvaluationKernel.degreeLine a b hb).le];rfl
  have total := eqv.tsum_eq μ
  simp_rw [mt] at total
  change (1-e)^n*A≤∑'c,μ c ∧ (∑'c,μ c)≤(1+e)^n*A
  rw [←total]
  simpa only [KernelSmoothing.reference_eq] using hg.2

end LinearCoefficientFibre
#print axioms LinearCoefficientFibre.rawBounds
