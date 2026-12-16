module

public import EvaluationKernel
public import KernelSmoothing
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Astra 6.2. The coefficient lattice in its original Euclidean coordinates. -/
noncomputable section
open Polynomial
open scoped Polynomial BigOperators RealInnerProductSpace
namespace CoefficientFibres

def pack {R : Type*} [Semiring R] {k : ℕ} (c : Fin k → R) : R[X] :=
  ∑ j : Fin k, monomial (j:ℕ) (c j)

theorem packCoeff {R : Type*} [Semiring R] {k : ℕ} (c : Fin k → R) (i : Fin k) :
    (pack c).coeff i = c i := by
  classical
  simp only [pack,finsetSum_coeff,coeff_monomial_apply]
  have he (j : Fin k) : (j:ℕ)=i ↔ j=i := Fin.ext_iff.symm
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem packHigh {R : Type*} [Semiring R] {k j : ℕ} (c : Fin k → R) (hj : k ≤ j) :
    (pack c).coeff j = 0 := by
  simp only [pack,finsetSum_coeff,coeff_monomial_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (Nat.ne_of_lt (i.isLt.trans_le hj))

theorem packDegree {R : Type*} [Semiring R] {k : ℕ} (c : Fin k → R) : (pack c).degree < k := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun m hm => packHigh c hm

theorem packPolynomial {R : Type*} [Semiring R] (k : ℕ) (f : R[X]) (hf : f.degree < k) :
    pack (fun j : Fin k => f.coeff j) = f := by
  ext j
  by_cases hj : j<k
  · exact packCoeff _ ⟨j,hj⟩
  · rw [packHigh _ (by omega)]
    exact ((Polynomial.degree_lt_iff_coeff_zero f k).mp hf j (by omega)).symm

abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)
def coefficients (k : ℕ) : ℝ[X] →ₗ[ℝ] Space k where
  toFun f := (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j => f.coeff j)
  map_add' f g := by ext j; exact coeff_add f g _
  map_smul' c f := by
    ext j
    change (c • f).coeff j = c • f.coeff j
    rw [Polynomial.coeff_smul]

theorem coefficients_apply (k : ℕ) (f : ℝ[X]) (j : Fin k) : coefficients k f j=f.coeff j := rfl

theorem coefficients_injective {k : ℕ} (f g : ℝ[X]) (hf : f.degree < k) (hg : g.degree < k)
    (h : coefficients k f = coefficients k g) : f = g := by
  have hc : (fun i : Fin k => f.coeff i) = fun i : Fin k => g.coeff i := by
    exact congrArg (EuclideanSpace.equiv (Fin k) ℝ) h
  calc
    f = pack (fun i : Fin k => f.coeff i) := (packPolynomial k f hf).symm
    _ = _ := (congrArg pack hc).trans (packPolynomial k g hg)

def column (n : ℕ) (f : ℝ[X]) (i : Fin n) : Space (n+2) :=
  coefficients (n+2) (f * X^(i:ℕ))

theorem weightedColumns (n : ℕ) (f : ℝ[X]) (c : Fin n → ℝ) :
    ∑ j, c j • column n f j = coefficients (n+2) (f * pack c) := by
  simp only [pack,Finset.mul_sum,map_sum,column, ← map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  ring

theorem columnIndependent (n : ℕ) (f : ℝ[X]) (hf : f ≠ 0) (hd : f.natDegree ≤ 2) :
    LinearIndependent ℝ (column n f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hz j
  rw [weightedColumns] at hz
  have hh : f * pack c = 0 := by
    apply coefficients_injective (k := n+2) _ _ _ (by rw [degree_zero]; exact WithBot.bot_lt_coe _) (by simpa using hz)
    calc
      (f*pack c).degree ≤ f.degree + (pack c).degree := degree_mul_le _ _
      _ ≤ (2:ℕ) + (pack c).degree := add_le_add_left (degree_le_of_natDegree_le hd) _
      _ < (n+2:ℕ) := by
        have ht := WithBot.add_lt_add_left (show (2:WithBot ℕ) ≠ ⊥ by decide) (packDegree c)
        simpa [Nat.cast_add,add_comm] using ht
  have hp := (mul_eq_zero.mp hh).resolve_left hf
  rw [← packCoeff c j,hp,coeff_zero]

/-- Three shifted coefficients of a quadratic factor. -/
def triple (a b c : ℝ) : ℝ[X] := C a + C b*X + C c*X^2

def index (i : Fin n) (j : ℕ) (h : j ≤ 2) : Fin (n+2) := ⟨i+j, by omega⟩

theorem tripleColumn (n : ℕ) (a b c : ℝ) (i : Fin n) :
    column n (triple a b c) i = EuclideanSpace.single (index i 0 (by decide)) a +
      EuclideanSpace.single (index i 1 (by decide)) b + EuclideanSpace.single (index i 2 (by decide)) c := by
  classical
  have h (k : ℕ) (hk : k ≤ 2) (v : ℝ) :
      coefficients (n+2) (monomial (i+k) v) = EuclideanSpace.single (index i k hk) v := by
    ext j
    change (monomial ((i:ℕ)+k) v).coeff j = _
    rw [coeff_monomial_apply,PiLp.single_apply]
    have e : (i:ℕ)+k=j ↔ j=index i k hk := by simp only [Fin.ext_iff,index]; omega
    simp only [e]
  have equ : triple a b c * X^(i:ℕ) =
      monomial (i+0) a + monomial (i+1) b + monomial (i+2) c := by
    simp only [triple,← C_mul_X_pow_eq_monomial,pow_add,pow_zero,pow_one]
    ring
  rw [column,equ,map_add,map_add,h,h,h]

theorem tripleNorm (n : ℕ) (a b c : ℝ) (i : Fin n) :
    ‖column n (triple a b c) i‖^2 = a^2+b^2+c^2 := by
  rw [tripleColumn,norm_add_sq_real,norm_add_sq_real,inner_add_left]
  have nd (l r : ℕ) (hl : l≤2) (hr : r≤2) (h : l≠r) : index i l hl ≠ index i r hr := by
    intro e
    have t := congrArg Fin.val e
    simp only [index] at t
    omega
  simp only [EuclideanSpace.inner_single_left,PiLp.single_apply,
    if_neg (nd 0 1 (by decide) (by decide) (by decide)), if_neg (nd 0 2 (by decide) (by decide) (by decide)),
    if_neg (nd 1 2 (by decide) (by decide) (by decide)), PiLp.norm_single,
    Real.norm_eq_abs,sq_abs,mul_zero,zero_add,add_zero]


def pairPolynomial (a b A B : ℤ) := EvaluationKernel.line a b * EvaluationKernel.line A B

def realMap := Int.castRingHom ℝ

theorem realPair (a b A B : ℤ) :
    (pairPolynomial a b A B).map realMap =
      triple ((a:ℝ)*A) (-(a*B+A*b:ℤ)) ((b:ℝ)*B) := by
  simp only [pairPolynomial,EvaluationKernel.line,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,
    realMap,Int.coe_castRingHom,triple,Int.cast_neg,Int.cast_add,Int.cast_mul,map_mul,map_neg,map_add]
  ring

theorem degreePair (a b A B : ℤ) (hb : b ≠ 0) (hB : B ≠ 0) :
    (pairPolynomial a b A B).natDegree = 2 := by
  rw [pairPolynomial, natDegree_mul (EvaluationKernel.lineNonzero _ _ hb)
    (EvaluationKernel.lineNonzero _ _ hB), EvaluationKernel.degreeLine _ _ hb, EvaluationKernel.degreeLine _ _ hB]

private theorem degProduct {R : Type*} [Semiring R] {n : ℕ} (f g : R[X])
    (hf : f.natDegree ≤ 2) (hg : g.degree < n) : (f*g).degree < (n+2:ℕ) := by
  calc
    (f*g).degree ≤ f.degree + g.degree := degree_mul_le _ _
    _ ≤ (2:ℕ) + g.degree := add_le_add_left (degree_le_of_natDegree_le hf) _
    _ < (n+2:ℕ) := by
      have t := WithBot.add_lt_add_left (show (2:WithBot ℕ) ≠ ⊥ by decide) hg
      simpa [Nat.cast_add,add_comm] using t

theorem pairNormBound (n : ℕ) (a b A B : ℤ) (V : ℝ)
    (ha : |(a:ℝ)| ≤ V) (hb : |(b:ℝ)| ≤ V) (hA : |(A:ℝ)| ≤ V) (hB : |(B:ℝ)| ≤ V)
    (j : Fin n) :
    ‖column n ((pairPolynomial a b A B).map realMap) j‖ ≤ Real.sqrt 6 * V^2 := by
  have hV := (abs_nonneg (a:ℝ)).trans ha
  have p {x z : ℝ} (hx : |x|≤V) (hz : |z|≤V) : |x*z|≤V^2 := by
    rw [abs_mul,pow_two]; exact mul_le_mul hx hz (abs_nonneg _) hV
  have hm : |(a:ℝ)*B+A*b|≤2*V^2 :=
    (abs_add_le _ _).trans (by linarith [p ha hB,p hA hb])
  have ht := tripleNorm n ((a:ℝ)*A) (-((a:ℝ)*B+A*b)) ((b:ℝ)*B) j
  rw [realPair]
  push_cast
  have al : ((a:ℝ)*A)^2 ≤ (V^2)^2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (sq_nonneg V)] using p ha hA)
  have bl : ((b:ℝ)*B)^2 ≤ (V^2)^2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (sq_nonneg V)] using p hb hB)
  have ml : ((a:ℝ)*B+A*b)^2 ≤ (2*V^2)^2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ 2*V^2)] using hm)
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have rh : 0 ≤ Real.sqrt 6 * V^2 := by positivity
  suffices sqb : ‖column n (triple ((a:ℝ)*A) (-((a:ℝ)*B+A*b)) ((b:ℝ)*B)) j‖^2 ≤ (Real.sqrt 6 * V^2)^2 by
    simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg rh] using sq_le_sq.mp sqb
  rw [ht,mul_pow (Real.sqrt 6) (V^2),hsq,neg_sq]
  exact (add_le_add (add_le_add al ml) bl).trans (le_of_eq (by ring))

def parameter {n : ℕ} (f : ℤ[X]) (c0 : Fin (n+2) → ℤ) (z : Fin n → ℤ) : Fin (n+2) → ℤ :=
  fun i => (pack c0 + f*pack z).coeff i

theorem parameterPoly {n : ℕ} (f : ℤ[X]) (c0 : Fin (n+2) → ℤ) (z : Fin n → ℤ) (hd : f.natDegree ≤ 2) :
    pack (parameter f c0 z) = pack c0 + f * pack z :=
  packPolynomial _ _ ((degree_add_le _ _).trans_lt (max_lt (packDegree _) (degProduct _ _ hd (packDegree _))))

def sameValues {n : ℕ} (a b A B : ℤ) (c0 c : Fin (n+2) → ℤ) : Prop :=
  EvaluationKernel.atPoint a b (pack c) = EvaluationKernel.atPoint a b (pack c0) ∧
    EvaluationKernel.atPoint A B (pack c) = EvaluationKernel.atPoint A B (pack c0)

theorem pairParametrization {n : ℕ} (a b A B u v U V : ℤ)
    (hb : b ≠ 0) (hB : B ≠ 0) (h1 : u*a+v*b=1) (h2 : U*A+V*B=1) (distinct : a*B-A*b≠0)
    (c0 c : Fin (n+2) → ℤ) :
    sameValues a b A B c0 c ↔ ∃! z : Fin n → ℤ, parameter (pairPolynomial a b A B) c0 z=c := by
  let f := pairPolynomial a b A B
  have df : f.natDegree=2 := degreePair _ _ _ _ hb hB
  have nz : f ≠ 0 := mul_ne_zero (EvaluationKernel.lineNonzero _ _ hb) (EvaluationKernel.lineNonzero _ _ hB)
  have test (w : ℤ[X]) := EvaluationKernel.twoPointKernel _ _ _ _ _ _ _ _ hb hB h1 h2 distinct w
  have hdiff : sameValues a b A B c0 c ↔ f ∣ pack c - pack c0 := by
    change _ ↔ ∃ w,pack c-pack c0=f*w
    dsimp only [f,pairPolynomial]
    rw [← test]
    simp only [sameValues,EvaluationKernel.atPoint,eval₂_sub,sub_eq_zero]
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
      rw [parameterPoly _ _ _ df.le] at hh
      have ke : f*pack z'=f*g := by rw [← hg,← hh]; abel
      have hq := mul_left_cancel₀ nz ke
      funext j
      exact (packCoeff _ j).symm.trans (congrArg (fun t : ℤ[X] => t.coeff j) hq)
  · rintro ⟨z,hz,_⟩
    use pack z
    rw [← hz,parameterPoly _ _ _ df.le]
    abel


def tupleEquiv : (n : ℕ) → KernelSmoothing.Coords n ≃ (Fin n → ℤ)
  | 0 => ⟨fun _ _ => 0, fun _ => (), fun t => by cases t; rfl, fun _ => Subsingleton.elim _ _⟩
  | n+1 =>
    { toFun := fun t => Fin.cons t.2 (tupleEquiv n t.1)
      invFun := fun c => ((tupleEquiv n).symm (Fin.tail c),c 0)
      left_inv := by rintro ⟨w,z⟩; simp <;> rfl
      right_inv := by intro c; simp }

theorem vector_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin n → E) (t : KernelSmoothing.Coords n) :
    KernelSmoothing.vector b t = ∑ j, ((tupleEquiv n t j : ℤ) : ℝ) • b j := by
  induction n with
  | zero => simp [KernelSmoothing.vector]
  | succ n ih =>
    rw [KernelSmoothing.vector, Fin.sum_univ_succ]
    simp only [tupleEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    rw [ih]
    exact add_comm _ _

theorem map_pack {R S : Type*} [Semiring R] [Semiring S] (h : R →+* S)
    {n : ℕ} (c : Fin n → R) : (pack c).map h = pack (fun j => h (c j)) := by
  simp only [pack,Polynomial.map_sum,Polynomial.map_monomial]

def coefficientVector {k : ℕ} (c : Fin k → ℤ) : Space k :=
  coefficients k ((pack c).map realMap)

theorem coefficientComponent {k : ℕ} (c : Fin k → ℤ) (j : Fin k) :
    coefficientVector c j = (c j:ℝ) := by
  rw [coefficientVector, coefficients_apply,coeff_map,packCoeff]
  rfl

theorem parameterVector {n : ℕ} (f : ℤ[X]) (df : f.natDegree ≤ 2) (c0 : Fin (n+2) → ℤ) (t : KernelSmoothing.Coords n) :
    coefficientVector (parameter f c0 (tupleEquiv n t)) =
      coefficientVector c0 + KernelSmoothing.vector (column n (f.map realMap)) t := by
  rw [coefficientVector,parameterPoly _ _ _ df,Polynomial.map_add,Polynomial.map_mul,map_pack,
    map_add,vector_sum,weightedColumns]
  simp only [coefficientVector,map_pack,realMap,Int.coe_castRingHom]

def parameterEquiv {n : ℕ} (a b A B u v U V : ℤ)
    (hb : b ≠ 0) (hB : B ≠ 0) (h1 : u*a+v*b=1) (h2 : U*A+V*B=1) (distinct : a*B-A*b≠0)
    (c0 : Fin (n+2) → ℤ) :
    (Fin n → ℤ) ≃ {c // sameValues a b A B c0 c} := by
  let f := pairPolynomial a b A B
  have test := pairParametrization a b A B u v U V hb hB h1 h2 distinct c0
  have unique (z : Fin n → ℤ) : ∃! w,parameter f c0 w=parameter f c0 z := by
    refine ⟨z,rfl,?_⟩
    intro w e
    have h := congrArg pack e
    have hd := (degreePair a b A B hb hB).le
    rw [parameterPoly _ _ _ hd,parameterPoly _ _ _ hd] at h
    have nz : f ≠ 0 := mul_ne_zero (EvaluationKernel.lineNonzero _ _ hb) (EvaluationKernel.lineNonzero _ _ hB)
    have hw := mul_left_cancel₀ nz (add_left_cancel h)
    funext j
    simpa only [packCoeff] using congrArg (fun t : ℤ[X] => t.coeff j) hw
  let forward := fun z => (⟨parameter f c0 z,(test _).mpr (unique z)⟩ : {c // sameValues a b A B c0 c})
  apply Equiv.ofBijective forward
  constructor
  · intro z w e
    have h := (unique z).unique (by rfl : parameter f c0 z=parameter f c0 z)
      (congrArg Subtype.val e).symm
    exact h
  · rintro ⟨c,hc⟩
    obtain ⟨z,hz,_⟩ := (test c).mp hc
    exact ⟨z,Subtype.ext hz⟩

/-- The unnormalized probability mass of the actual integer coefficient fibre.
The comparison reference is the common scale product times the Gaussian at
the minimum-norm real displacement along the same basis. -/
theorem binaryGaussianFibre {n : ℕ} (a b A B u v U V : ℤ)
    (hb : b ≠ 0) (hB : B ≠ 0) (h1 : u*a+v*b=1) (h2 : U*A+V*B=1) (distinct : a*B-A*b≠0)
    (c0 : Fin (n+2) → ℤ) {s width : ℝ} (hs : 0 < s) (hw : 0 < width)
    (ha' : |(a:ℝ)| ≤ width) (hb' : |(b:ℝ)| ≤ width) (hA' : |(A:ℝ)| ≤ width) (hB' : |(B:ℝ)| ≤ width)
    (he : GaussianFibres.thetaError (s/(Real.sqrt 6 * width^2)) < 1) :
    let e := GaussianFibres.thetaError (s/(Real.sqrt 6 * width^2))
    let basis := column n ((pairPolynomial a b A B).map realMap)
    let ref := KernelSmoothing.scaleProduct s basis *
      GaussianFibres.gaussian s ‖KernelSmoothing.residual basis (coefficientVector c0)‖
    let raw := fun c : {c // sameValues a b A B c0 c} => GaussianFibres.gaussian s ‖coefficientVector c.val‖
    Summable raw ∧ (1-e)^n * ref ≤ ∑' c, raw c ∧ (∑' c, raw c) ≤ (1+e)^n * ref := by
  let f := pairPolynomial a b A B
  let b' := column n (f.map realMap)
  have nz : f ≠ 0 := mul_ne_zero (EvaluationKernel.lineNonzero _ _ hb) (EvaluationKernel.lineNonzero _ _ hB)
  have hf : f.natDegree=2 := degreePair _ _ _ _ hb hB
  have inj : Function.Injective realMap := @Int.cast_injective ℝ _ _
  have hn : f.map realMap ≠ 0 := (Polynomial.map_ne_zero_iff (f := realMap) inj).mpr nz
  have hd : (f.map realMap).natDegree ≤ 2 := (natDegree_map_le (f := realMap) (p := f)).trans hf.le
  have hg := KernelSmoothing.shiftedLattice b' (columnIndependent _ _ hn hd)
    (show 0 < Real.sqrt 6 * width^2 by positivity) hs
    (pairNormBound n a b A B width ha' hb' hA' hB') he (coefficientVector c0)
  let eqv := (tupleEquiv n).trans (parameterEquiv a b A B u v U V hb hB h1 h2 distinct c0)
  let raw := fun c : {c // sameValues a b A B c0 c} => GaussianFibres.gaussian s ‖coefficientVector c.val‖
  have matchMass (t : KernelSmoothing.Coords n) :
      raw (eqv t) = KernelSmoothing.mass s b' (coefficientVector c0) t := by
    change GaussianFibres.gaussian s ‖coefficientVector (parameter f c0 (tupleEquiv n t))‖ = _
    rw [parameterVector _ hf.le]
    rfl
  have sum := eqv.tsum_eq raw
  simp_rw [matchMass] at sum
  have comp : Summable (raw ∘ eqv) := by
    change Summable (fun t => raw (eqv t))
    simp_rw [matchMass]
    exact hg.1
  change Summable raw ∧ _
  refine ⟨eqv.summable_iff.mp comp,?_,?_⟩
  · rw [← sum,← KernelSmoothing.reference_eq]
    exact hg.2.1
  · rw [← sum,← KernelSmoothing.reference_eq]
    exact hg.2.2

#print axioms binaryGaussianFibre
#print axioms pairParametrization
#print axioms pairNormBound
#print axioms columnIndependent
#print axioms tripleNorm
end CoefficientFibres
