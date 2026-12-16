module

public import FibreWeights
public import GaussianCells

@[expose] public section

/-! Astra 6.2. Normalized two-point comparison for the original Gaussian
on integer polynomial coefficients, after any supported root restriction. -/
noncomputable section
namespace BinaryCoefficientLaw
open EvaluationPlane CoefficientFibres CoefficientLaw GaussianFibres KernelSmoothing Polynomial
open scoped BigOperators RealInnerProductSpace Classical

structure Geometry where
  a : ℤ
  b : ℤ
  A : ℤ
  B : ℤ
  u : ℤ
  v : ℤ
  U : ℤ
  V : ℤ
  hb : b≠0
  hB : B≠0
  first : u*a+v*b=1
  second : U*A+V*B=1
  distinct : a*B-A*b≠0
  σ : ℝ
  width : ℝ
  σlarge : 1≤σ
  wp : 0<width
  ba : |(a:ℝ)|≤width
  bb : |(b:ℝ)|≤width
  bA : |(A:ℝ)|≤width
  bB : |(B:ℝ)|≤width
  fine : thetaError (σ/(Real.sqrt 6*width^2))<1

variable (g : Geometry)
def err := thetaError (g.σ/(Real.sqrt 6*g.width^2))
def target {n : ℕ} (c : Fin (n+2)→ℤ) : ℚ×ℚ :=
  (EvaluationKernel.atPoint g.a g.b (pack c),EvaluationKernel.atPoint g.A g.B (pack c))

theorem physical {k : ℕ} (c : Fin k→ℤ) (a b : ℤ) :
    ⟪row k ((a:ℝ)/b),coefficientVector c⟫=(EvaluationKernel.atPoint a b (pack c):ℝ) := by
  rw [evaluate]
  simp only [EvaluationKernel.atPoint,pack,coefficientComponent,eval_finsetSum,eval_monomial,
    eval₂_finsetSum,eval₂_monomial,Int.coe_castRingHom]
  push_cast
  rfl

def plane (n : ℕ) (j : ℚ×ℚ) : ℝ :=
  let l := row (n+2) ((g.a:ℝ)/g.b)
  let r := row (n+2) ((g.A:ℝ)/g.B)
  let scale := scaleProduct g.σ (column n ((pairPolynomial g.a g.b g.A g.B).map (Int.castRingHom ℝ)))
  if j∈Set.range (target (n:=n) g) then
    scale*GaussianCells.weight (correlation l r) (sine l r) ((j.1:ℝ)/‖l‖/g.σ) ((j.2:ℝ)/‖r‖/g.σ)
  else 0

theorem bounds (n : ℕ) (j : ℚ×ℚ) :
    (1-err g)^n*plane g n j ≤ mass (raw g.σ) (target (n:=n) g) j ∧
    mass (raw g.σ) (target (n:=n) g) j ≤ (1+err g)^n*plane g n j := by
  by_cases hit : j∈Set.range (target (n:=n) g)
  · obtain ⟨c,rfl⟩ := hit
    let t := target (n:=n) g
    let eqv : {d // t d=t c} ≃ {d // sameValues g.a g.b g.A g.B c d} :=
      Equiv.subtypeEquivRight fun d => Prod.ext_iff
    have masses := eqv.tsum_eq (fun d => raw g.σ d.val)
    have gg := binaryReference g.a g.b g.A g.B g.u g.v g.U g.V g.hb g.hB g.first g.second
      g.distinct c (zero_lt_one.trans_le g.σlarge) g.wp g.ba g.bb g.bA g.bB g.fine
    dsimp only at gg
    have mem : target g c∈Set.range (target (n:=n) g) := ⟨_,rfl⟩
    unfold plane
    rw [if_pos mem]
    change (1-err g)^n*_≤(∑'d : {d // t d=t c},raw g.σ d.val) ∧
      (∑'d : {d // t d=t c},raw g.σ d.val)≤(1+err g)^n*_
    change (∑'d : {d // t d=t c},raw g.σ d.val)=_ at masses
    rw [masses]
    simpa only [GaussianCells.weight,GaussianCells.Q,normalized,physical,target,err,raw] using gg.2
  · letI : IsEmpty {c // target (n:=n) g c=j} := ⟨fun c => hit ⟨c.val,c.property⟩⟩
    simp [plane,hit,CoefficientLaw.mass]

theorem modelFacts (n : ℕ) : Summable (plane g n) ∧ (∀j,0≤plane g n j) ∧
    ∀c : Fin (n+2)→ℤ,0<plane g n (target g c) := by
  let t := target (n:=n) g
  have ez : 0≤err g := thetaErrorNonneg (div_pos (zero_lt_one.trans_le g.σlarge)
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos g.wp)))
  have lo : 0<1-err g := sub_pos.mpr g.fine
  have up : 0<(1+err g)^n := pow_pos (by linarith only [ez]) n
  have sr : Summable (raw (k:=n+2) g.σ) := CoefficientLaw.summable g.σlarge
  have rz (c : Fin (n+2)→ℤ) : 0≤raw g.σ c := (Real.exp_pos _).le
  have modelPositive (c : Fin (n+2)→ℤ) : 0<plane g n (t c) := by
    let y : {d // t d=t c} := ⟨c,rfl⟩
    have hs := sr.subtype (fun d => t d = t c)
    have pos := FibreWeights.positive hs (fun d => rz d.val) (j:=y) (Real.exp_pos _)
    have pos' : 0<(1+err g)^n*plane g n (t c) := pos.trans_le (bounds g n (t c)).2
    exact pos_of_mul_pos_right pos' up.le
  have bz (j) : 0≤plane g n j := by
    by_cases hit : j∈Set.range t
    · obtain ⟨c,rfl⟩ := hit;exact (modelPositive c).le
    · have miss : j ∉ Set.range (target (n := n) g) := hit
      simp only [plane, ite_eq_right miss, le_refl]
  have sm := massSummable t (raw g.σ) sr rz
  have lp := pow_pos lo n
  have sb : Summable (plane g n) := Summable.of_nonneg_of_le bz
    (fun j => (le_div_iff₀ lp).mpr ((mul_comm _ _).le.trans (bounds g n j).1)) (sm.div_const _)
  exact ⟨sb,bz,modelPositive⟩

theorem gaussian (n : ℕ) (S : Set (ℚ×ℚ)) (nonempty : ∃c : Fin (n+2)→ℤ,target g c∈S)
    (f : ℚ×ℚ→ℝ) (small : ∀j,|f j|≤1) :
    |FibreWeights.conditioned (raw g.σ) (target (n:=n) g) S f|≤
      |FibreWeights.mean (S.indicator (plane g n)) f|+
      ((1+err g)^n/(1-err g)^n-1)*FibreWeights.mean (S.indicator (plane g n)) (fun j => |f j|) := by
  let t := target (n:=n) g
  have ez : 0≤err g := thetaErrorNonneg (div_pos (zero_lt_one.trans_le g.σlarge)
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos g.wp)))
  have lo : 0<1-err g := sub_pos.mpr g.fine
  have sr : Summable (raw (k:=n+2) g.σ) := CoefficientLaw.summable g.σlarge
  have rz (c : Fin (n+2)→ℤ) : 0≤raw g.σ c := (Real.exp_pos _).le
  obtain ⟨_,bz,modelPositive⟩ := modelFacts g n
  obtain ⟨c,mem⟩ := nonempty
  exact FibreWeights.transfer t (raw g.σ) sr rz (plane g n) bz (pow_pos lo _)
    (pow_le_pow_left₀ lo.le (by linarith only [ez]) n) (fun j => (bounds g n j).1)
    (fun j => (bounds g n j).2) S ⟨t c,mem,modelPositive c⟩ f small

end BinaryCoefficientLaw
#print axioms BinaryCoefficientLaw.bounds
#print axioms BinaryCoefficientLaw.gaussian
