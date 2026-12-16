module

public import EllipticGRHValue
public import EllipticClassNumberTarget
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

/-! Astra 6.2. The classical quadratic class-number identity and Deuring
identity suffice for the actual elliptic recognition law. Its analytic lower
bound follows from the already assumed primitive-character GRH. -/

noncomputable section
namespace EllipticClassNumberGRH
open Real CharacterPhases EllipticClassNumberTarget EllipticKroneckerConductor

/-- Fundamental discriminants of imaginary quadratic fields. -/
def fundamental (D : ℤ) : Prop :=
  D<0 ∧ ((D%4=1 ∧ Squarefree D.natAbs) ∨
    ∃ d : ℤ,D=4*d ∧ (d%4=2 ∨ d%4=3) ∧ Squarefree d.natAbs)

/-- Kronecker symbol at a prime. Its odd-prime branch is the native Jacobi
symbol, and the even branch uses the three usual residues modulo eight. -/
def primeSymbol (D : ℤ) (l : ℕ) : ℚ :=
  if l=2 then
    if D%2=0 then 0 else if D%8=1 ∨ D%8=7 then 1 else -1
  else (jacobiSym D l:ℚ)

theorem primeSymbol_le (D : ℤ) (l : ℕ) : primeSymbol D l≤1 := by
  unfold primeSymbol
  split
  · split
    · norm_num
    · split <;> norm_num
  · rcases jacobiSym.trichotomy D l with h|h|h <;> rw [h] <;> norm_num

/-- Gauss reduction, the imaginary quadratic Dirichlet class-number formula,
and the ring-order conductor formula, written for the checked finite form
population. The primitive character is fixed at primes by the Kronecker
symbol and its conductor is the absolute fundamental discriminant. -/
def WeightedFormula : Prop :=
  ∀ Δ : ℤ,Δ<0 → (Δ%4=0 ∨ Δ%4=1) →
    ∃ D : ℤ,∃ f : ℕ, fundamental D ∧ 0<f ∧ Δ=D*(f:ℤ)^2 ∧
      ∃ χ : Character D.natAbs,χ≠1 ∧ DirichletCharacter.IsPrimitive χ ∧
        (∀ l : ℕ,l.Prime → χ (l:ZMod D.natAbs)=(primeSymbol D l:ℂ)) ∧
        (EllipticReducedKronecker.H Δ:ℝ)=
          sqrt (-(D:ℝ))*‖CharacterAbel.continued χ 1‖/(2*π)*
            (conductorSum (primeSymbol D) f:ℝ)

def logConstant : ℝ := 2+(Real.log 2)⁻¹

def classConstant : ℝ := EllipticGRHValue.valueConstant/(2*π*logConstant)

theorem logConstant_pos : 0<logConstant := by
  unfold logConstant
  have r : 0<Real.log 2 := Real.log_pos (by norm_num)
  exact add_pos_of_pos_of_nonneg (by norm_num) (inv_nonneg.mpr r.le)

theorem classConstant_pos : 0<classConstant := by
  unfold classConstant
  exact div_pos EllipticGRHValue.valueConstant_pos (mul_pos (by positivity) logConstant_pos)

private theorem logScale {m z : ℕ} (m0 : 0<m) (z1 : 1<z) (h : m≤z) :
    1+log (2*(m:ℝ))≤logConstant*log (z:ℝ) := by
  have hz : (2:ℝ)≤z := by exact_mod_cast z1
  have log2 : 0<log 2 := log_pos (by norm_num)
  have b : log 2≤log (z:ℝ) := log_le_log (by norm_num) hz
  have e : (1:ℝ)≤(log 2)⁻¹*log (z:ℝ) := by
    rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ log2,one_mul]
    exact b
  have l : log (2*(m:ℝ))≤log (2*(z:ℝ)) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num))
  rw [show log (2*(z:ℝ))=log 2+log (z:ℝ) from log_mul (by norm_num) (by positivity)] at l
  dsimp only [logConstant]
  rw [add_mul]
  linarith only [b,e,l]

/-- Every negative discriminant in the stated interval receives the same
logarithmic lower bound. The GRH input removes the exceptional discriminant. -/
theorem everyDiscriminant (grh : CharacterAbel.GRH) (formula : WeightedFormula)
    {z : ℕ} (z1 : 1<z) {Δ : ℤ} (bound : -(z:ℤ)<Δ) (neg : Δ<0)
    (congruence : Δ%4=0 ∨ Δ%4=1) :
    classConstant*sqrt (-(Δ:ℝ))/log (z:ℝ)≤(EllipticReducedKronecker.H Δ:ℝ) := by
  obtain ⟨D,f,hD,f0,e,χ,non,prim,_atPrime,h⟩ := formula Δ neg congruence
  have d0 : D<0 := hD.1
  have size0 : 0<D.natAbs := Int.natAbs_pos.mpr d0.ne
  have sz : ((D.natAbs:ℕ):ℤ)=-D := by omega
  have fSquare : (1:ℤ)≤(f:ℤ)^2 := by nlinarith [sq_nonneg ((f:ℤ)-1)]
  have dep : D.natAbs≤z := by
    have magn : (D.natAbs:ℤ)≤ -Δ := by
      rw [sz,e]
      nlinarith only [mul_nonneg (show 0≤-D by omega) (sub_nonneg.mpr fSquare)]
    omega
  have lz := logScale size0 z1 dep
  have dp : 0<1+log (2*(D.natAbs:ℝ)) := by
    have k : 0≤log (2*(D.natAbs:ℝ)) := log_nonneg (by
      have : (1:ℝ)≤D.natAbs := by exact_mod_cast size0
      linarith)
    linarith
  have lower := EllipticGRHValue.lower grh size0 χ non prim
  have value : EllipticGRHValue.valueConstant/(logConstant*log (z:ℝ))≤
      ‖CharacterAbel.continued χ 1‖ :=
    (div_le_div_of_nonneg_left EllipticGRHValue.valueConstant_pos.le dp lz).trans lower
  have full := fullDiscriminantLower d0.le (primeSymbol D) (primeSymbol_le D)
    (norm_nonneg (CharacterAbel.continued χ 1)) h
  have del : (Δ:ℝ)=(D:ℝ)*(f:ℝ)^2 := by exact_mod_cast e
  rw [neg_mul,←del] at full
  calc
    _ = sqrt (-(Δ:ℝ))*(EllipticGRHValue.valueConstant/(logConstant*log (z:ℝ)))/(2*π) := by
      dsimp only [classConstant]; ring
    _ ≤ sqrt (-(Δ:ℝ))*‖CharacterAbel.continued χ 1‖/(2*π) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left value (sqrt_nonneg _)) (by positivity)
    _ ≤ _ := full

theorem lowerLaw (grh : CharacterAbel.GRH) (formula : WeightedFormula) :
    KroneckerLower classConstant := by
  intro z z1
  refine ⟨-7,by decide,?_⟩
  intro Δ lo hi congruence _ex
  exact everyDiscriminant grh formula z1 lo hi congruence

def tripleConstant : ℝ := classConstant/8

theorem tripleConstant_pos : 0<tripleConstant := div_pos classConstant_pos (by norm_num)

theorem target (grh : CharacterAbel.GRH) (deuring : DeuringCentral) (formula : WeightedFormula) :
    FastEllipticTargetOnly.TargetTriples tripleConstant :=
  fromDeuring classConstant_pos deuring (lowerLaw grh formula)

end EllipticClassNumberGRH

#print axioms EllipticClassNumberGRH.everyDiscriminant
#print axioms EllipticClassNumberGRH.target
