module

public import AuxiliaryActualRootLaw
public import AuxiliaryCellCalibration

@[expose] public section

/-! Astra 6.2. The original mass of rationally deficient auxiliary
environments is negligible even relative to the physical smooth density. -/
noncomputable section
namespace AuxiliaryExceptionalDensity
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPoints
open AuxiliaryTaggedEnergy AuxiliaryActualRationalLaw AuxiliaryActualRootLaw
open AuxiliaryDividedAnchors AuxiliarySignedScales OriginalMainCalibration FifthWindowCase
open scoped Topology Classical BigOperators

theorem absorb {H m b : ℝ} (mp : 0<m)
    (constant : 96≤exp ((1/(4*10^9):ℝ)*H)) (room : exp ((1/10^9:ℝ)*H)≤m*b) :
    96*(exp ((1/(4*10^9):ℝ)*H)/m)≤exp (-(1/(2*10^9):ℝ)*H)*b := by
  let a : ℝ := 1/(4*10^9)
  change 96*(exp (a*H)/m)≤exp (-(1/(2*10^9):ℝ)*H)*b
  rw [←mul_div_assoc,div_le_iff₀ mp]
  have paid := mul_le_mul_of_nonneg_left room (exp_pos (-(1/(2*10^9):ℝ)*H)).le
  rw [←exp_add] at paid
  have lhs := mul_le_mul_of_nonneg_right constant (exp_pos (a*H)).le
  rw [←exp_add] at lhs
  calc
    96*exp (a*H) ≤ exp ((1/(4*10^9):ℝ)*H+a*H) := lhs
    _ = exp (-(1/(2*10^9):ℝ)*H+(1/10^9:ℝ)*H) := by congr 1;dsimp [a];ring
    _ ≤ exp (-(1/(2*10^9):ℝ)*H)*(m*b) := paid
    _ = _ := by ring

theorem markedOverReference (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [Fact q.Prime],0<p → p.Coprime q → alphabet mainD a N≤q →
    requests R N q p → ∀(large : 64≤N.size) (n : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    let M := height d N
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    FifthIncomingPublic.markedMean (sampler N large) M f (fun Q t s _=>failures q p y M V Q (t,s))
      ≤96*(exp ((1/(4*10^9):ℝ)*H N)/ref R N q p) := by
  filter_upwards [overReference rh grh row,requestCaps row,guards] with N b caps guard
  intro q p inst pp pc yq req large n f M V y
  have cond : q=1 ∨ q.Prime ∧ alphabet mainD a N≤q := Or.inr ⟨inst.out,yq⟩
  have z := b q p pp pc cond req
  dsimp only at z
  rw [avgEq] at z
  have g := guard q yq (caps q p inst.out.pos pp req).2.1
  have w := MainInternalMarked.weighted (sampler N large) M f g.1 g.2.1 g.2.2
    (fun Q t s=>failures q p y M V Q (t,s)) (fun _ _ _ _ _ _=>by dsimp only [failures];split <;> norm_num)
  exact w.trans ((mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ)≤6)).trans_eq (by ring))

theorem relative (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (C ω : ℝ) (C0 : 0≤C) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p Q r : ℕ),0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
    requests R N q p → Q∈fieldPrimes (height d N) → r∈offsets (height d N) → ∀s : ZMod q,
    ∀v∈points q p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r s,
    ∀(l : ℝ) (m : Mode (parentExp R N) (exponent R N) ω ω0),
    let X := AuxiliaryPointDensity.radius d N q Q r v
    let y := childCap R N
    X/(2*(y:ℝ)^C)≤l → l≤X →
    96*(exp ((1/(4*10^9):ℝ)*H N)/ref R N q p) ≤
      exp (-(1/(2*10^9):ℝ)*H N)*PhysicalPointTest.ref m.ask ⌊l⌋₊ (FifthSourceUnit.step Q r v).natAbs := by
  filter_upwards [AuxiliaryCellCalibration.weightedRoom rh grh row C ω C0 ω0,
    AuxiliaryActualBudget.trueReference rh row,timeTop.eventually_ge_atTop (96*(4*10^9):ℝ)] with N paid floor hn
  intro q p Q r pp cond req hQ hr s v hv l m X y lo hi
  have mp := (exp_pos _).trans_le (floor q p pp cond req)
  apply absorb mp _ (paid q p Q r pp cond req hQ hr s v hv l m lo hi)
  have ax : (96:ℝ)≤(1/(4*10^9):ℝ)*H N := by
    norm_num at hn ⊢
    linarith only [hn]
  linarith only [ax,add_one_le_exp ((1/(4*10^9):ℝ)*H N)]

end AuxiliaryExceptionalDensity
#print axioms AuxiliaryExceptionalDensity.markedOverReference
#print axioms AuxiliaryExceptionalDensity.relative
