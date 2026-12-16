module

public import LateAuxiliaryOriginalResidual
public import Batteries.Tactic.OpenPrivate
import all LateAuxiliaryOriginalResidual

@[expose] public section

/-! Astra 6.2. The same complete residual price on prospective unmarked
auxiliary source tapes, including exhaustion and early rational factors. -/
noncomputable section
namespace LateAuxiliaryOwnResidual
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryWeightedThin LateAuxiliaryProjectionReference LateAuxiliaryResidualSquare
open LateAuxiliaryResidualSites LateAuxiliaryOriginalResidual
open AuxiliaryPrintedScales
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (mesh)
open scoped Topology Classical BigOperators
open private nonnegPrices from LateAuxiliaryOriginalResidual
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=fieldDegree j N →
      0<p → N.Coprime p → requests j r N 1 p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(B₂ : Polynomial (ZMod 2)), Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) B₂)
        (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      let M := fieldHeight j N
      let m := weightedReference 1 p o.ask
      originalMean M (fun Q a=>DyadicCoefficientDraw.tape (noise N) N.size (n+2)
        (DyadicSearchLaw.completed (fun z=>(guardedCount p Q a (0:ZMod 1) (base.form Q a) o.ask z)^2)))/m^2≤
        (D N)^(-7*B N) := by
  filter_upwards [LateAuxiliaryOriginalResidual.prospective rh grh late row ω ω0,rate (j:=j),
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0,geometry] with N raw rate reserve geo
  intro n p deg pp tag req rough B₂ irr mon bd base o M m
  let F := fun Q a z=>(guardedCount p Q a (0:ZMod 1) (base.form Q a) o.ask z)^2
  have eq := AuxiliaryPrintedNativeMoments.ownTape (N:=N) (M:=M) base.form F
  change originalMean M (fun Q a=>DyadicCoefficientDraw.tape (noise N) N.size (n+2)
    (DyadicSearchLaw.completed (F Q a)))/m^2≤_
  rw [←eq]
  have mL : exp (LateAuxiliarySchedule.reserve j*H N)≤m := reserve 1 p pp (Or.inl rfl) req o
  have m0 : 0<m := (exp_pos _).trans_le mL
  let A := diagCost N*(209*m)+(pairCost N*priceOfThin/(mesh N:ℝ))*m^2+separatedCost N*(208*m^2)
  have A0 : 0≤A := by
    obtain ⟨a,c,s⟩ := nonnegPrices N (zero_le_one.trans geo.1)
    have h0 : 0≤priceOfThin := by unfold priceOfThin capFactor LateAuxiliaryThinGrid.cellConstant;positivity
    exact add_nonneg (add_nonneg (mul_nonneg a (mul_nonneg (by norm_num) m0.le))
      (mul_nonneg (div_nonneg (mul_nonneg c h0) (Nat.cast_nonneg _)) (sq_nonneg m)))
      (mul_nonneg s (mul_nonneg (by norm_num) (sq_nonneg m)))
  have b := raw n 1 p deg pp (Nat.coprime_one_right p) tag (Or.inl rfl) req rough B₂ irr mon bd base o
  have f_eq (Q : ℕ) (t : ℕ×ZMod 1) : F Q t.1=
      fun z=>(guardedCount p Q t.1 t.2 (base.form Q t.1) o.ask z)^2 := by
    have h : t.2=0 := Subsingleton.elim _ _
    rw [h]
  simpa only [f_eq] using (div_le_div_of_nonneg_right b (sq_nonneg m)).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)≤24) A0) (sq_nonneg m)).trans
      (rate m mL))

end LateAuxiliaryOwnResidual
#print axioms LateAuxiliaryOwnResidual.original
