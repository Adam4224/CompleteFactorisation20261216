module

public import LateAuxiliaryLocalLaws
public import AuxiliaryRationalCellCap
import all LateAuxiliaryOriginalResidual
import all LateAuxiliaryRealizedTail

@[expose] public section

/-! Astra 6.2. A pointwise probability bound at each geometrically good auxiliary
address, with the environment and its admissible prescribed root held fixed. -/
noncomputable section
namespace LateAuxiliaryRationalGood
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryOriginalMoment
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryRealizedFloor LateAuxiliaryPhysicalSignedSquare
open LateAuxiliaryWeightedThin LateAuxiliaryResidualSites LateAuxiliaryResidualSquare
open LateAuxiliaryPhysicalCentre (siteSum points)
open OriginalMainCalibration (Mode)
open PhysicalPointTest PhysicalAuxiliaryCountLaw
open AuxiliaryCompletedLaw (observed)
open FifthOwnRationalPopulation (mesh)
open private nonnegPrices from LateAuxiliaryOriginalResidual
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 23000

open OriginalFieldLaw FiniteExpectation
open private shiftSmall from LateAuxiliaryRealizedTail

def Result (j : ℕ) (r : Row) (ω : ℝ) (ω0 : 0<ω) (L : ℝ) (N : ℕ) : Prop :=
    ∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N → ∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(b : Polynomial (ZMod 2)),Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) b) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),¬Q∣N →
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) → ∀jp : 0<N.size,
      let M:=fieldHeight j N
      let V:=widthAt j r N
      let m:=reference j r N q p
      let y:=baseCut j N
      let nG:=count q p y M V Q (a,s)
      m/2≤nG → nG≤L*m → (∀i∈Finset.range (mesh N),∀u∈Finset.range (mesh N),
        AuxiliaryGridMoment.cellSize q p y (mesh N) M V Q i u (a,s)≤L*m/(mesh N:ℝ)^2) →
      let P:=tape (Q:=Q) (r:=a) N jp (base.form Q a) s
      let Z:=hitsOnWord p Q a s (base.form Q a) o.ask
      let A:=PhysicalAcceptedMoments.accept (N:=N) Q a (base.form Q a)
      let K:=conditioned P A
      P.prob (fun xs=>FiniteRealizedTail.failure (1/2) (P.mean Z) (Z xs))≤(D N)^(-3*B N) ∧
      K.prob (fun xs=>FiniteRealizedTail.failure (1/2) (K.mean Z) (Z xs))≤(D N)^(-3*B N)


theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) (L : ℝ) (L0 : 0≤L) :
    ∀ᶠ N : ℕ in atTop,Result j r ω ω0 L N := by
  let C:=max L (13*L^2)
  have c0 : 0≤C:=L0.trans (le_max_left _ _)
  filter_upwards [LateAuxiliaryLocalLaws.both rh grh late row ω ω0 C c0,
    LateAuxiliaryWeightedProjection.mLower rh late row,FifthOwnRationalPopulation.meshRanges]
    with N localL lower grid
  intro nz odd rough n q p inst deg pp tag kind req restricted b irr mon bd base o Q hQ a ha alive s phase jp M V m y nG enough nodes cap
  have m0 : 0≤m:=(exp_pos _).le.trans (lower q p pp kind req)
  have jp1 : 1≤mesh N := (by decide : 1≤2).trans grid.1
  have pairs:=AuxiliaryRationalCellCap.pairs (N:=N) (q:=q) (p:=p) pp hQ (a,s) ha (Nat.pow_pos (by decide)) (zero_lt_one.trans_le jp1) cap
  have cmp : (13*L^2)*m^2/(mesh N:ℝ)≤C*m^2/(mesh N:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg m)) (Nat.cast_nonneg _)
  exact localL odd rough n q p deg pp tag kind req restricted b irr mon bd base o Q hQ a ha alive s phase jp enough
    (nodes.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) m0))
    (pairs.trans (cmp.trans (AuxiliaryRationalCellCap.weaken jp1 c0)))

theorem allRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    (ω : ℝ) (ω0 : 0<ω) (L : ℝ) (L0 : 0≤L) :
    ∀ᶠ N : ℕ in atTop,∀r∈table j,Result j r ω ω0 L N := by
  let rows:=(table j).toFinset
  have each : ∀r : rows,∀ᶠ N : ℕ in atTop,Result j r.val ω ω0 L N :=
    fun r=>fixed rh grh late (List.mem_toFinset.mp r.property) ω ω0 L L0
  filter_upwards [eventually_all.mpr each] with N all
  exact fun r hr=>all ⟨r,List.mem_toFinset.mpr hr⟩

end LateAuxiliaryRationalGood
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRationalGood.allRows
