module

public import LateAuxiliaryLocalHalf
public import LateAuxiliaryRealizedTail
import all LateAuxiliaryOriginalResidual
import all LateAuxiliaryRealizedTail

@[expose] public section

/-! Astra 6.2. A pointwise probability bound at each geometrically good auxiliary
address, with the environment and its admissible prescribed root held fixed. -/
noncomputable section
namespace LateAuxiliaryLocalLaws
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

theorem both (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) (L : ℝ) (L0 : 0≤L) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N → ∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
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
      m/2≤nG → nG≤L*m → AuxiliaryClosePairs.count N q p y M V Q (a,s)≤L*m^2/sqrt (mesh N:ℝ) →
      let P:=tape (Q:=Q) (r:=a) N jp (base.form Q a) s
      let Z:=hitsOnWord p Q a s (base.form Q a) o.ask
      let A:=PhysicalAcceptedMoments.accept (N:=N) Q a (base.form Q a)
      let K:=conditioned P A
      P.prob (fun xs=>FiniteRealizedTail.failure (1/2) (P.mean Z) (Z xs))≤(D N)^(-3*B N) ∧
      K.prob (fun xs=>FiniteRealizedTail.failure (1/2) (K.mean Z) (Z xs))≤(D N)^(-3*B N)
    := by
  filter_upwards [LateAuxiliaryLocalHalf.original rh grh late row ω ω0 L L0,
    LateAuxiliaryAcceptedFloor.shift rh grh late row ω ω0,shiftSmall,geometry] with N raw accepted rel geom
  intro nz odd rough n q p inst deg pp tag kind req restricted b irr mon bd base o Q hQ a ha alive s phase jp M V m y nG enough nodes thin P Z A K
  have t:=raw n q p deg pp tag kind req restricted b irr mon bd base o Q hQ a ha alive s phase jp enough nodes thin
  have qu : IsUnit (Q:ZMod N) := (ZMod.isUnit_iff_coprime Q N).mpr ((fieldPrimeData hQ).1.coprime_iff_not_dvd.mpr alive)
  have h:=accepted odd rough n q p deg pp tag kind req restricted b mon irr bd base o Q hQ a ha qu s phase jp
  have z : 0≤P.mean Z := P.mean_nonneg (fun x _=>(LateAuxiliaryRealizedFloor.range p Q a s (base.form Q a) o.ask x).1)
  have shift : |K.mean Z-P.mean Z|≤P.mean Z/9 :=
    h.2.1.trans ((mul_le_mul_of_nonneg_right rel z).trans_eq (by ring))
  let target := (D N)^(-3*B N)
  have nonneg : 0≤target := rpow_nonneg (zero_le_one.trans geom.1) _
  have small : P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean Z) (Z xs))≤target/2 := t
  have fee := FiniteRealizedTail.accepted P A Z z shift
  let E := fun xs=>FiniteRealizedTail.failure (1/2) (K.mean Z) (Z xs)
  have E0 : 0≤K.prob E := K.mean_nonneg (f:=fun xs=>if E xs then 1 else 0) (fun xs _=>by split <;> norm_num)
  have lower : (1/2:ℝ)*K.prob E≤P.prob A*K.prob E := mul_le_mul_of_nonneg_right h.1 E0
  have upper : P.prob A*K.prob E≤target/2 := fee.trans small
  refine ⟨?_,?_⟩
  · have shrink : P.prob (fun xs=>FiniteRealizedTail.failure (1/2) (P.mean Z) (Z xs))≤
        P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean Z) (Z xs)) := by
      apply P.prob_mono
      intro xs _ f
      rcases f with f|f
      · exact Or.inl f
      · exact Or.inr (by linarith only [f,z])
    exact shrink.trans (small.trans (by linarith only [nonneg]))
  · change K.prob E≤target
    linarith only [lower,upper]

end LateAuxiliaryLocalLaws
set_option linter.hashCommand false in
#print axioms LateAuxiliaryLocalLaws.both
