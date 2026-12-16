module

public import NativeLateMainOwnRealizedTail
public import NativeLateMainOwnDensityFloor
public import LateMainSourceIncidence

@[expose] public section

/-! Astra 6.2. The true local original and accepted means pay the same
deterministic denominator at the five late main source windows. -/
noncomputable section
namespace LateMainSourceMeanFloor
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Tagged)
open NativeLateMainOwnMean (coefficients)
open NativeLateMainOwnRare (deficient rationalReference)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (centre densitySum observed ordinary)
open FifthIncomingPublic (BaseFamily)
open MainPrivateGenusLimit (Rough)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open PhysicalAcceptedMoments (accept)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 22000

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(i : Fin 5) (p n : ℕ),Tagged N i p → n+2=mainDegree N →
    ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size),
    0<centre k N i p ∧ ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
    ¬deficient k N i p Q r →
    let f:=base.form Q r
    let P:=coefficients k N n large
    let A:=accept (N:=N) Q r f
    let Z:=observed (N:=N) k i p Q r f
    (lowerConstant/8)*centre k N i p≤P.mean Z ∧
    (lowerConstant/8)*centre k N i p≤(conditioned P A).mean Z ∧
    1/2≤P.prob A := by
  filter_upwards [NativeLateMainOwnDensityFloor.actual late rh,NativeLateMainOwnMean.original rh grh late,
    NativeLateMainOwnMean.accepted rh grh late] with N floor mean setup
  intro nz odd rough i p n tag deg G irr mon bd base large
  obtain ⟨cp,sc⟩:=floor i p tag
  refine ⟨cp,?_⟩
  intro Q hQ r hr unit enough f P A Z
  have sz := sc Q hQ r hr (le_of_not_gt enough)
  have μ := (mean rough i p n tag deg irr mon bd base large Q r hQ hr unit).2.1
  have ν := setup odd rough i p n tag deg irr mon bd base large Q r hQ hr unit
  have basic : (lowerConstant/4)*centre k N i p≤P.mean Z := by
    have x := mul_le_mul_of_nonneg_left sz lowerConstant_pos.le
    change lowerConstant*densitySum k N i p Q r≤P.mean Z at μ
    linarith only [x,μ]
  have prime : (lowerConstant/8)*centre k N i p≤P.mean Z :=
    (mul_le_mul_of_nonneg_right (by linarith only [lowerConstant_pos] : lowerConstant/8≤lowerConstant/4) cp.le).trans basic
  have ap : 1/2≤P.prob A := ν.1
  have mulν : (8/9:ℝ)*P.mean Z≤(conditioned P A).mean Z := ν.2.2.2.1
  have x := mul_le_mul_of_nonneg_left basic (by norm_num : (0:ℝ)≤8/9)
  have b : 0≤lowerConstant*centre k N i p := mul_nonneg lowerConstant_pos.le cp.le
  have good : (lowerConstant/8)*centre k N i p≤(conditioned P A).mean Z := by linarith only [x,mulν,b]
  exact ⟨prime,good,ap⟩

end LateMainSourceMeanFloor
set_option linter.hashCommand false in
#print axioms LateMainSourceMeanFloor.actual
