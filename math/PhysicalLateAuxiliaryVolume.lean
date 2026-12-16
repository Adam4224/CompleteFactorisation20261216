module

public import PhysicalAuxiliaryVolumeCore
public import PhysicalLateAuxiliaryCalibration

@[expose] public section

/-! Astra 6.2. The generated auxiliary parameters instantiate the shared signed physical plane. -/
noncomputable section
namespace PhysicalLateAuxiliaryVolume
open Filter Real Finset IntegerInputScales OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry OriginalUniformGaussianEnvelope
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalGeometricCells PhysicalSignedPartition PhysicalPointTest SignedPhysicalScore
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rootIdentity)
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open LateAuxiliarySchedule LateAuxiliaryWindow
open scoped Topology Classical
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def profile (idx : ℕ) (R : Row) : PhysicalAuxiliaryVolumeCore.Profile:=
  ⟨du idx,R.width,parentExp idx R,exponent idx R,ratio idx R⟩

theorem calibrated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {idx : ℕ} (late : 12≤ idx) {R : Row} (row : R∈table idx) :
    PhysicalAuxiliaryVolumeCore.Valid (profile idx R):=by
  have m:=LateAuxiliaryRows.all late R row
  obtain ⟨bp,dp,_⟩:=LateAuxiliaryDensity.scalePos late R
  refine ⟨dp,by change du idx<2;unfold du;linarith only [(baseRange late).2],
    (bp.trans_le m.childLower).trans m.room,?_,?_,?_,?_,?_⟩
  · change ratio idx R/3+1/1000≤966/1000
    linarith only [(ratioBounds late row).2]
  · filter_upwards [PhysicalLateAuxiliaryScaleBounds.actual late row] with N z
    exact ⟨z.1,z.2.2.1,z.2.2.2.1⟩
  · simpa only [profile,alphabetEq] using! PhysicalLateAuxiliaryCalibration.parameters rh grh late row
  · simpa only [profile,alphabetEq] using! PhysicalLateAuxiliaryCalibration.radial rh late row
  · simpa only [profile,alphabetEq] using! PhysicalLateAuxiliaryCalibration.bandFloor rh grh late row

theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ} (late : 12≤ idx) {rowData : Row}
    (row : rowData∈table idx) (ω : ℝ) (ω0 : 0<ω) :
    ∃A₀ : ℝ,0≤A₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∀(g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root)
      (form : PhysicalCommonContent.FieldForm g n root a),
    let V := widthAt idx rowData N
    let M := fieldHeight idx N
    let e' := exponent idx rowData N
    n+2=fieldDegree idx N → g.σ=(noise N:ℝ) → g.width=(V:ℝ) →
    root.q.natAbs≤alphabet mainD 2048 N →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (V:ℝ)/2≤(g.b:ℝ) → (V:ℝ)/2≤(g.B:ℝ) →
    (M:ℝ)*(V:ℝ)/8≤a.h.natAbs → (M:ℝ)*(V:ℝ)/8≤a.h'.natAbs →
    a.h.natAbs≤M*V → a.h'.natAbs≤M*V →
    let s := (g.a:ℝ)/g.b; let t := (g.A:ℝ)/g.B
    0≤s → s≤11/12 → 0≤t → t≤11/12 → 1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
    let j := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a j; let y := Y g n root a j
    let A := 8*(N.size:ℝ)^11*x.width; let B' := 8*(N.size:ℝ)^11*y.width
    |x.center|≤A/2 → |y.center|≤B'/2 →
    let price := MainInternalSpectralPair.price g n root
    (∀P : ℕ,0<P → P≤parentAt idx rowData N →
      (workScale N+rootScale N*levelY e')/10≤15*log A-33*log ((a.h.natAbs:ℝ)*price)-15*log (P:ℝ)) →
    (∀P : ℕ,0<P → P≤parentAt idx rowData N →
      (workScale N+rootScale N*levelY e')/10≤15*log B'-33*log ((a.h'.natAbs:ℝ)*price)-15*log (P:ℝ)) →
    ∀ (o o' : Mode (parentExp idx rowData N) e' ω ω0),
    ∃G : Grid (a.h.natAbs*root.k.natAbs),∃G' : Grid (a.h'.natAbs*root.k.natAbs),
    let r := exp (-(printedMeshCost N 100 (fieldDegree idx N)))
    let d := ref o.ask ⌊A⌋₊ a.h.natAbs
    let d' := ref o'.ask ⌊B'⌋₊ a.h'.natAbs
    let f := SinglePointResidual.read o.ask a.h.natAbs N G.J 2 G.X G.r
    let f' := SinglePointResidual.read o'.ask a.h'.natAbs N G'.J 2 G'.X G'.r
    let W := SignedPhysicalPlane.bound o.ask N ⌊A⌋₊ a.h.natAbs A₀ (power 2048) (32*257*L N)
    let W' := SignedPhysicalPlane.bound o'.ask N ⌊B'⌋₊ a.h'.natAbs A₀ (power 2048) (32*257*L N)
    G.X=A ∧ G'.X=B' ∧ G.r=r ∧ G'.r=r ∧
    G.J=radialCount A r (A/(((2^exponent idx rowData N:ℕ):ℝ)^(256:ℝ))) ∧
    G'.J=radialCount B' r (B'/(((2^exponent idx rowData N:ℕ):ℝ)^(256:ℝ))) ∧
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (o.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d) ∧
    (o'.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d') ∧
    (∀m,|f m|≤1 ∧ |f' m|≤1) ∧
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a f f')|≤74*(W*W')*(D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
  obtain ⟨K,k0,data⟩:=PhysicalAuxiliaryVolumeCore.complete rh grh (profile idx rowData) (calibrated rh grh late row) ω ω0
  refine ⟨K,k0,?_⟩
  filter_upwards [data] with N field
  intro g n root a form
  exact field g n root a form

end PhysicalLateAuxiliaryVolume
#print axioms PhysicalLateAuxiliaryVolume.complete
