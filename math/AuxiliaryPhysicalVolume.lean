module

public import AuxiliaryCellCalibration
public import AuxiliaryGaussianTail
public import OriginalMainPhysicalVolume
public import PhysicalAuxiliaryVolumeCore

@[expose] public section

/-! Astra 6.2. Signed physical coefficient volume at the twenty printed auxiliary rows. -/
noncomputable section
namespace AuxiliaryPhysicalVolume
open Filter Real Finset IntegerInputScales OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry OriginalUniformGaussianEnvelope
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalGeometricCells PhysicalSignedPartition PhysicalPointTest SignedPhysicalScore
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rootIdentity)
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryPrintedEndpoint
open AuxiliaryDividedAnchors AuxiliarySignedScales
open scoped Topology Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 4600000

theorem leftAxisRadius (N n : ℕ) (g : BinaryCoefficientLaw.Geometry)
    (root : CoefficientPhaseLattice.Root g n) (a : PhysicalCoefficientGrid.Input g n root)
    (j : Fin root.k.natAbs) (degree : n+2=ActualFieldDegree.degree d N) (draw : g.σ=(noise N:ℝ)) :
    let axis := PhysicalCoefficientGrid.X g n root a j
    outer d N root.q.natAbs a.h.natAbs g.b.natAbs ((g.a:ℝ)/g.b)=8*(N.size:ℝ)^11*axis.width ∧
    axis.step=((a.h.natAbs*root.k.natAbs:ℕ):ℝ) :=
  PhysicalAuxiliaryVolumeCore.leftAxisRadius d N n g root a j degree draw

theorem rightAxisRadius (N n : ℕ) (g : Geometry) (root : Root g n) (a : Input g n root)
    (j : Fin root.k.natAbs) (degree : n+2=ActualFieldDegree.degree d N) (draw : g.σ=(noise N:ℝ)) :
    let y := Y g n root a j
    outer d N root.q.natAbs a.h'.natAbs g.B.natAbs ((g.A:ℝ)/g.B)=8*(N.size:ℝ)^11*y.width ∧
      y.step=((a.h'.natAbs*root.k.natAbs:ℕ):ℝ) :=
  PhysicalAuxiliaryVolumeCore.rightAxisRadius d N n g root a j degree draw

private def profile (R : Row) : PhysicalAuxiliaryVolumeCore.Profile:=
  ⟨d,value R.width,parentExp R,exponent R,ratio R⟩

private theorem calibrated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    PhysicalAuxiliaryVolumeCore.Valid (profile R):=by
  refine ⟨constants.1,by norm_num [profile,d,delta,units,OneNorm.Auxiliary.scale,OneNorm.Auxiliary.degreeScale],
    (realRow row).1,?_,?_,?_,?_,?_⟩
  · change ratio R/3+1/1000≤966/1000
    linarith only [(ratioBounds row).2.1]
  · filter_upwards [AuxiliarySignedScales.scales row] with N z
    exact ⟨z.1,z.2.2.1,z.2.2.2.1⟩
  · exact AuxiliaryCellCalibration.parameters rh grh row
  · exact AuxiliaryCellCalibration.radial rh row
  · exact AuxiliaryCellCalibration.bandFloor rh grh row

/-- The progression input below is supplied by `AuxiliarySignedScales.priced`
on both actual tagged points. -/
theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {rowData : Row}
    (row : rowData∈table) (ω : ℝ) (ω0 : 0<ω) :
    ∃A₀ : ℝ,0≤A₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∀(g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root)
      (form : PhysicalCommonContent.FieldForm g n root a),
    let V := alphabet d (value rowData.width) N
    let M := height d N
    let e' := exponent rowData N
    n+2=degree d N → g.σ=(noise N:ℝ) → g.width=(V:ℝ) →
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
    (∀P : ℕ,0<P → P≤parentCap rowData N →
      (workScale N+rootScale N*levelY e')/10≤15*log A-33*log ((a.h.natAbs:ℝ)*price)-15*log (P:ℝ)) →
    (∀P : ℕ,0<P → P≤parentCap rowData N →
      (workScale N+rootScale N*levelY e')/10≤15*log B'-33*log ((a.h'.natAbs:ℝ)*price)-15*log (P:ℝ)) →
    ∀ (o o' : Mode (parentExp rowData N) e' ω ω0),
    ∃G : Grid (a.h.natAbs*root.k.natAbs),∃G' : Grid (a.h'.natAbs*root.k.natAbs),
    let r := exp (-(printedMeshCost N 100 (degree d N)))
    let d := ref o.ask ⌊A⌋₊ a.h.natAbs
    let d' := ref o'.ask ⌊B'⌋₊ a.h'.natAbs
    let f := SinglePointResidual.read o.ask a.h.natAbs N G.J 2 G.X G.r
    let f' := SinglePointResidual.read o'.ask a.h'.natAbs N G'.J 2 G'.X G'.r
    let W := SignedPhysicalPlane.bound o.ask N ⌊A⌋₊ a.h.natAbs A₀ (power 2048) (32*257*L N)
    let W' := SignedPhysicalPlane.bound o'.ask N ⌊B'⌋₊ a.h'.natAbs A₀ (power 2048) (32*257*L N)
    G.X=A ∧ G'.X=B' ∧ G.r=r ∧ G'.r=r ∧
    G.J=radialCount A r (A/(((2^exponent rowData N:ℕ):ℝ)^(256:ℝ))) ∧
    G'.J=radialCount B' r (B'/(((2^exponent rowData N:ℕ):ℝ)^(256:ℝ))) ∧
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (o.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d) ∧
    (o'.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d') ∧
    (∀m,|f m|≤1 ∧ |f' m|≤1) ∧
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a f f')|≤74*(W*W')*(D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
  obtain ⟨K,k0,data⟩:=PhysicalAuxiliaryVolumeCore.complete rh grh (profile rowData) (calibrated rh grh row) ω ω0
  refine ⟨K,k0,?_⟩
  filter_upwards [data] with N field
  intro g n root a form
  exact field g n root a form

end AuxiliaryPhysicalVolume
#print axioms AuxiliaryPhysicalVolume.complete
