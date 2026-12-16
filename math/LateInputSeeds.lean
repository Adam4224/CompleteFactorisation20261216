module

public import LateOpenedFieldColumns
public import LateAuxiliaryPrimeUniform
public import PhysicalRoughInputEpoch
public import PhysicalPrintedProbeWidths

@[expose] public section

/-! Astra 6.2. The deterministic binary searches realize the limiting
parameters on every eligible rough input. The coprime split is used
only to analyse the private classes. -/
noncomputable section
namespace LateInputSeeds
open Filter Real FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (du fieldHeight fieldDegree first)
open LateOpenedFieldColumns (Seed)
open ActualFieldDegree (rounding)
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 3800000

structure Instance (k N : ℕ) where
  u : ℕ
  v : ℕ
  prod : u*v=N
  hu : Fact (2<u)
  hv : Fact (2<v)
  nz : NeZero (u*v)
  cop : u.Coprime (3*v)
  n : ℕ
  m : ℕ
  dn : n+2=mainDegree (u*v)
  dm : m+2=fieldDegree k (u*v)
  main : Seed (u*v) n (M (u*v))
  aux : Seed (u*v) m (fieldHeight k (u*v))
  mainFound : PhysicalBinarySeed.search (n+2)=some main.binary
  auxFound : PhysicalBinarySeed.search (m+2)=some aux.binary
  large : 64≤(u*v).size
  env : 0<envSize (M (u*v))
  pool : 0<envSize (fieldHeight k (u*v))

private theorem seed (N n h : ℕ) (odd : Odd N) (fit : 4≤h) :
    ∃ s : Seed N n h,PhysicalBinarySeed.search (n+2)=some s.binary := by
  obtain ⟨g,found,monic,degree,irr⟩:=PhysicalBinarySeed.search_complete (n+2) (by omega)
  obtain ⟨B⟩:=centeredFamily N n h fit odd g irr degree
  exact ⟨⟨g,monic,irr,degree,B⟩,found⟩

theorem live {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → ¬N.Prime →
    (¬∃b e : ℕ,1<b ∧ 1<e ∧ b^e=N) → Nonempty (Instance k N) := by
  have lt' : 12≤k:=by omega
  have auxTop := AuxiliaryFieldGeometry.heightTop (du k) (LateAuxiliaryDensity.scalePos lt' (first k)).2.1
  have mainTop:=FifthOwnRationalPopulation.fieldAndWidthTop.1
  filter_upwards [mainTop.eventually_ge_atTop 4,auxTop.eventually_ge_atTop 4,
    mainTop.eventually (SamplingPrimeTilt.positiveSupports rh),LateAuxiliaryPrimeUniform.supports rh lt',
    FifthOwnSeparated.coefficientPrices] with N mf af env pool prices
  intro gt cop odd composite pow
  obtain ⟨u,v,e,gu,gv,split⟩:=KalaiAdaptiveTranscript.split_after_preprocessing N gt cop composite pow
  subst N
  let n:=mainDegree (u*v)-2
  let m:=fieldDegree k (u*v)-2
  have dn : n+2=mainDegree (u*v):=Nat.sub_add_cancel ((by decide : 2≤3).trans (rounding _).2.1)
  have dm : m+2=fieldDegree k (u*v):=Nat.sub_add_cancel ((by decide : 2≤3).trans (rounding _).2.1)
  obtain ⟨S,found⟩:=seed (u*v) n _ odd mf
  obtain ⟨T,auxFound⟩:=seed (u*v) m _ odd af
  exact ⟨⟨u,v,rfl,⟨gu⟩,⟨gv⟩,⟨by omega⟩,split,n,m,dn,dm,S,T,found,auxFound,prices.1,env,pool⟩⟩
end LateInputSeeds
set_option linter.hashCommand false in
#print axioms LateInputSeeds.live
