module

public import OriginalPhysicalSetupPool
public import CenteredFieldUniqueness

@[expose] public section

/-! Astra 6.2. The binary seeds in the original tuple are the outputs
of the deterministic degree-specific searches, and their centered
integer anchors are determined on each original rational draw. -/
noncomputable section
namespace OriginalPhysicalSetupSelected
open Filter Real Polynomial
open FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthOwnRationalPopulation IntegerInputScales ActualFieldDegree
open FifthIncomingNormalization (M)
open AuxiliaryPrintedProfile AuxiliaryPrintedScales
open OriginalPhysicalSetupPool
open PrivateVirtualUniform (indicator)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

structure Seeds (N n m : ℕ) where
  mainBinary : (ZMod 2)[X]
  auxBinary : (ZMod 2)[X]
  mainFound : PhysicalBinarySeed.search (n+2)=some mainBinary
  auxFound : PhysicalBinarySeed.search (m+2)=some auxBinary
  mainMonic : mainBinary.Monic
  auxMonic : auxBinary.Monic
  mainIrreducible : Irreducible mainBinary
  auxIrreducible : Irreducible auxBinary
  mainDegree : mainBinary.natDegree=n+2
  auxDegree : auxBinary.natDegree=m+2
  mainBase : BaseFamily N n (M N) mainBinary
  auxBase : BaseFamily N m (height d N) auxBinary

theorem seeds (N n m : ℕ) (odd : Odd N) (mainFit : 4≤M N) (auxFit : 4≤height d N) :
    Nonempty (Seeds N n m) := by
  obtain ⟨b,bSearch,bMon,bDeg,bIr⟩ := PhysicalBinarySeed.search_complete (n+2) (by omega)
  obtain ⟨c,cSearch,cMon,cDeg,cIr⟩ := PhysicalBinarySeed.search_complete (m+2) (by omega)
  obtain ⟨main⟩ := centeredFamily N n (M N) mainFit odd b bIr bDeg
  obtain ⟨aux⟩ := centeredFamily N m (height d N) auxFit odd c cIr cDeg
  exact ⟨⟨b,c,bSearch,cSearch,bMon,cMon,bIr,cIr,bDeg,cDeg,main,aux⟩⟩

private theorem transportedForm {N n M : ℕ} {a b : (ZMod 2)[X]}
    (eq : a=b) (v : BaseFamily N n M b) (Q r : ℕ) :
    v.form Q r=(Eq.ndrec (motive:=fun b=>BaseFamily N n M b) v eq.symm).form Q r := by
  subst b
  rfl

theorem uniqueMainForm {N n m Q r : ℕ} (u v : Seeds N n m) (large : 32≤M N)
    (q : Q∈fieldPrimes (M N)) (o : r∈offsets (M N)) : u.mainBase.form Q r=v.mainBase.form Q r := by
  have eq : u.mainBinary=v.mainBinary := Option.some.inj (u.mainFound.symm.trans v.mainFound)
  let casted : BaseFamily N n (M N) u.mainBinary := Eq.ndrec (motive:=fun b=>BaseFamily N n (M N) b) v.mainBase eq.symm
  have same : v.mainBase.form Q r=casted.form Q r := transportedForm eq v.mainBase Q r
  exact (CenteredFieldUniqueness.baseAgreement u.mainBase casted large q o).trans same.symm

theorem uniqueAuxForm {N n m Q r : ℕ} (u v : Seeds N n m) (large : 32≤height d N)
    (q : Q∈fieldPrimes (height d N)) (o : r∈offsets (height d N)) :
    u.auxBase.form Q r=v.auxBase.form Q r := by
  have eq : u.auxBinary=v.auxBinary := Option.some.inj (u.auxFound.symm.trans v.auxFound)
  let casted : BaseFamily N m (height d N) u.auxBinary := Eq.ndrec (motive:=fun b=>BaseFamily N m (height d N) b) v.auxBase eq.symm
  have same : v.auxBase.form Q r=casted.form Q r := transportedForm eq v.auxBase Q r
  exact (CenteredFieldUniqueness.baseAgreement u.auxBase casted large q o).trans same.symm

theorem actual (rh : RiemannHypothesis) (K : ℝ) (positive : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N] [Nontrivial (ZMod N)], Odd N →
    ∀ n m : ℕ,n+2=mainDegree N → m+2=degree d N →
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    ∃ choose : Seeds N n m,
    joined (FifthIncomingPublic.originalSampler N large sp) (AuxiliaryActualRootLaw.sampler N large)
      (M N) (height d N) (n+2) (m+2) N.size
      (fun a as=>indicator ((execute (physical (N:=N) choose.mainBase.form)
        (physical (N:=N) choose.auxBase.form) a as).failedFlag=true))≤exp (-(K*H N)) := by
  filter_upwards [OriginalPhysicalSetupPool.original rh K positive,fieldAndWidthTop.1.eventually_ge_atTop 4,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 4]
    with N budget mainFit auxFit
  intro ne ntr odd n m dn dm large sp
  obtain ⟨chosen⟩ := seeds N n m odd mainFit auxFit
  exact ⟨chosen,budget odd n m dn dm chosen.mainMonic chosen.mainDegree chosen.auxMonic
    chosen.auxDegree chosen.mainBase chosen.auxBase large sp⟩

end OriginalPhysicalSetupSelected
#print axioms OriginalPhysicalSetupSelected.actual
#print axioms OriginalPhysicalSetupSelected.uniqueMainForm
#print axioms OriginalPhysicalSetupSelected.uniqueAuxForm
