module

public import LateRecursiveSourceTree
public import LatePrivateSourceCoverage

@[expose] public section

/-! Astra 6.2. A supported limiting main field supplies enough genuinely represented private classes on the exact five recursively clean masks. -/
noncomputable section
namespace LatePrivateRepresentedSupply
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedRational (lowEdge)
open MainRoutedSchedule (Bands route)
open NativeLateMainJointLaw (Tape accepted law)
open NativeLateMainRootTape (originalSampler)
open LateMainSourceFirstStep (Child address)
open LateMainSourceCleanPoint (Bad fails)
open LateMainSourceCleanBand (fraction)
open LateMainSourceAllOctaves (octaves)
open LateRecursiveTree (tree)
open PrivateWindowPopulations PrivateWindowMinimum
open MainPrivateGenusLimit (Rough)
open MainPrivateSharedDraw KalaiClassLaw
open FiniteExpectation OriginalFieldLaw
open FifthIncomingPublic (BaseFamily)
open scoped Classical Topology BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 6400000

def descendants {k N n : ℕ} (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (i : Fin 5) :
    Bad (fun q : Child k N i=>q.val) := fun q=>tree (k:=k) large f N.size.size (route i) (address q)

theorem physical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀pos : 0<N,∀[NeZero N],Odd N → Rough N → ∀n,n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) b) (large : 64≤N.size) (env : 0<envSize (M N)),
    let P:=law k N (M N) (n+2) large env
    let K:=conditioned P (accepted (N:=N) F.form)
    let bad:=descendants (k:=k) large F.form
    let absent:=fun (w : Bool) (z : Tape)=>MainPhysicalPrivateQuota.misses pos (KalaiOuterAcceptance.scale_covers N)
      (represented (LatePrivateSourceCoverage.mask w large F.form bad z)) η
    P.prob (absent false)≤(D N)^(-2*B N) ∧ K.prob (absent true)≤(D N)^(-2*B N) := by
  filter_upwards [LatePrivateSourceCoverage.actual late rh grh η ep,LateRecursiveTreePrice.cumulative late rh grh,
    LateInternalDepths.all late] with N core mass levels
  intro pos nz odd rough n dn b irr mon bd F large env P _K bad _absent
  apply core pos odd rough n dn irr mon bd F large env bad
  intro i
  exact (LateRecursiveSourceTree.childTotal i (levels (route i)).2 (originalSampler k N large) F.form
    (tree (k:=k) large F.form N.size.size (route i))).le.trans (mass odd rough n dn irr mon bd F large env (route i))

end LatePrivateRepresentedSupply
set_option linter.hashCommand false in
#print axioms LatePrivateRepresentedSupply.physical
