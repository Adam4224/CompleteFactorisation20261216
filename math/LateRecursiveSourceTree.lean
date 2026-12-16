module

public import LateRecursiveTreePrice
public import LateMainSourceAllOctaves

@[expose] public section

/-! Astra 6.2. All five source routes select children in the same original field whose native recursion has just been priced. -/
noncomputable section
namespace LateRecursiveSourceTree
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry
open LateInternalPhysicalExchange (Bad)
open MainRoutedSchedule (route)
open NativeLateMainRootTape LateRecursiveAccounting LateRecursiveTree MainPrintedCapPartition
open LateMainSourceFirstStep (Child address)
open LateMainSourceAllOctaves (octaves)
open LateMainSourceCleanBand (fraction)
open NativeLateMainJointLaw (law accepted)
open OriginalFieldLaw FiniteExpectation
open MainPrivateGenusLimit (Rough)
open FifthIncomingPublic (BaseFamily markedMean)
open scoped Classical Topology BigOperators
set_option maxRecDepth 21000
set_option maxHeartbeats 8200000

theorem childTotal {k N n : ℕ} (i : Fin 5) (cap : levelBits k N (route i+1)≤upper k N)
    (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Bad k N) :
    (∑q : Child k N i,markedMean (q:=q.val) u (M N) f (fun Q r s xs=>if bad (address q) Q r s xs then 1 else 0)/(q.val:ℝ))=
      total (levelBits k N (route i+1)) u f bad := by
  let S:=LateMainSourceFirstStep.children k N i
  have sub : S=PrimeCharacteristic.primes (2^lower k N) (childCeiling k N i) := by
    have high : childCeiling k N i≤2^upper k N := Nat.pow_le_pow_right (by decide) cap
    ext p
    simp only [S,LateMainSourceFirstStep.children,pool,PrimeCharacteristic.primes,mem_filter,mem_Ioc]
    exact ⟨fun h=>⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,fun h=>⟨⟨⟨h.1.1,h.1.2.trans high⟩,h.2⟩,h.1.2⟩⟩
  rw [total,bandMass,←show S=PrimeCharacteristic.primes (2^lower k N) (2^levelBits k N (route i+1)) from sub,
    ←sum_attach S (label u f bad),show (univ : Finset (Child k N i))=S.attach from univ_eq_attach _]
  apply sum_congr rfl
  intro q _
  simp only [label,dif_pos (mem_filter.mp q.property).1,MainPrintedDirectFailure.mass,address]
  rfl

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀n,n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) b) (large : 64≤N.size) (env : 0<envSize (M N)),
    let P:=law k N (M N) (n+2) large env
    let K:=conditioned P (accepted (N:=N) F.form)
    let bad:=fun (i : Fin 5) (q : Child k N i)=>tree (k:=k) large F.form N.size.size (route i) (address q)
    P.prob (fun z=>∃b∈octaves N,1/4<fraction false b.1 b.2 large F.form (bad b.1) z)≤(D N)^(-2*B N) ∧
    K.prob (fun z=>∃b∈octaves N,1/4<fraction true b.1 b.2 large F.form (bad b.1) z)≤(D N)^(-2*B N) := by
  filter_upwards [LateMainSourceAllOctaves.actual late rh grh,LateRecursiveTreePrice.cumulative late rh grh,
    LateInternalDepths.all late] with N sources paid levels
  intro nz odd rough n dn b irr mon bd F large env P _K bad
  apply sources odd rough n dn irr mon bd F large env bad
  intro i
  exact (childTotal i (levels (route i)).2 (originalSampler k N large) F.form
    (tree (k:=k) large F.form N.size.size (route i))).le.trans (paid odd rough n dn irr mon bd F large env (route i))

end LateRecursiveSourceTree
set_option linter.hashCommand false in
#print axioms LateRecursiveSourceTree.original
