module

public import PrivateWordProduct
public import RoutedExecutedSignedProduct
public import RoutedPrivateFactorSearch

@[expose] public section

/-! Astra 6.2. With the public Q-unit guard in effect, the returned
prime powers, rational corrections and field occurrences evaluate to the
actual private norm on the original routed source execution. -/
noncomputable section
namespace PrivatePhysicalProduct
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainRoutedSchedule
open OriginalMainLocalCount (fieldForm)
open MainPrivateScreenReports (State launchable cutoff)
open PrivateFactorSearchLoop (slot)
open PrivateWindowMinimum (represented)
open PrivateWordProduct (Records)
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem returned : ∀ᶠ N : ℕ in atTop,∀(n : ℕ)[NeZero N](A : OriginalMainLocalCount.BaseFamily N n),
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) → ∀xs : List (Option ℤ),
    ∀(a : ℕ)(st : State a),launchable N st → ∀(bad : ℤ)(reserve : ℚ)(t : RoutedPrivateFactorSearch.RowTape N Q r reserve st.factors)
      (ws : Records),RoutedPrivateFactorSearch.run N n A Q r xs bad reserve st.factors t=.row ws →
       ws.map Prod.fst=st.factors ∧ PrivateWordProduct.units N Q r ws ∧ PrivateWordProduct.value N Q r ws=(a:ZMod N) := by
  filter_upwards [RoutedExecutedSignedProduct.onTag] with N signed
  intro n inst A rough Q hQ r hr qU xs a st ready bad reserve t ws result
  let T:=RoutedPrivateFactorSearch.TagTape N Q r reserve
  let f:=fun p (x : T p)=>(RoutedPhysicalSearch.search N n A (slot N p) p Q r xs bad reserve x).2
  have each (pe : ℕ×ℕ) (h : pe∈st.factors) (x : T pe.1) (w : MainInternalRequestLoop.Word)
      (ret : f pe.1 x=.row w) :
      (∀atom∈w,IsUnit (FifthRationalLedger.evalAtom N Q r atom)) ∧
      FifthRationalLedger.rationalValue N Q w*FifthRationalLedger.fieldValue N Q r w=(pe.1:ZMod N) := by
    have mem : pe.1∈st.primes := List.mem_toFinset.mpr (List.mem_map.mpr ⟨pe,h,rfl⟩)
    have tag:=PrivateFactorSearchLoop.slotTagged (ready.2 _ mem)
    exact signed n A (slot N pe.1) pe.1 Q r xs bad reserve x w tag rough hQ hr qU ret
  obtain ⟨ok,v⟩:=PrivateWordProduct.actual Q r T f st.factors t ws each result
  exact ⟨RoutedPrivateFactorSearch.exactFactors N n A Q r xs bad reserve st.factors t ws result,
    ok,ready.1 ▸ v⟩

end PrivatePhysicalProduct
