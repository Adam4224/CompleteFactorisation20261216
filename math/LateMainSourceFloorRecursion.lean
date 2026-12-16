module

public import LateMainSourceFloorChildren

@[expose] public section

/-! Astra 6.2. The executable decoder throughout an actual main source and all reached children. -/
noncomputable section
namespace LateMainSourceFloorRecursion
open Finset FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule (sourceWidth)
open MainRoutedSchedule (route)
open MainParentChildIncidences (tapeForm)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open LateMainSourceSearch (Address)
open LatePrivatePhysicalSearch (Coins)
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000
theorem actual (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) (pp : 0<p)
    (fit : LateInternalFloorMachine.Fit k N Q r) (box : 16≤M N*sourceWidth k N i) :
    ∃ E : Equiv.Perm (Address k N i p Q r (Coins k N Q r i)),∀ bits,
      LateMainSourceFloor.run k N i n p Q r f xs fieldBad (descend k N n Q r f xs fieldBad i) bits =
        LateMainSourceSearch.run k N i n p Q r f xs fieldBad
          (LatePrivatePhysicalSearch.physicalDescend k N n Q r f xs fieldBad i) (E bits) := by
  let R:=LateInternalExecutedRecognition.internal k N n Q r (tapeForm Q r f xs)
  obtain ⟨E,agree⟩:=launchCoupled R fieldBad fit N.size.size (route i)
  let old : ∀q : ℕ,ZMod q → Coins k N Q r i→Outcome N Word := LatePrivatePhysicalSearch.physicalDescend k N n Q r f xs fieldBad i
  let new : ∀q : ℕ,ZMod q → Coins k N Q r i→Outcome N Word := descend k N n Q r f xs fieldBad i
  obtain ⟨P,top⟩:=LateMainSourceFloor.coupled k N i n p Q r f xs fieldBad new pp fit.Qdraw fit.rdraw box
  obtain ⟨S,child⟩:=childPermutation k N i n p Q r f xs fieldBad old new E agree
  exact ⟨P.trans S,fun bits=>(top bits).trans (child (P bits))⟩

end LateMainSourceFloorRecursion
set_option linter.hashCommand false in
#print axioms LateMainSourceFloorRecursion.actual
