module

public import LatePrivatePhysicalSearchCode
public import LateMainSourceReturnedPoints
public import LateInternalReturnedCoordinates

@[expose] public section

/-! Astra 6.2. The actual private source words meet the common
deterministic coordinate width used in the public probe-table ledger. -/
noncomputable section
namespace LatePrivatePhysicalPoints
open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open MainPrivateScreenReports (State launchable)
open MainRoutedSchedule (Tagged route)
open MainParentChildIncidences (tapeForm)
open LatePrivatePhysicalSearch (Coins Addresses physicalRun runMatches descend)
open LatePrivateSourceList (Block source)
open LateInternalExecutedRecognition (internal)
open scoped Topology Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000

abbrev probeWidth (N : ℕ) : ℕ := 2^(2*N.size)

theorem actual {k : ℕ} (indexed : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(n Q r : ℕ) (f : FieldIncidences.Form (n+2))
      (xs : List (Option ℤ)) (fieldBad : ℤ) (a : ℕ) (st : State a),
    launchable N st → ∀(bits : Addresses k N Q r st.factors) (words : List ((ℕ×ℕ)×Word)),
    physicalRun k N n Q r f xs fieldBad st.factors bits=.row words →
    ∀record∈words,∀atom∈record.2,atom.point.1≤probeWidth N ∧ atom.point.2≤probeWidth N := by
  filter_upwards [NativeLateMainSchedule.actualGuards indexed,LateInternalReturnedCoordinates.launch indexed,
    eventually_gt_atTop (0:ℕ)] with N guards coords np
  intro n Q r f xs fieldBad a st ready bits words ret record mem
  rw [runMatches] at ret
  let ds:=descend k N n Q r f xs fieldBad
  obtain ⟨present,t,hit⟩:=LatePrivateSourceList.trace (Block k N Q r (Coins k N Q r))
    (source k N n Q r f xs fieldBad ds) st.factors bits ret record mem
  let p:=record.1.1
  let i:=PrivateFactorSearchLoop.slot N p
  have inPrimes : p∈st.primes := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) present)
  have tag : Tagged N i p := PrivateFactorSearchLoop.slotTagged (ready.2 p inPrimes)
  obtain ⟨_,s,band,_⟩:=tag
  have bound : NativeLateMainSchedule.sourceWidth k N i≤M N := by
    have h:=(guards i s band).widthPrime
    change _≤3*M N/4 at h
    omega
  have large : N≤probeWidth N := (Nat.lt_size_self N).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have width := bound.trans ((MainExecutedRationalGate.heightLe np).trans large)
  let F:=tapeForm Q r f xs
  let R:=internal k N n Q r F
  have known (q : ℕ) (s : ZMod q) (coins : Coins k N Q r i) (w : Word)
      (h : ds i q s coins=.row w) : ∀atom∈w,atom.point.1≤probeWidth N ∧ atom.point.2≤probeWidth N := by
    have hc := congrArg Prod.snd (LateInternalPhysicalMachine.launchMatches
      R fieldBad N.size.size (route i) q s coins ())
    exact coords R fieldBad N.size.size (route i) q s coins () w (hc.trans h)
  exact LateMainSourceReturnedPoints.actual i p Q r f xs fieldBad (ds i) _ width known t record.2 hit

end LatePrivatePhysicalPoints
set_option linter.hashCommand false in
#print axioms LatePrivatePhysicalPoints.actual
