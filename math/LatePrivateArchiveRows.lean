module

public import LatePrivateRowTrace
public import LatePrivatePhysicalPoints
public import LatePrivatePhysicalParity
public import LateUniformProbeFamily
public import LateMatrixAllowance
public import NativeObservedArchive
import all PrivatePhysicalColumns

@[expose] public section

/-! Astra 6.2. The actual late private rows feed the fixed public
archive. A retained slot is traced through its verified numerical
factor list, and uses the probe tuple of the very same opened field. -/
noncomputable section
namespace LatePrivateArchiveRows

open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M y)
open NativeInitializedField NativeMixedLedger
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (fromMain proposals)
open LateAddressedSlots (ArrayBook tapes)
open MainPrivateStoppedDriver MainPrivateQuotaRun MainPrivateScreenScan
open MainPrivateGenusLimit (Rough)
open MainParentChildIncidences (tapeForm)
open MainPrivateObservedLedger KalaiCompositeRow KalaiCompositeHalving
open NativeLateMainJointLaw (Tape law accepted)
open PhysicalArchiveHigh (normSum)
open FifthSourcePublicRow (publicColumn)
open scoped Classical Topology
open private zeroColumn from PrivatePhysicalColumns
set_option maxRecDepth 31000
set_option maxHeartbeats 18500000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 200000

abbrev MainDraw (k N n : ℕ) (large : 64≤N.size) (env : 0<envSize (M N)) :=
  {z : Tape // z∈(law k N (M N) (n+2) large env).support}

theorem actual {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)],u*v=N → Rough N →
    ∀(n m s : ℕ) (S : Seed (u*v) n (M (u*v))) (large : 64≤(u*v).size) (env : 0<envSize (M (u*v)))
      (z : MainDraw k (u*v) n large env),accepted (N:=u*v) S.base.form z.val →
    ∀aux : Fin s→Proposal (u*v) m,
    let P:=fromMain S large env z
    let native:=proposals P aux
    ∀(out : LateUniformProbeFamily.Tuple native),
    let F:=LateUniformProbeFamily.family native out
    let X:=LatePrivateRowTrace.engine k (u*v) n P.Q P.r P.base P.tape (F.bad none)
    ∀(raw : ℕ) (caps : Caps) (coins : ArrayBook k X raw) (I : Classes u v) (ends : Fin raw→Classes u v)
      (pivots : NativeObservedArchive.PivotRows s),
    let L:=recorded raw caps (tapes X coins) I ends
    let A:=NativeObservedArchive.archive L pivots
    ∀ i : Fin A.privateRows.length,
      NativeMixedPrepared.Archive.RowData A F (.inl i)
        (A.target (NativeObservedArchive.observedValue L) (.inl i)) ∧
      LateMatrixAllowance.high F (LateAuxiliarySchedule.baseCut k (u*v))
        (A.record (.inl i)) none := by
  filter_upwards [LatePrivatePhysicalWord.actual late,LatePrivatePhysicalPoints.actual late,
    LatePrivatePhysicalParity.allRows late,LateInternalGuard.cutoff] with N rowWords points parity ycap
  intro u v hu hv eq rough
  subst N
  intro n m s S large env z valid aux P native out F X raw caps coins I ends pivots L A i
  have pr : u*v>0 := Nat.mul_pos (by have h:=hu.out;omega) (by have h:=hv.out;omega)
  letI : NeZero (u*v) := ⟨pr.ne'⟩
  let slot := L.retained.get i
  have mem : slot∈L.retained := List.get_mem _ i
  have trace : (slot.1,slot.2)∈(recorded raw caps (tapes X coins) I ends).retained := by
    change (slot.1,slot.2)∈L.retained
    simpa only [Prod.eta] using mem
  obtain ⟨st,ready,bits,done⟩ := LatePrivateRowTrace.retained X coins caps I ends slot.1 slot.2 trace
  let f:=S.base.form z.val.1.1 z.val.1.2
  let bad:=F.bad none
  have ret : LatePrivatePhysicalSearch.physicalRun k (u*v) n z.val.1.1 z.val.1.2 f z.val.2 bad st.factors bits=.row slot.2 := done
  have proofRet := ret
  rw [LatePrivatePhysicalSearch.runMatches] at proofRet
  have data := rowWords rough n S.base large env z.val z.property valid
    (canonical (ends slot.1)).norm st ready bad bits slot.2 proofRet
  have boxed := points n z.val.1.1 z.val.1.2 f z.val.2 bad (canonical (ends slot.1)).norm st ready bits slot.2 ret
  have lead : (tapeForm z.val.1.1 z.val.1.2 f z.val.2) (Fin.last (n+2))∣bad :=
    NativeSylvesterGood.lead_dvd P 1
  have fields := parity rough n S.base large env z.val z.property valid
    (canonical (ends slot.1)).norm st ready bad bits slot.2 lead proofRet
  constructor
  · refine ⟨?_, data.2.1, fun w hw a ha=>(data.2.2.2 w hw a ha).1, ?_, ?_⟩
    · have idRet : slot.1∈L.retainedIDs :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨slot,mem,rfl⟩)
      have seen := (recorded_ids raw caps (tapes X coins) I ends).2 idRet
      obtain ⟨obs,atLog,value⟩ := NativeObservedArchive.value_seen L slot.1 seen
      have exactObs := MainPrivateObservedLedger.observed_value (start raw caps (tapes X coins) I)
        (canonical ∘ ends) atLog
      change PrivateWordProduct.value (u*v) z.val.1.1 z.val.1.2 slot.2 =
        NativeObservedArchive.observedValue L slot.1
      rw [data.2.2.1,value,exactObs]
      rfl
    · intro w hw a ha _T q
      exact LateUniformProbeFamily.normBelow native out none q a.point (boxed w hw a ha)
    · intro w hw a ha pe hp
      obtain ⟨pp,size,_⟩ := (data.2.2.2 w hw a ha).2 pe hp
      exact ⟨pp,rough _ pp (size.trans ycap)⟩
  · intro p pp above good
    have active : LatePrivateCutoffs.base k (u*v)<p := by rwa [LatePrivateCutoffs.base_eq]
    exact ⟨fun s=>zeroColumn _ _ (fun w hw=>(fields w hw p pp active good).1 s),
      zeroColumn _ _ (fun w hw=>(fields w hw p pp active good).2)⟩

end LatePrivateArchiveRows
set_option linter.hashCommand false in
#print axioms LatePrivateArchiveRows.actual
