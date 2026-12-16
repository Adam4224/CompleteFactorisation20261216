module

public import LatePrivateArchiveRows
public import LateOpenedAuxiliaryRows
public import LateCertifiedMatrix

@[expose] public section

/-! Astra 6.2. The late coded square-root action uses the actual
stopped row slots and mapped auxiliary returns. The two archive halves
supply the same weighted high columns and observed target values. -/
noncomputable section
namespace LatePhysicalRetainedMatrix

open Filter Finset NativeInitializedField NativeMixedLedger NativeObservedArchive
open FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open MainPrivateGenusLimit (Rough)
open LateAuxiliarySchedule (fieldHeight baseCut)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (fromMain fromAux proposals AuxDraw)
open LateUniformOpenedProbes (auxiliaryDraws)
open LatePrivateArchiveRows (MainDraw)
open LateAddressedSlots (ArrayBook tapes)
open MainPrivateStoppedDriver MainPrivateQuotaRun KalaiCompositeHalving KalaiCompositeRow
open MainPrivateEpochProbability (ReplySuccess)
open PhysicalPublicAction (mass)
open FifthSignedSourceWord (correction)
open MainInternalRequestLoop (Word)
open scoped Classical Topology NumberField
set_option maxRecDepth 31000
set_option maxHeartbeats 21000000
set_option synthInstance.maxSize 5200
set_option synthInstance.maxHeartbeats 230000

theorem marked {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],u*v=N → Rough N →
    ∀(n m s : ℕ) (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v)))
      (z : MainDraw k (u*v) n large env) (vAux : Fin s→AuxDraw k (u*v) m jp pool),
    NativeLateMainJointLaw.accepted (N:=u*v) S.base.form z.val →
    let P:=fromMain S large env z
    let native:=proposals P (fun i=>fromAux T jp pool (vAux i))
    ∀ (out : LateUniformProbeFamily.Tuple native) (good : LateUniformProbeFamily.Good native out),
    let F:=LateUniformProbeFamily.family native out
    ∀ (G : NativeMixedPrepared.Family.Guards F) (B : NativeMixedPrepared.Family.ProbeBook F),
    let X:=LatePrivateRowTrace.engine k (u*v) n P.Q P.r P.base P.tape (F.bad none)
    let raw:=LatePrivateCutoffs.raw k (u*v)
    let caps:=LatePrivateCutoffs.caps k (u*v) (LatePrivateColumnBudget.pages F k)
    ∀(pre : ArrayBook k X raw) (I : Classes u v) (ends : Fin raw→Classes u v),
    let L:=recorded raw caps (tapes X pre) I ends
    L.result=.rows →
    ∀(bits : LateAuxiliaryRoutedPivot.Book (j:=k) (N:=u*v) (auxiliaryDraws vAux).get L)
      (rows : LateOpenedAuxiliaryRows.RawRows vAux),
      LateAuxiliaryRoutedPool.execute (j:=k) (N:=u*v) T.base.form (auxiliaryDraws vAux)
        (LateOpenedAuxiliaryRows.bad vAux T) L bits=.row rows →
    let pivots:=(LateOpenedAuxiliaryRows.archive vAux L rows).pivotRows
    let usable:=LateUniformProbeFamily.usable native out good
    (105/128:ℝ)≤mass (LateCertifiedMatrix.action k F G B usable L pivots) ReplySuccess := by
  have late' : 12≤k := by omega
  filter_upwards [LatePrivateArchiveRows.actual late,LateOpenedAuxiliaryRows.actual late'] with N main aux
  intro u v hu hv nz eq rough
  subst N
  intro n m s S T large jp env pool z vAux accept P native out good F G B X raw caps pre I ends L reached bits rows ret pivots usable
  let A:=NativeObservedArchive.archive L pivots
  let val:=NativeObservedArchive.observedValue L
  have onPrivate := main u v rfl rough n m s S large env z accept (fun i=>fromAux T jp pool (vAux i))
    out raw caps pre I ends pivots
  have onAux := aux rough n m s raw P T jp pool vAux out L val bits rows ret
  have rowsFit : EvalRows F L pivots := by
    intro r
    cases r with
    | inl i => exact (onPrivate i).1
    | inr i => exact onAux.row i
  have highs : ∀r : A.Row,LateMatrixAllowance.high F (baseCut k (u*v)) (A.record r) (A.origin r) := by
    intro r
    cases r with
    | inl i => exact (onPrivate i).2
    | inr i => exact onAux.high i
  obtain ⟨pu,seen⟩ := recorded_ids raw caps (tapes X pre) I ends
  have count := MainPrivateRecordedRows.row_count caps (tapes X pre) I ends reached
  have filled : L.retained.length=2^Nat.clog 2 (8*LatePrivateColumnBudget.pages F k) := by
    change (L.retained.map Prod.fst).toFinset.card=caps.rows at count
    rw [List.toFinset_card_of_nodup pu,List.length_map] at count
    exact count
  have entry (pe : ℕ×ℕ) (i : Fin s) (W : Word) (mem : (pe,i,W)∈pivots) :
      pe.2=1 ∧ ∀q,baseCut k (u*v)<q →
      (PrintedPublicMatrixLayout.exponentVector ((W.map (correction (slotID (some i)))).flatten) (.prime q):ZMod 2)=
        if q=pe.1 then 1 else 0 := by
    have tag := onAux.tags _ mem
    rcases pe with ⟨p,e⟩
    change e=1 at tag
    subst e
    refine ⟨rfl,fun q above=>?_⟩
    simpa only [NativePhysicalExponents.sparse,NativePhysicalExponents.entries,Nat.cast_one,one_mul,
      Prod.mk.eta,List.map_id',List.append_nil] using onAux.signed ((p,1),i,W) mem q above
  have badNZ (i : FieldSlot s) : F.bad i≠0 := NativeSylvesterNonzero.bad_ne_zero (native i) one_ne_zero
  exact LateCertifiedMatrix.marked k F G B usable L pivots ⟨pu,onAux.unique,rowsFit,seen,filled⟩
    badNZ onAux.listed highs entry

end LatePhysicalRetainedMatrix
set_option linter.hashCommand false in
#print axioms LatePhysicalRetainedMatrix.marked
