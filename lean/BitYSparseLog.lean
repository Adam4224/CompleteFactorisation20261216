module

public import BitYSparseCapture
public import BitYSparseVolume

@[expose] public section

/-! Link the private capture and public queue to actual retained row
volumes. The two remaining local arguments concern individual returned
private and auxiliary words. -/
namespace BitYSparse
open LateOpenedProbePayoff (Data)
open ReachedEveryProbeTable (caps)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm pivot needed)
open BitPublicPivotCursor (draws)
open BitAuxiliaryNumberSchedule (mount)
open BitPublicSparseReserve (pack)
open BitPrivateInitializedSlot (columns)
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
open BitDirectPrivateSlots (Trial)
open BitFlagScan (scan walk record row peak)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))

def privateTrial : Trial N :=
  let Q := D.z.val.1.1
  let r := D.z.val.1.2
  let f := FifthSourcePairCase.fixed n Q r (D.main.base.c Q r) (D.main.base.e Q r)
  BitPrivateSinglePrime.single rh grh BitCantorBudgetedTrial.execute N Q r
    (BitPrivateNumberSchedule.top k N) (BitPrivateNumberSchedule.schedule k N)
    f D.z.val.2 (a none).bad

include known in
theorem captured (pos : 0<N) (bits : List Bool) {shared obs kept scalars}
    (hit : (BitPrivatePaidPublic.capture D a rh grh pos bits).1 =
      some (shared,.returned obs kept .rows scalars))
    (log : Returned (Raw (k:=k) (N:=N))) (read : readSlotsWith k N kept=some log) :
    log.length ≤ (caps D out).rows ∧ ∀ x∈log, Origin (privateTrial D rh grh a) x.2 := by
  let fuel := BitPrivateInitializedSlot.raw k N
  let draw := KalaiBinaryClassCursor.accepted rh grh N (BitPrivateCachedOutput.drawLimits N fuel)
  let cap := BitPrivateInitializedSlot.caps k N (columns k N n m a)
  let screen : BitPrivateDirectDriver.Screen N := fun _=>BitPrivatePaidScreen.mount D a rh grh pos
  have valid := run_valid (privateTrial D rh grh a) draw screen cap
    (fun _ c t x y z h=>slot_reply pos cap (BitPrivatePaidScreen.gate rh grh k N)
      D.z.val.1.1 D.z.val.1.2 (privateTrial D rh grh a) c t x z y h) fuel bits
    (shared,.returned obs kept .rows scalars) hit
  simp only [Valid,zero_add] at valid
  have capEq : cap=caps D out := by
    unfold cap
    rw [BitPrivateInitializedSlot.columns_eq pos D out a known,BitPrivateInitializedSlot.caps_eq pos]
  rw [capEq] at valid
  rw [BitPublicFinalCursor.readSlotsWith_value] at read
  have eq := read_slots kept log read
  constructor
  · have len := congrArg List.length eq
    simp only [List.length_map] at len
    exact len.le.trans valid.1
  · intro x hx
    have mem : x.2∈kept.map Prod.snd := eq ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,same⟩ := List.mem_map.mp mem
    exact same ▸ valid.2 y hy

abbrev fieldTrial (form : SourceForm D) :=
  BitPublicPaidPivot.fields rh grh 0 0 N (mount k N) (draws D) (BitPublicPivotCursor.memo form)
    (fun i=>(a (BitPublicPivotCursor.auxSlot D i)).bad)

abbrev PivotData := List ((ℕ×ℕ)×(Fin (draws D).length×Word))

theorem demand_label (log : Returned (Raw (k:=k) (N:=N))) (v : ℕ)
    (vol : ∀ x∈log,volume x.2≤v) {p : ℕ}
    (hp : p∈needed (k:=k) (N:=N) (mount k N) log) : 0<p ∧ p.size≤v := by
  rw [BitPublicPivotDebit.needed_value,BitPublicPivotCursor.demands] at hp
  have filtered := (List.mergeSort_perm _ _).mem_iff.mp ((List.destutter_sublist _ _).subset hp)
  obtain ⟨mem,high⟩ := List.mem_filter.mp filtered
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) (of_decide_eq_true high),?_⟩
  unfold RetainedPivotQueue.occurrences at mem
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp h
  obtain ⟨pe,he,rfl⟩ := List.mem_map.mp h
  have row := BitFlagScan.hit (vol x hx) hr
  have atom := BitFlagScan.hit (BitFlagScan.parts row).2 hw
  have label := BitFlagScan.hit (BitFlagScan.parts (BitFlagScan.parts atom).2).2 he
  exact (Nat.le_succ _).trans (BitFlagScan.parts label).1

theorem pivot_log (form : SourceForm D) (log : Returned (Raw (k:=k) (N:=N)))
    (bits tail : List Bool) (ws : PivotData D)
    (hit : (pivot D rh grh 0 (mount k N) a form (needed (k:=k) (N:=N) (mount k N) log) bits).2 =
      some (.row ws,tail))
    (v : ℕ) (vol : ∀ x∈log,volume x.2≤v) :
    (pack D ws).length ≤ log.length*v ∧ ∀ z∈pack D ws,z.1.2=1 ∧ 0<z.1.1 ∧ z.1.1.size≤v ∧
      ∃ i x y, (fieldTrial D rh grh a form z.1.1 x).2=some (.row (i,z.2.2),y) := by
  obtain ⟨len,seen⟩ := queue_rows 0 (fieldTrial D rh grh a form)
    (needed (k:=k) (N:=N) (mount k N) log) bits tail ws hit
  constructor
  · rw [pack,List.length_map,len]
    exact demand_count _ _ _ vol
  · intro z mem
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨one,mem,x,y,e⟩ := seen w hw
    have label := demand_label (k:=k) (N:=N) log v vol mem
    exact ⟨one,label.1,label.2,w.2.1,x,y,e⟩

theorem peak_le {α : Type} (f : α→BitFlagScan.Meter) (xs : List α) (b : ℕ)
    (floor : 3≤b) (room : ∀ x∈xs,(f x).bits≤b) : (peak f xs).1≤b := by
  induction xs with
  | nil => exact floor
  | cons x xs ih =>
    rw [peak]
    exact max_le (room _ List.mem_cons_self) (ih (fun y hy=>room _ (List.mem_cons_of_mem x hy)))

theorem cast_rows {u v : ℕ} (eq : u=v) (log : Returned u) (bound : ℕ)
    (h : ∀ x∈log,volume x.2≤bound) :
    let rows := cast (congrArg Returned eq) log
    rows.length=log.length ∧ ∀ x∈rows,volume x.2≤bound := by
  subst v
  exact ⟨rfl,h⟩

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.captured
set_option linter.hashCommand false in
#print axioms BitYSparse.pivot_log
