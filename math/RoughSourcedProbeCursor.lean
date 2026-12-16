module

public import RoughFieldProbeComposition

@[expose] public section

/-! The setup proof attaches support to already computed records. The
numeric continuation reads the returned probe family on the unused suffix. -/
noncomputable section
namespace RoughSourcedProbeCursor
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records Reached)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {k N n m : ℕ} [NeZero N] (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
  (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
  (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N))
  (pool : 0<envSize (fieldHeight k N))
  (widths : ∀i : NativeMixedLedger.FieldSlot N.size,
    NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)

abbrev main := RoughSetupDataCursor.main (k:=k) test S
abbrev auxiliary := RoughSetupDataCursor.auxiliary (k:=k) test T
abbrev initial := RoughSetupDataCursor.run (k:=k) test S T

theorem trace {bits tail : List Bool} {p : Records n m}
    (ret : initial test S T bits=some (.row p,tail)) :
    ∃ rest,main (k:=k) test S bits=some (.row p.1,rest) ∧
      RoughInitializedSetupPool.run (auxiliary test T) N.size rest=some (.row p.2,tail) := by
  obtain ⟨head,rows⟩ := p
  unfold initial RoughSetupDataCursor.run at ret
  cases first : main (k:=k) test S bits with
  | none => simp [first] at ret
  | some x =>
    obtain ⟨a,rest⟩ := x
    cases a with
    | failed => simp [first] at ret
    | factor _ _ => simp [first] at ret
    | row f =>
      cases next : RoughInitializedSetupPool.run (auxiliary test T) N.size rest with
      | none => simp [first,next] at ret
      | some y =>
        obtain ⟨a,last⟩ := y
        cases a with
        | failed => simp [first,next] at ret
        | factor _ _ => simp [first,next] at ret
        | row fs =>
          have eq : some ((.row (f,fs) : Outcome N (Records n m)),last)=some (.row (head,rows),tail) := by
            simpa only [first,Option.bind_some,next,Option.map] using ret
          have both := Option.some.inj eq
          have fields := Outcome.row.inj (congrArg Prod.fst both)
          have h : f=head := congrArg Prod.fst fields
          have hs : fs=rows := congrArg Prod.snd fields
          have e : last=tail := congrArg Prod.snd both
          subst f
          subst fs
          subst last
          refine ⟨rest,?_,?_⟩
          · rfl
          · exact next

structure Certificate (p : Records n m) : Prop where
  size : p.2.length=N.size
  mainSupport : RoughReachedSetupData.tape p.1∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support
  mainField : PhysicalFieldSetup.run (N:=N) p.1.Q p.1.r (S.base.form p.1.Q p.1.r) p.1.coefficients=.row p.1.field
  auxSupport : ∀a∈p.2,Nonempty {z : LateOpenedFamilyBudget.AuxDraw k N m jp pool //
    z.val=RoughReachedSetupData.tape a}
  auxField : ∀a∈p.2,PhysicalFieldSetup.run (N:=N) a.Q a.r (T.base.form a.Q a.r) a.coefficients=.row a.field

include correct in
theorem certify {bits tail : List Bool} {p : Records n m}
    (ret : initial test S T bits=some (.row p,tail)) : Certificate S T large jp env pool p := by
  obtain ⟨rest,first,next⟩ := trace test S T ret
  obtain ⟨len,reachable⟩ := RoughSetupDataCursor.all_reached (auxiliary test T) N.size next
  refine ⟨len,RoughReachedSetupData.main_supported (k:=k) test correct S.base.form large env first,
    RoughReachedSetupData.actual_checked test S.base.form first,?_,?_⟩
  · intro a member
    obtain ⟨_,_,seen⟩ := reachable a member
    exact RoughReachedSetupData.auxiliary_supported (k:=k) test correct T.base.form jp pool seen
  · intro a member
    obtain ⟨_,_,seen⟩ := reachable a member
    exact RoughReachedSetupData.actual_checked test T.base.form seen

def data (p : Records n m) (ok : Certificate S T large jp env pool p) : LateOpenedProbePayoff.Data k N n m :=
  let ordered (i : Fin N.size) := p.2.get (Fin.cast ok.size.symm i)
  RoughReachedSetupData.data S T large jp env pool p.1 ordered ok.mainSupport
    (fun i=>ok.auxSupport (ordered i) (List.get_mem _ (Fin.cast ok.size.symm i))) ok.mainField widths

theorem erasure (p : Records n m) (ok : Certificate S T large jp env pool p) :
    (data S T large jp env pool widths p ok).main=S ∧
    (data S T large jp env pool widths p ok).auxSeed=T ∧
    (data S T large jp env pool widths p ok).z.val=RoughReachedSetupData.tape p.1 ∧
    LateUniformOpenedProbes.auxiliaryDraws (data S T large jp env pool widths p ok).aux=
      p.2.map RoughReachedSetupData.raw ∧
    (data S T large jp env pool widths p ok).auxResult=.row (p.2.map Accepted.field) := by
  let ordered (i : Fin N.size) := p.2.get (Fin.cast ok.size.symm i)
  have member (i : Fin N.size) : ordered i∈p.2 := List.get_mem _ (Fin.cast ok.size.symm i)
  have listEq : List.ofFn ordered=p.2 := by
    apply List.ext_get
    · simpa only [List.length_ofFn] using ok.size.symm
    · intro i hi hj
      rw [List.get_ofFn]; rfl
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · change List.ofFn (fun i=>RoughReachedSetupData.raw (ordered i))=_
    simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map RoughReachedSetupData.raw) listEq
  · have out := RoughReachedSetupData.actual_auxiliary S T large jp env pool p.1 ordered ok.mainSupport
      (fun i=>ok.auxSupport (ordered i) (member i)) ok.mainField widths (fun i=>ok.auxField (ordered i) (member i))
    have fields : List.ofFn (fun i=>(ordered i).field)=p.2.map Accepted.field := by
      simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map Accepted.field) listEq
    exact out.trans (congrArg Outcome.row fields)

abbrev Phase (α : Type*) := Option (α × List Bool)

def probeStage {α : Type*} (failed : α) (p : Records n m) (ok : Certificate S T large jp env pool p)
    (after : (D : LateOpenedProbePayoff.Data k N n m)→D.Probes→List Bool→Phase α)
    (bits : List Bool) : Phase α :=
  let D := data S T large jp env pool widths p ok
  (RoughProbeFamilyReader.runCursor D.P test correct bits).bind fun (out,tail)=>
    out.elim (some (failed,tail)) (fun table=>after D table tail)

def dispatchReached {α : Type*} (failed : α) (found : {a : ℕ // 1<a ∧ a<N ∧ a∣N} → α)
    (bits : List Bool) (onRow : ∀ p tail, initial (k:=k) test S T bits=some (.row p,tail) → Phase α) :
    Phase α :=
  match reached : initial test S T bits with
  | none => none
  | some (.failed,tail) => some (failed,tail)
  | some (.factor a h,tail) => some (found ⟨a,h⟩,tail)
  | some (.row p,tail) => onRow p tail reached

def dispatch {α : Type*} (failed : α) (found : {a : ℕ // 1<a ∧ a<N ∧ a∣N} → α)
    (after : (D : LateOpenedProbePayoff.Data k N n m)→D.Probes→List Bool→Phase α)
    (bits : List Bool) : Phase α :=
  dispatchReached test S T failed found bits fun p tail seen=>
    probeStage test correct S T large jp env pool widths failed p
      (certify test correct S T large jp env pool seen) after tail

abbrev readTable := probeStage test correct S T large jp env pool widths false
abbrev run := dispatch test correct S T large jp env pool widths false (fun _=>true)

theorem capture (p : Records n m) (ok : Certificate S T large jp env pool p)
    (after : (D : LateOpenedProbePayoff.Data k N n m)→D.Probes→List Bool→Option (Bool×List Bool))
    (next : (D : LateOpenedProbePayoff.Data k N n m)→D.Probes→Reader Bool)
    (agrees : ∀D t bits,(next D t).read bits=after D t bits) (bits : List Bool) :
    let D := data S T large jp env pool widths p ok
    (match D.auxResult with
      | .failed => Reader.done false
      | .factor _ _ => Reader.done true
      | .row _ => (RoughProbeFamilyReader.run D.P test correct).bind fun o=>o.elim (.done false) (next D)).read bits=
      readTable test correct S T large jp env pool widths p ok after bits := by
  let D := data S T large jp env pool widths p ok
  have ret : D.auxResult=.row (p.2.map Accepted.field) := (erasure S T large jp env pool widths p ok).2.2.2.2
  change (match D.auxResult with
    | .failed => Reader.done false
    | .factor _ _ => Reader.done true
    | .row _ => (RoughProbeFamilyReader.run D.P test correct).bind fun o=>o.elim (.done false) (next D)).read bits=_
  rw [ret,execute_bind,RoughProbeFamilyReader.run_read]
  unfold readTable probeStage
  change _=(RoughProbeFamilyReader.runCursor D.P test correct bits).bind fun (o,tail)=>
    o.elim (some (false,tail)) (fun table=>after D table tail)
  cases RoughProbeFamilyReader.runCursor D.P test correct bits with
  | none => rfl
  | some x =>
    obtain ⟨o,tail⟩ := x
    cases o with
    | none => rfl
    | some table => exact agrees D table tail

theorem original_pay_at {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
    (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
    (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v)))
    (pool : 0<envSize (fieldHeight k (u*v)))
    (widths : ∀i : NativeMixedLedger.FieldSlot (u*v).size,
      NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v))
    (p : Records n m) (ok : Certificate S T large jp env pool p) :
    let D := data S T large jp env pool widths p ok
    LateStoppedFactorRate.rawPay S T large jp env pool widths
      (LateUniformOpenedProbes.trip D.z.val) (LateUniformOpenedProbes.auxiliaryDraws D.aux)=
      LateOpenedProbePayoff.mean D := by
  let D := data S T large jp env pool widths p ok
  change LateOriginalRationalTape.extend large jp env pool (LateOriginalFactorRate.pay S T large jp env pool widths)
    (LateUniformOpenedProbes.trip D.z.val) (LateUniformOpenedProbes.auxiliaryDraws D.aux)=LateOpenedProbePayoff.mean D
  rw [LateOriginalRationalTape.extend_at]
  have accepted : NativeLateMainJointLaw.accepted (N:=u*v) S.base.form D.z.val := D.mainOK
  rw [LateOriginalFactorRate.pay,dif_pos accepted]; rfl

end RoughSourcedProbeCursor

set_option linter.hashCommand false in
#print axioms RoughSourcedProbeCursor.erasure
set_option linter.hashCommand false in
#print axioms RoughSourcedProbeCursor.run
set_option linter.hashCommand false in
#print axioms RoughSourcedProbeCursor.capture
set_option linter.hashCommand false in
#print axioms RoughSourcedProbeCursor.original_pay_at
