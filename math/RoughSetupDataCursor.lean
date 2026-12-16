module

public import RoughReachedSetupData
public import RoughInitializedSetupPool
import all RoughInitializedSetupPool

@[expose] public section

/-! Trace every field in the completed auxiliary list to its own reached
slot. A main factor stops before the auxiliary pool. An auxiliary factor
stops before any probe is read. -/
noncomputable section
namespace RoughSetupDataCursor
open FifthIncoming
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open FairStoppedSuffix FairStoppedSuffix.Reader
open scoped Classical
open private pool_const from RoughInitializedSetupPool
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 5500

theorem all_reached {N : ℕ} {A : Type*} (slot : List Bool→Option (Outcome N A×List Bool))
    (s : ℕ) {bits tail : List Bool} {out : List A}
    (ret : RoughInitializedSetupPool.run slot s bits=some (.row out,tail)) :
    out.length=s ∧ ∀a∈out,∃ before after,slot before=some (.row a,after) := by
  induction s generalizing bits tail out with
  | zero =>
    have eq : []=out := Outcome.row.inj (congrArg Prod.fst (Option.some.inj ret))
    subst out
    simp
  | succ s ih =>
    unfold RoughInitializedSetupPool.run at ret
    cases first : slot bits with
    | none => simp [first] at ret
    | some x =>
      obtain ⟨head,rest⟩ := x
      cases head with
      | failed => simp [first] at ret
      | factor _ _ => simp [first] at ret
      | row a =>
        cases next : RoughInitializedSetupPool.run slot s rest with
        | none => simp [first,next] at ret
        | some y =>
          obtain ⟨last,bits'⟩ := y
          cases last with
          | failed => simp [first,next,RoughInitializedSetupPool.prepend] at ret
          | factor _ _ => simp [first,next,RoughInitializedSetupPool.prepend] at ret
          | row as =>
            have pair : some ((.row (a::as) : Outcome N (List A)),bits')=some (.row out,tail) := by
              simpa only [first,Option.bind_some,next,Option.map,RoughInitializedSetupPool.prepend] using ret
            have eq := Outcome.row.inj (congrArg Prod.fst (Option.some.inj pair))
            subst out
            obtain ⟨len,hit⟩ := ih next
            refine ⟨by simp [len],?_⟩
            intro x inside
            rcases List.mem_cons.mp inside with rfl|h
            · exact ⟨bits,rest,first⟩
            · exact hit x h

variable {k N n m : ℕ} [NeZero N] (test : ℕ→Bool) (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))

abbrev main := RoughInitializedSetupPacket.run (N:=N) (M:=M N) (b:=N.size)
  (σ:=NativeLateMainSchedule.sigma k N) test S.base.form

abbrev auxiliary := RoughInitializedSetupPacket.run (N:=N) (M:=fieldHeight k N) (b:=N.size)
  (σ:=AuxiliaryPrintedScales.noise N) test T.base.form

def combine (mainOut : Outcome N (Accepted n)) (other : Outcome N (List (Accepted m))) :
    Outcome N (Accepted n×List (Accepted m)) :=
  match mainOut with
  | .failed => .failed
  | .factor d hd => .factor d hd
  | .row head => match other with
    | .failed => .failed
    | .factor d hd => .factor d hd
    | .row rows => .row (head,rows)

def reader : Reader (Outcome N (Accepted n×List (Accepted m))) :=
  (RoughInitializedSetupPacket.reader (M:=M N) (b:=N.size) (σ:=NativeLateMainSchedule.sigma k N)
    test S.base.form).bind fun out=>match out with
  | .failed => .done .failed
  | .factor d hd => .done (.factor d hd)
  | .row head =>
    (RoughInitializedSetupPool.reader
      (RoughInitializedSetupPacket.reader (M:=fieldHeight k N) (b:=N.size) (σ:=AuxiliaryPrintedScales.noise N)
        test T.base.form) N.size).bind fun other=>.done (combine (.row head) other)

def run (bits : List Bool) : Option (Outcome N (Accepted n×List (Accepted m))×List Bool) :=
  (main (k:=k) test S bits).bind fun (h,rest)=>match h with
  | .failed => some (.failed,rest)
  | .factor d hd => some (.factor d hd,rest)
  | .row head => (RoughInitializedSetupPool.run (auxiliary test T) N.size rest).map fun (out,tail)=>
      ((match out with | .failed=>.failed | .factor d hd=>.factor d hd | .row rows=>.row (head,rows)),tail)

theorem read_eq (bits : List Bool) : (reader (k:=k) test S T).read bits=run (k:=k) test S T bits := by
  have first : (RoughInitializedSetupPacket.reader (N:=N) (M:=M N) (b:=N.size)
      (σ:=NativeLateMainSchedule.sigma k N) test S.base.form).read bits=main (k:=k) test S bits :=
    RoughInitializedSetupPacket.read_eq test S.base.form bits
  have other (bs : List Bool) : (RoughInitializedSetupPacket.reader (N:=N) (M:=fieldHeight k N) (b:=N.size)
      (σ:=AuxiliaryPrintedScales.noise N) test T.base.form).read bs=auxiliary (k:=k) test T bs :=
    RoughInitializedSetupPacket.read_eq test T.base.form bs
  rw [reader,execute_bind,first,run]
  cases main (k:=k) test S bits with
  | none => rfl
  | some x =>
    obtain ⟨out,rest⟩ := x
    cases out with
    | failed => rfl
    | factor _ _ => rfl
    | row head =>
      simp only [Option.bind_some,execute_bind]
      rw [RoughInitializedSetupPool.read_eq _ _ other]
      cases RoughInitializedSetupPool.run (auxiliary test T) N.size rest with
      | none => rfl
      | some y => cases y; rfl

theorem mean_eq (large : 64≤N.size) (pay : Outcome N (Accepted n×List (Accepted m))→ℝ) :
    (reader test S T).mean pay=PhysicalRationalEarlyLaw.one (NativeLateMainRootTape.originalSampler k N large)
      (M N) (n+2) N.size (fun t=>
        PhysicalRationalEarlyLaw.pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N) (m+2) N.size N.size
          (fun ts=>pay (combine
            (RoughInitializedSetupPacket.finish S.base.form (RoughRationalPacketPrefix.evaluated test t.words) t.coeffs)
            (RoughInitializedSetupPool.evaluated (fun a=>
              RoughInitializedSetupPacket.finish T.base.form (RoughRationalPacketPrefix.evaluated test a.words) a.coeffs) ts)))) := by
  rw [reader,mean_bind,RoughInitializedSetupPacket.main_mean (k:=k) large test S.base.form]
  apply congrArg (PhysicalRationalEarlyLaw.one (NativeLateMainRootTape.originalSampler k N large) (M N) (n+2) N.size)
  funext t
  cases h : RoughInitializedSetupPacket.finish S.base.form (RoughRationalPacketPrefix.evaluated (N:=N) test t.words) t.coeffs with
  | failed => simpa only [h,combine,Reader.mean] using
      (pool_const (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N) (m+2) N.size N.size (pay .failed)).symm
  | factor d proper => simpa only [h,combine,Reader.mean] using
      (pool_const (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N) (m+2) N.size N.size (pay (.factor d proper))).symm
  | row head =>
    simp only [h,mean_bind,Reader.mean]
    exact RoughInitializedSetupPool.auxiliary_mean (k:=k) large test T.base.form
      (fun out=>pay (combine (.row head) out))

theorem main_factor {d : ℕ} (proper : 1<d ∧ d<N ∧ d∣N) {bits tail : List Bool}
    (ret : main (k:=k) test S bits=some (.factor d proper,tail)) :
    run test S T bits=some (.factor d proper,tail) := by
  simp only [run,ret,Option.bind_some]

theorem auxiliary_factor {d : ℕ} (proper : 1<d ∧ d<N ∧ d∣N) {bits rest tail : List Bool}
    {head : Accepted n} (mainRet : main (k:=k) test S bits=some (.row head,rest))
    (auxRet : RoughInitializedSetupPool.run (auxiliary test T) N.size rest=some (.factor d proper,tail)) :
    run test S T bits=some (.factor d proper,tail) := by
  simp only [run,mainRet,Option.bind_some,auxRet,Option.map]

theorem actual_data (correct : ∀p,test p=true ↔ p.Prime)
    (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (widths : ∀i : NativeMixedLedger.FieldSlot N.size,
      NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)
    {bits tail : List Bool} {head : Accepted n} {rows : List (Accepted m)}
    (ret : run test S T bits=some (.row (head,rows),tail)) :
    ∃ D : LateOpenedProbePayoff.Data k N n m,
      D.z.val=RoughReachedSetupData.tape head ∧
      LateUniformOpenedProbes.auxiliaryDraws D.aux=rows.map RoughReachedSetupData.raw ∧
      D.auxResult=.row (rows.map Accepted.field) := by
  unfold run at ret
  cases first : main (k:=k) test S bits with
  | none => simp [first] at ret
  | some x =>
    obtain ⟨out,rest⟩ := x
    cases out with
    | failed => simp [first] at ret
    | factor _ _ => simp [first] at ret
    | row field =>
      cases next : RoughInitializedSetupPool.run (auxiliary test T) N.size rest with
      | none => simp [first,next] at ret
      | some y =>
        obtain ⟨maybe,last⟩ := y
        cases maybe with
        | failed => simp [first,next] at ret
        | factor _ _ => simp [first,next] at ret
        | row as =>
          have eq : some ((.row (field,as) : Outcome N (Accepted n×List (Accepted m))),last)=
              some (.row (head,rows),tail) := by
            simpa only [first,Option.bind_some,next,Option.map] using ret
          have pair := Outcome.row.inj (congrArg Prod.fst (Option.some.inj eq))
          have hm : field=head := congrArg Prod.fst pair
          have ha : as=rows := congrArg Prod.snd pair
          subst field
          subst as
          obtain ⟨len,reached⟩ := all_reached (auxiliary test T) N.size next
          let ordered (i : Fin N.size) : Accepted m := rows.get (Fin.cast len.symm i)
          have placed (i : Fin N.size) : ordered i∈rows := List.get_mem _ (Fin.cast len.symm i)
          have headOK := RoughReachedSetupData.actual_checked _ _ first
          have hs := RoughReachedSetupData.main_supported (k:=k) test correct S.base.form large env first
          have fieldOK (i : Fin N.size) : PhysicalFieldSetup.run (N:=N)
              (ordered i).Q (ordered i).r (T.base.form (ordered i).Q (ordered i).r)
              (ordered i).coefficients=.row (ordered i).field := by
            obtain ⟨_,_,seen⟩ := reached (ordered i) (placed i)
            exact RoughReachedSetupData.actual_checked _ _ seen
          have covered (i : Fin N.size) : Nonempty
              {a : LateOpenedFamilyBudget.AuxDraw k N m jp pool // a.val=RoughReachedSetupData.tape (ordered i)} := by
            obtain ⟨_,_,seen⟩ := reached (ordered i) (placed i)
            exact RoughReachedSetupData.auxiliary_supported (k:=k) test correct T.base.form jp pool seen
          let D := RoughReachedSetupData.data S T large jp env pool head ordered hs covered headOK widths
          have listEq : List.ofFn ordered=rows := by
            apply List.ext_get
            · simpa only [List.length_ofFn] using len.symm
            · intro i hi hj
              rw [List.get_ofFn]; rfl
          refine ⟨D,rfl,?_,?_⟩
          · change List.ofFn (fun i=>RoughReachedSetupData.raw (ordered i))=_
            simpa only [List.map_ofFn,Function.comp_def] using
              congrArg (List.map RoughReachedSetupData.raw) listEq
          · have h := RoughReachedSetupData.actual_auxiliary S T large jp env pool head ordered hs covered headOK widths fieldOK
            have fields : List.ofFn (fun i=>(ordered i).field)=List.map Accepted.field rows := by
              simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map Accepted.field) listEq
            exact h.trans (congrArg Outcome.row fields)

end RoughSetupDataCursor

set_option linter.hashCommand false in
#print axioms RoughSetupDataCursor.all_reached
set_option linter.hashCommand false in
#print axioms RoughSetupDataCursor.actual_data
set_option linter.hashCommand false in
#print axioms RoughSetupDataCursor.main_factor
set_option linter.hashCommand false in
#print axioms RoughSetupDataCursor.auxiliary_factor
set_option linter.hashCommand false in
#print axioms RoughSetupDataCursor.read_eq
set_option linter.hashCommand false in
#print axioms RoughSetupDataCursor.mean_eq
