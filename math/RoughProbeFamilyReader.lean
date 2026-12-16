module

public import RoughProbeTrialReader
public import LateUniformProbeFamily
import all OriginalRationalFieldExecution

@[expose] public section

/-! Ordered fail-fast probe assembly uses fresh bits at the reached
entries. Its mean equals the literal dependent table law, including
failed proposal caps and failed field returns. -/
noncomputable section
namespace RoughProbeFamilyReader
open FairStoppedSuffix FairStoppedSuffix.Reader NativeInitializedField NativeMixedLedger
open scoped Classical
open private uniformPair from OriginalRationalFieldExecution
set_option maxHeartbeats 3500000
set_option maxRecDepth 19000
set_option synthInstance.maxSize 5000

local notation "avg" => OriginalRationalFieldExecution.uniform

private def splitFin (m : ℕ) (A : Fin (m+1)→Type) :
    (∀i,A i) ≃ A 0×(∀i : Fin m,A i.succ) where
  toFun f := (f 0,fun i=>f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by funext i; exact Fin.cases rfl (fun _=>rfl) i
  right_inv p := by cases p; rfl

private def splitOption (m : ℕ) (A : Option (Fin m)→Type) :
    (∀i,A i) ≃ A none×(∀i : Fin m,A (some i)) where
  toFun f := (f none,fun i=>f (some i))
  invFun p := fun i=>match i with | none=>p.1 | some j=>p.2 j
  left_inv f := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

def seq : (m : ℕ) → {S : Fin m→Type} → (∀i,Reader (Option (S i))) → Reader (Option (∀i,S i))
  | 0,_,_ => .done (some (fun i=>Fin.elim0 i))
  | m+1,_,drawAt => (drawAt 0).bind fun a=>match a with
    | none => .done none
    | some head => (seq m (fun i=>drawAt i.succ)).bind fun tail=>
      .done (tail.map (Fin.cases head))

def seqCursor : (m : ℕ) → {S : Fin m→Type} →
    (∀i,List Bool→Option (Option (S i)×List Bool)) → List Bool→Option (Option (∀i,S i)×List Bool)
  | 0,_,_,bits => some (some (fun i=>Fin.elim0 i),bits)
  | m+1,_,drawAt,bits => (drawAt 0 bits).bind fun (a,tail)=>match a with
    | none => some (none,tail)
    | some head => (seqCursor m (fun i=>drawAt i.succ) tail).map fun (rest,last)=>
        (rest.map (Fin.cases head),last)

theorem seq_read : ∀ (m : ℕ) {S : Fin m→Type} (read : ∀i,Reader (Option (S i)))
    (cursor : ∀i,List Bool→Option (Option (S i)×List Bool))
    (_agrees : ∀i bits,(read i).read bits=cursor i bits) (bits : List Bool),
    (seq m read).read bits=seqCursor m cursor bits := by
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro S read cursor agrees bits
    rw [seq,execute_bind,agrees,seqCursor]
    cases cursor 0 bits with
    | none => rfl
    | some out =>
      obtain ⟨result,tail⟩ := out
      cases result with
      | none => rfl
      | some head =>
        simp only [Option.bind_some,execute_bind,ih (fun i=>read i.succ)
          (fun i=>cursor i.succ) (fun i=>agrees i.succ)]
        cases seqCursor m (fun i=>cursor i.succ) tail with
        | none => rfl
        | some pair => cases pair; rfl

theorem seq_mean : ∀ (m : ℕ) {A S : Fin m→Type} [∀i,Fintype (A i)] [∀i,Nonempty (A i)],
    ∀(read : ∀i,Reader (Option (S i))) (draw : ∀i,A i→Option (S i))
      (_law : ∀i (f : Option (S i)→ℝ),(read i).mean f=avg (fun t=>f (draw i t)))
      (pay : Option (∀i,S i)→ℝ),
    (seq m read).mean pay=avg (fun t : ∀i,A i=>pay (NativeProbeOrderedAssembly.seq m (fun i=>draw i (t i)))) := by
  intro m
  induction m with
  | zero =>
    intro A S _ _ read draw _law pay
    exact (PrivateVirtualUniform.avg_const (A:=∀i,A i) (pay (some (fun i=>Fin.elim0 i)))).symm
  | succ m ih =>
    intro A S _ _ read draw law pay
    let pack := (splitFin m A).symm
    have book := PhysicalRationalBits.uniformEquiv pack
      (fun t=>pay (NativeProbeOrderedAssembly.seq (m+1) (fun i=>draw i (t i))))
    rw [seq,mean_bind,law,←book]
    rw [uniformPair (fun (a : A 0) (tail : ∀i : Fin m,A i.succ)=>
      pay (NativeProbeOrderedAssembly.seq (m+1) (fun i=>draw i (pack (a,tail) i))))]
    apply congrArg avg
    funext a
    have reachedHead (t : ∀i : Fin m,A i.succ) : pack (a,t) 0=a := rfl
    have reachedTail (t : ∀i : Fin m,A i.succ) (i : Fin m) : pack (a,t) i.succ=t i := rfl
    cases h : draw 0 a with
    | none =>
      simpa only [h,reachedHead,NativeProbeOrderedAssembly.seq,Reader.mean] using!
        (PrivateVirtualUniform.avg_const (A:=∀i : Fin m,A i.succ) (pay none)).symm
    | some head =>
      simp only [h,reachedHead,reachedTail,NativeProbeOrderedAssembly.seq,mean_bind,Reader.mean]
      rw [ih (fun i=>read i.succ) (fun i=>draw i.succ) (fun i=>law i.succ)]
      apply congrArg avg
      funext t
      cases NativeProbeOrderedAssembly.seq m (fun i => draw i.succ (t i)) <;> rfl

def optionSeq (m : ℕ) {S : Option (Fin m)→Type} (read : ∀i,Reader (Option (S i))) :
    Reader (Option (∀i,S i)) :=
  (read none).bind fun a=>match a with
    | none => .done none
    | some head => (seq m (fun i=>read (some i))).bind fun tail=>
      .done (tail.map (fun t i=>match i with | none=>head | some j=>t j))

def optionCursor (m : ℕ) {S : Option (Fin m)→Type}
    (read : ∀i,List Bool→Option (Option (S i)×List Bool)) (bits : List Bool) :
    Option (Option (∀i,S i)×List Bool) :=
  (read none bits).bind fun (a,tail)=>match a with
  | none => some (none,tail)
  | some head => (seqCursor m (fun i=>read (some i)) tail).map fun (rest,last)=>
      (rest.map (fun t i=>match i with | none=>head | some j=>t j),last)

theorem option_read (m : ℕ) {S : Option (Fin m)→Type} (read : ∀i,Reader (Option (S i)))
    (cursor : ∀i,List Bool→Option (Option (S i)×List Bool))
    (agrees : ∀i bits,(read i).read bits=cursor i bits) (bits : List Bool) :
    (optionSeq m read).read bits=optionCursor m cursor bits := by
  rw [optionSeq,execute_bind,agrees,optionCursor]
  cases cursor none bits with
  | none => rfl
  | some out =>
    obtain ⟨result,tail⟩ := out
    cases result with
    | none => rfl
    | some head =>
      simp only [Option.bind_some,execute_bind,seq_read m (fun i=>read (some i))
        (fun i=>cursor (some i)) (fun i=>agrees (some i))]
      cases seqCursor m (fun i=>cursor (some i)) tail with
      | none => rfl
      | some pair => cases pair; rfl

theorem option_mean (m : ℕ) {A S : Option (Fin m)→Type} [∀i,Fintype (A i)] [∀i,Nonempty (A i)]
    (read : ∀i,Reader (Option (S i))) (draw : ∀i,A i→Option (S i))
    (law : ∀i (f : Option (S i)→ℝ),(read i).mean f=avg (fun t=>f (draw i t))) (pay : Option (∀i,S i)→ℝ) :
    (optionSeq m read).mean pay=
      avg (fun t : ∀i,A i=>pay (NativeProbeOrderedAssembly.optionSeq m (fun i=>draw i (t i)))) := by
  let pack := (splitOption m A).symm
  have book := PhysicalRationalBits.uniformEquiv pack
    (fun t=>pay (NativeProbeOrderedAssembly.optionSeq m (fun i=>draw i (t i))))
  rw [optionSeq,mean_bind,law,←book]
  rw [uniformPair (fun (a : A none) (tail : ∀i : Fin m,A (some i))=>
    pay (NativeProbeOrderedAssembly.optionSeq m (fun i=>draw i (pack (a,tail) i))))]
  apply congrArg avg
  funext a
  have reachedHead (t : ∀i : Fin m,A (some i)) : pack (a,t) none=a := rfl
  have reachedTail (t : ∀i : Fin m,A (some i)) (i : Fin m) : pack (a,t) (some i)=t i := rfl
  cases h : draw none a with
  | none =>
    simpa only [h,reachedHead,NativeProbeOrderedAssembly.optionSeq,Reader.mean] using!
      (PrivateVirtualUniform.avg_const (A:=∀i : Fin m,A (some i)) (pay none)).symm
  | some head =>
    simp only [h,reachedHead,reachedTail,NativeProbeOrderedAssembly.optionSeq,mean_bind,Reader.mean]
    rw [seq_mean m (fun i=>read (some i)) (fun i=>draw (some i)) (fun i=>law (some i))]
    apply congrArg avg
    funext t
    cases NativeProbeOrderedAssembly.seq m (fun i => draw (some i) (t i)) <;> rfl

def field {N n : ℕ} (P : Proposal N n) (w : ℕ) (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :
    Reader (Option (NativeProbeIdealField.Tuple P w)) :=
  seq (NativeProbeIdealField.count P) (fun _=>RoughProbeTrialReader.blockReader P w test correct)

def fieldCursor {N n : ℕ} (P : Proposal N n) (w : ℕ) (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :=
  seqCursor (NativeProbeIdealField.count P) (fun _=>RoughProbeTrialReader.blockCursor P w test correct)

theorem field_read {N n : ℕ} (P : Proposal N n) (w : ℕ) (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (bits : List Bool) : (field P w test correct).read bits=fieldCursor P w test correct bits :=
  seq_read _ _ _ (fun _=>RoughProbeTrialReader.block_read P w test correct) bits

theorem field_mean {N n : ℕ} (P : Proposal N n) (w : ℕ) (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
    (pay : Option (NativeProbeIdealField.Tuple P w)→ℝ) :
    (field P w test correct).mean pay=avg (fun t=>pay (NativeProbeLiteralField.run P w t)) := by
  letI : Nonempty (NativeProbeLiteralField.Raw P w) := ⟨RoughProbeTrialReader.unpack P w (fun _=>false)⟩
  unfold field
  rw [seq_mean _ _ (fun _=>NativeProbeLiteralField.executeBlock P w)
    (fun _=>RoughProbeTrialReader.block_mean P w test correct)]
  simp_rw [NativeProbeOrderedAssembly.seq_eq]; rfl

def run {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))
    (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) : Reader (Option (LateUniformProbeFamily.Tuple P)) :=
  optionSeq k (fun i=>field (P i) (LateUniformProbeFamily.width N) test correct)

def runCursor {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))
    (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :=
  optionCursor k (fun i=>fieldCursor (P i) (LateUniformProbeFamily.width N) test correct)

theorem run_read {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))
    (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (bits : List Bool) :
    (run P test correct).read bits=runCursor P test correct bits :=
  option_read _ _ _ (fun i=>field_read (P i) (LateUniformProbeFamily.width N) test correct) bits

theorem run_mean {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))
    (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) (pay : Option (LateUniformProbeFamily.Tuple P)→ℝ) :
    (run P test correct).mean pay=avg (fun t=>pay (LateUniformProbeFamily.run P t)) := by
  letI (i : FieldSlot k) : Fintype (LateUniformProbeFamily.FieldTape P i) := LateUniformProbeFamily.fieldFinite P i
  letI (i : FieldSlot k) : Nonempty (LateUniformProbeFamily.FieldTape P i) :=
    NativeProbeLiteralField.tape_live (P i) (LateUniformProbeFamily.width N)
  unfold run
  rw [option_mean _ _ (fun i=>NativeProbeLiteralField.run (P i) (LateUniformProbeFamily.width N))
    (fun i=>field_mean (P i) _ test correct)]
  simp_rw [NativeProbeOrderedAssembly.option_eq]; rfl

end RoughProbeFamilyReader

set_option linter.hashCommand false in
#print axioms RoughProbeFamilyReader.run_mean
set_option linter.hashCommand false in
#print axioms RoughProbeFamilyReader.run_read
