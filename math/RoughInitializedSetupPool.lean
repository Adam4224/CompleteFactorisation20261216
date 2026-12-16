module

public import RoughInitializedSetupPacket
import all OriginalRationalFieldExecution

@[expose] public section

/-! The ordered auxiliary pool uses the same returned fair suffix at
each reached slot. The literal pool law integrates unvisited packets
with constant payoff after rejection or an early proper factor. -/
noncomputable section
namespace RoughInitializedSetupPool
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open scoped Classical
open private tapeLive from OriginalRationalFieldExecution
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def prepend {N : ℕ} {A : Type*} (a : A) : Outcome N (List A)→Outcome N (List A)
  | .failed => .failed
  | .factor d hd => .factor d hd
  | .row rest => .row (a::rest)

def reader {N : ℕ} {A : Type*} (slot : Reader (Outcome N A)) : ℕ→Reader (Outcome N (List A))
  | 0 => .done (.row [])
  | s+1 => slot.bind fun result=>match result with
    | .failed => .done .failed
    | .factor d hd => .done (.factor d hd)
    | .row a => (reader slot s).bind fun rest=>.done (prepend a rest)

def run {N : ℕ} {A : Type*} (slot : List Bool→Option (Outcome N A×List Bool)) :
    ℕ→List Bool→Option (Outcome N (List A)×List Bool)
  | 0,bits => some (.row [],bits)
  | s+1,bits => (slot bits).bind fun (result,rest)=>match result with
    | .failed => some (.failed,rest)
    | .factor d hd => some (.factor d hd,rest)
    | .row a => (run slot s rest).map fun (tail,last)=>(prepend a tail,last)

theorem read_eq {N : ℕ} {A : Type*} (slot : Reader (Outcome N A))
    (cursor : List Bool→Option (Outcome N A×List Bool)) (agrees : ∀bits,slot.read bits=cursor bits)
    (s : ℕ) (bits : List Bool) : (reader slot s).read bits=run cursor s bits := by
  induction s generalizing bits with
  | zero => rfl
  | succ s ih =>
    rw [reader,execute_bind,agrees,run]
    cases cursor bits with
    | none => rfl
    | some r =>
      obtain ⟨out,rest⟩ := r
      cases out with
      | failed => rfl
      | factor _ _ => rfl
      | row a =>
        simp only [Option.bind_some,execute_bind,ih]
        cases run cursor s rest with
        | none => rfl
        | some pair => cases pair; rfl

def evaluated {N : ℕ} {A Packet : Type*} (slot : Packet→Outcome N A) : List Packet→Outcome N (List A)
  | [] => .row []
  | t::ts => match slot t with
    | .failed => .failed
    | .factor d hd => .factor d hd
    | .row a => prepend a (evaluated slot ts)

open FifthWindowCase (Sampler)
open OriginalFieldLaw

private theorem one_const (sampler : Sampler) (M d b : ℕ) (c : ℝ) :
    PhysicalRationalEarlyLaw.one sampler M d b (fun _=>c)=c := by
  letI : Nonempty (PhysicalRationalBits.PrimeBits M) := ⟨fun _=>false⟩
  letI : Nonempty (PhysicalRationalBits.OffsetBits M) := ⟨fun _=>false⟩
  letI : Nonempty (MainInternalChildLoop.Tape (PhysicalRationalBits.PrimeBits M) (b^3)) := tapeLive _
  letI : Nonempty (MainInternalChildLoop.Tape (PhysicalRationalBits.OffsetBits M) (b^2)) := tapeLive _
  unfold PhysicalRationalEarlyLaw.one
  simp only [FifthWindowCase.vectorConst]
  exact PrivateVirtualUniform.avg_const _

private theorem pool_const (sampler : Sampler) (M d b s : ℕ) (c : ℝ) :
    PhysicalRationalEarlyLaw.pool sampler M d b s (fun _=>c)=c := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [PhysicalRationalEarlyLaw.pool]
    simp_rw [ih]
    exact one_const sampler M d b c

theorem mean_eq {N M d b : ℕ} {A : Type*} (sampler : Sampler) (slot : Reader (Outcome N A))
    (packet : PhysicalRationalGcd.Packet M b→Outcome N A)
    (law : ∀ f : Outcome N A→ℝ,slot.mean f=
      PhysicalRationalEarlyLaw.one sampler M d b (fun t=>f (packet t)))
    (s : ℕ) (pay : Outcome N (List A)→ℝ) :
    (reader slot s).mean pay=
      PhysicalRationalEarlyLaw.pool sampler M d b s (fun ts=>pay (evaluated packet ts)) := by
  induction s generalizing pay with
  | zero => rfl
  | succ s ih =>
    rw [reader,mean_bind,law,PhysicalRationalEarlyLaw.pool]
    apply congrArg (PhysicalRationalEarlyLaw.one sampler M d b)
    funext t
    cases h : packet t with
    | failed => simpa only [h,evaluated,Reader.mean] using
        (pool_const sampler M d b s (pay .failed)).symm
    | factor divisor proper => simpa only [h,evaluated,Reader.mean] using
        (pool_const sampler M d b s (pay (.factor divisor proper))).symm
    | row a => simpa only [h,evaluated,mean_bind,Reader.mean,Function.comp_apply] using! ih (pay ∘ prepend a)

open RoughInitializedSetupPacket (Accepted finish)

theorem auxiliary_mean {N k m : ℕ} [NeZero N] (large : 64≤N.size)
    (test : ℕ→Bool) (base : ℕ→ℕ→FieldIncidences.Form (m+2))
    (pay : Outcome N (List (Accepted m))→ℝ) :
    (reader (RoughInitializedSetupPacket.reader (N:=N) (M:=LateAuxiliarySchedule.fieldHeight k N)
      (b:=N.size) (σ:=AuxiliaryPrintedScales.noise N) test base) N.size).mean pay=
      PhysicalRationalEarlyLaw.pool (AuxiliaryActualRootLaw.sampler N large)
        (LateAuxiliarySchedule.fieldHeight k N) (m+2) N.size N.size (fun ts=>
          pay (evaluated (fun t=>finish base (RoughRationalPacketPrefix.evaluated test t.words) t.coeffs) ts)) :=
  mean_eq _ _ _ (RoughInitializedSetupPacket.auxiliary_mean (k:=k) large test base) _ pay

end RoughInitializedSetupPool

set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPool.read_eq
set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPool.mean_eq
set_option linter.hashCommand false in
#print axioms RoughInitializedSetupPool.auxiliary_mean
