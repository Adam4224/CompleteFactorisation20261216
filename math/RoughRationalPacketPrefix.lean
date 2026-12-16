module

public import FairKalaiIndex
public import PhysicalRationalClock
public import RoughDeterministicSeeds
public import BoundedNativeWord
import all OriginalRationalFieldExecution

@[expose] public section

/-! Decode a reached rational packet from the advancing fair cursor.
On a denominator gcd, the offset cursor has not yet been called. -/
noncomputable section
namespace RoughRationalPacketPrefix
open FairStoppedSuffix FairStoppedSuffix.Reader
open PhysicalRationalBits PhysicalRationalAffine GuardedPublicDependency
open MainInternalChildLoop (Tape Outcome)
open PhysicalFieldSetup (stopFailure)
open private uniformPair tapeLive from OriginalRationalFieldExecution
open scoped Classical BigOperators Polynomial

local notation "avg" => OriginalRationalFieldExecution.uniform
local notation "first" => OriginalRationalFieldExecution.first
abbrev Bits (k : ℕ) := NativeProbeFairBits.Bits k

def decode (k : ℕ) : KalaiExactCoin.Word k ≃ Bits k :=
  (KalaiExactCoin.binaryDecode k).trans (NativeProbeFairBits.decode k).symm

def readBits (k : ℕ) (w : List Bool) : Option (Bits k × List Bool) :=
  (KalaiExactCoin.readWord k w).map (fun out=>(decode k out.1,out.2))

def bitReader (k : ℕ) : Reader (Bits k) :=
  (FairKalaiIndex.word k).bind (fun t=>.done (decode k t))

theorem bit_read (k : ℕ) (w : List Bool) : (bitReader k).read w=readBits k w := by
  rw [bitReader,execute_bind,FairKalaiIndex.word_read]
  unfold readBits
  cases KalaiExactCoin.readWord k w with
  | none => rfl
  | some pair => cases pair; rfl

theorem bit_mean (k : ℕ) (f : Bits k→ℝ) : (bitReader k).mean f=avg f := by
  rw [bitReader,mean_bind]
  change (FairKalaiIndex.word k).mean (fun w=>f (decode k w))=avg f
  rw [FairKalaiIndex.word_mean]
  simpa only [OriginalRationalFieldExecution.uniform,KalaiExactCoin.word_card,Nat.cast_pow,Nat.cast_ofNat]
    using (PhysicalRationalBits.uniformEquiv (decode k) f)

def readFirst {k : ℕ} (candidate : Bits k→Option ℕ) : ℕ→List Bool→Option (Option ℕ×List Bool)
  | 0,w => some (none,w)
  | n+1,w => (readBits k w).bind fun (a,tail)=>
      match candidate a with
      | some q => some (some q,tail)
      | none => readFirst candidate n tail

def firstReader {k : ℕ} (candidate : Bits k→Option ℕ) : ℕ→Reader (Option ℕ)
  | 0 => .done none
  | n+1 => (bitReader k).bind fun a=>
      match candidate a with
      | some q => .done (some q)
      | none => firstReader candidate n

theorem first_read {k : ℕ} (candidate : Bits k→Option ℕ) (n : ℕ) (w : List Bool) :
    (firstReader candidate n).read w=readFirst candidate n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [firstReader,execute_bind,bit_read,readFirst]
    cases result : readBits k w with
    | none => rfl
    | some out =>
      obtain ⟨a,tail⟩ := out
      cases reply : candidate a <;> simp only [Option.bind_some,reply,Reader.read,ih]

theorem first_bits_le {k : ℕ} (candidate : Bits k→Option ℕ) (n : ℕ)
    {w tail : List Bool} {out : Option ℕ} (seen : readFirst candidate n w=some (out,tail)) :
    tail.length≤w.length ∧ w.length≤tail.length+n*k := by
  induction n generalizing w tail out with
  | zero =>
    have eq : w=tail := congrArg Prod.snd (Option.some.inj seen)
    subst tail
    simp
  | succ n ih =>
    unfold readFirst readBits at seen
    cases block : KalaiExactCoin.readWord k w with
    | none => simp [block] at seen
    | some result =>
      obtain ⟨a,next⟩ := result
      have width := KalaiExactCoin.read_word_length block
      rw [block] at seen
      dsimp only [Option.map,Option.bind] at seen
      cases h : candidate (decode k a) with
      | none =>
        have rest := ih (by simpa only [h] using seen)
        rw [Nat.succ_mul]
        omega
      | some q =>
        have same : some (some q,next)=some (out,tail) := by simpa only [h] using seen
        have eq : next=tail := congrArg Prod.snd (Option.some.inj same)
        rw [←eq,Nat.succ_mul,←width]
        exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.le_add_left k (n*k)) _⟩

theorem first_total {k : ℕ} (candidate : Bits k→Option ℕ) (n : ℕ) (w : List Bool)
    (room : n*k≤w.length) : ∃ out tail,readFirst candidate n w=some (out,tail) := by
  induction n generalizing w with
  | zero => exact ⟨none,w,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨word,tail,read⟩ := FairKalaiIndex.enough_word w ((Nat.le_add_left k (n*k)).trans room)
    have step : readBits k w=some (decode k word,tail) := by simp [readBits,read]
    have length := KalaiExactCoin.read_word_length read
    cases h : candidate (decode k word) with
    | none =>
      obtain ⟨out,last,ret⟩ := ih tail (by omega)
      exact ⟨out,last,by simp only [readFirst,step,Option.bind_some,h,ret]⟩
    | some q => exact ⟨some q,tail,by simp only [readFirst,step,Option.bind_some,h]⟩

theorem first_mean {k : ℕ} (candidate : Bits k→Option ℕ) (n : ℕ) (f : Option ℕ→ℝ) :
    (firstReader candidate n).mean f=avg (fun t : Tape (Bits k) n=>f (first candidate n t)) := by
  letI : Nonempty (Bits k) := ⟨fun _=>false⟩
  induction n with
  | zero => simpa only [firstReader,Reader.mean,OriginalRationalFieldExecution.first] using!
      (PrivateVirtualUniform.avg_const (A:=Tape (Bits k) 0) (f none)).symm
  | succ n ih =>
    letI : Nonempty (Tape (Bits k) n) := tapeLive n
    rw [firstReader,mean_bind,bit_mean]
    change _=avg (fun t : Bits k×Tape (Bits k) n=>f (first candidate (n+1) (t.1,t.2)))
    rw [uniformPair (fun (a : Bits k) (tail : Tape (Bits k) n)=>f (first candidate (n+1) (a,tail)))]
    apply congrArg avg
    funext a
    cases h : candidate a with
    | none => simpa only [OriginalRationalFieldExecution.first,h] using ih
    | some q => simpa only [OriginalRationalFieldExecution.first,h,Reader.mean] using!
        (PrivateVirtualUniform.avg_const (A:=Tape (Bits k) n) (f (some q))).symm

def evaluated {N M p o : ℕ} [NeZero N] (test : ℕ→Bool) (t : DrawBits M p o) : Outcome N (ℕ×ℕ) :=
  match prime test M p t.1 with
  | none => .failed
  | some Q => match guardUnit (Q:ZMod N) with
    | .error e => stopFailure e
    | .ok _ => match offset M o t.2 with
      | none => .failed
      | some r => .row (Q,r)

def reader (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) : Reader (Outcome N (ℕ×ℕ)) :=
  (firstReader (primeWord test M) p).bind fun result=>
    match result with
    | none => .done .failed
    | some Q => match guardUnit (Q:ZMod N) with
      | .error e => .done (stopFailure e)
      | .ok _ => (firstReader (offsetWord M) o).bind fun result=>
        .done (match result with | none=>.failed | some r=>.row (Q,r))

def run (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) (w : List Bool) :
    Option (Outcome N (ℕ×ℕ)×List Bool) :=
  (readFirst (primeWord test M) p w).bind fun (result,tail)=>
    match result with
    | none => some (.failed,tail)
    | some Q => match guardUnit (Q:ZMod N) with
      | .error e => some (stopFailure e,tail)
      | .ok _ => (readFirst (offsetWord M) o tail).map fun (r,last)=>
        ((match r with | none=>.failed | some a=>.row (Q,a)),last)

theorem read_eq (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) (w : List Bool) :
    (reader N M p o test).read w=run N M p o test w := by
  rw [reader,execute_bind,first_read,run]
  cases h : readFirst (primeWord test M) p w with
  | none => rfl
  | some out =>
    obtain ⟨res,tail⟩ := out
    cases res with
    | none => rfl
    | some Q =>
      dsimp only [Option.bind]
      cases g : guardUnit (Q:ZMod N) with
      | error => simp only [g,Reader.read]
      | ok =>
        simp only [g,execute_bind,first_read]
        cases readFirst (offsetWord M) o tail with
        | none => rfl
        | some pair => cases pair; rfl

theorem mean_eq (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) (pay : Outcome N (ℕ×ℕ)→ℝ) :
    (reader N M p o test).mean pay=avg (fun t : DrawBits M p o=>pay (evaluated test t)) := by
  letI : Nonempty (OffsetBits M) := ⟨fun _=>false⟩
  letI : Nonempty (Tape (OffsetBits M) o) := tapeLive o
  rw [reader,mean_bind,first_mean]
  rw [show avg (fun t : DrawBits M p o=>pay (evaluated test t))=
    avg (fun a : Tape (PrimeBits M) p=>avg (fun b : Tape (OffsetBits M) o=>pay (evaluated test (a,b))))
      from uniformPair (fun (a : Tape (PrimeBits M) p) (b : Tape (OffsetBits M) o)=>
        pay (evaluated test (a,b)))]
  apply congrArg avg
  funext a
  unfold evaluated prime
  cases result : first (primeWord test M) p a with
  | none => simpa only [Prod.fst,result,Reader.mean] using!
      (PrivateVirtualUniform.avg_const (A:=Tape (OffsetBits M) o) (pay .failed)).symm
  | some Q =>
    cases g : guardUnit (Q:ZMod N) with
    | error e => simpa only [Prod.fst,result,g,Reader.mean] using!
        (PrivateVirtualUniform.avg_const (A:=Tape (OffsetBits M) o) (pay (stopFailure e))).symm
    | ok _ =>
      simp only [Prod.fst,Prod.snd,result,g,mean_bind,first_mean,Reader.mean,offset]

theorem run_total (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) (w : List Bool)
    (room : bitCap M p o≤w.length) : ∃ out tail,run N M p o test w=some (out,tail) := by
  unfold bitCap at room
  obtain ⟨res,tail,primeRead⟩ := first_total (primeWord test M) p w ((Nat.le_add_right _ _).trans room)
  cases res with
  | none => exact ⟨.failed,tail,by simp only [run,primeRead,Option.bind_some]⟩
  | some Q =>
    cases guard : guardUnit (Q:ZMod N) with
    | error e => exact ⟨stopFailure e,tail,by simp only [run,primeRead,Option.bind_some,guard]⟩
    | ok _ =>
      have spent := (first_bits_le (primeWord test M) p primeRead).2
      have remain : o*width (M/2) (3*M/4)≤tail.length := Nat.le_of_add_le_add_right
        ((by simpa only [Nat.add_comm] using room :
          o*width (M/2) (3*M/4)+p*width (3*M/4) M≤w.length).trans spent)
      obtain ⟨result,last,offsetRead⟩ := first_total (offsetWord M) o tail remain
      refine ⟨(match result with | none=>.failed | some r=>.row (Q,r)),last,?_⟩
      cases result <;> simp only [run,primeRead,Option.bind_some,guard,offsetRead,Option.map]

theorem uniform_reached (N M p o extra : ℕ) [NeZero N] (test : ℕ→Bool)
    (pay : Outcome N (ℕ×ℕ)→List Bool→ℝ) :
    uniform (bitCap M p o+extra)
      (fun w=>(run N M p o test w).elim 0 (fun z=>pay z.1 (z.2.take extra)))=
      avg (fun t : DrawBits M p o=>uniform extra (pay (evaluated test t))) := by
  let t := reader N M p o test
  have depth : t.depth≤bitCap M p o := by
    apply BoundedNativeWord.depth_of_total
    intro w room
    obtain ⟨out,tail,ran⟩ := run_total N M p o test w room.ge
    rw [show t.read w=run N M p o test w from read_eq N M p o test w,ran]
    rfl
  have avgReader := uniform_suffix t (bitCap M p o) extra depth pay
  rw [←mean_eq N M p o test (fun a=>uniform extra (pay a)),←avgReader]
  apply congrArg (uniform (bitCap M p o+extra))
  funext w
  rw [show t.read w=run N M p o test w from read_eq N M p o test w]
  cases run N M p o test w <;> rfl

theorem uniform_law (N M p o : ℕ) [NeZero N] (test : ℕ→Bool) (pay : Outcome N (ℕ×ℕ)→ℝ) :
    uniform (bitCap M p o) (fun w=>(run N M p o test w).elim 0 (fun z=>pay z.1))=
      avg (fun t : DrawBits M p o=>pay (evaluated test t)) := by
  simpa only [Nat.add_zero,uniform_const] using
    (uniform_reached N M p o 0 test (fun a _=>pay a))

theorem interval_width (l u : ℕ) : width l u=(u-l-1).size := by
  unfold width
  rw [Nat.card_Ioc]

theorem slot_eq {N n M b : ℕ} [NeZero N] (test : ℕ→Bool)
    (base : ℕ→ℕ→FieldIncidences.Form (n+2)) (t : PhysicalRationalGcd.Packet M b) :
    (match evaluated (N:=N) test t.words with
     | .failed => .failed
     | .factor d h => .factor d h
     | .row (Q,r) => PhysicalFieldSetup.run Q r (base Q r) t.coeffs) =
      PhysicalRationalGcd.slot (N:=N) test base t := by
  unfold evaluated PhysicalRationalGcd.slot
  cases prime test M (b^3) t.words.1 with
  | none => rfl
  | some Q =>
    cases result : guardUnit (Q:ZMod N) with
    | error e => cases e <;> simp only [result,stopFailure]
    | ok _ =>
      simp only [result]
      cases offset M (b^2) t.words.2 <;> rfl

theorem earlyFactor {N M p o d Q : ℕ} [NeZero N] (test : ℕ→Bool) (w tail : List Bool)
    (h : readFirst (primeWord test M) p w=some (some Q,tail))
    (proper : ProperDivisor N d) (g : guardUnit (Q:ZMod N)=.error (.factor d proper)) :
    run N M p o test w=some (.factor d ⟨proper.2.1,proper.2.2,proper.1⟩,tail) := by
  rw [run,h]
  simp only [Option.bind_some,g,stopFailure]

/-- The first setup caller consumes coefficient bits only after the
reached rational prefix returns a usable denominator and offset. -/
def runSlot (N n M b : ℕ) [NeZero N] (test : ℕ→Bool) (B : (ZMod 2)[X])
    (coeff : List Bool→Option (List (Option ℤ)×List Bool)) (w : List Bool) :
    Option (Outcome N (FieldIncidences.Form (n+2))×List Bool) :=
  (run N M (b^3) (b^2) test w).bind fun (result,tail)=>
    match result with
    | .failed => some (.failed,tail)
    | .factor d hd => some (.factor d hd,tail)
    | .row (Q,r) => (coeff tail).map fun (xs,last)=>
        (PhysicalFieldSetup.run Q r (RoughDeterministicSeeds.form N n Q r B) xs,last)

theorem slot_earlyFactor {N n M b d Q : ℕ} [NeZero N] (test : ℕ→Bool) (B : (ZMod 2)[X])
    (coeff : List Bool→Option (List (Option ℤ)×List Bool)) (w tail : List Bool)
    (h : readFirst (primeWord test M) (b^3) w=some (some Q,tail))
    (proper : ProperDivisor N d) (g : guardUnit (Q:ZMod N)=.error (.factor d proper)) :
    runSlot N n M b test B coeff w=some (.factor d ⟨proper.2.1,proper.2.2,proper.1⟩,tail) := by
  rw [runSlot,earlyFactor test w tail h proper g]; rfl

def mainSlot (N : ℕ) [NeZero N] (coeff : List Bool→Option (List (Option ℤ)×List Bool))
    (w : List Bool) :=
  let d := FifthWindowCase.mainDegree N
  match PhysicalBinarySeedFast.searchFast d with
  | none => some (Outcome.failed,w)
  | some B => runSlot N (d-2) (FifthIncomingNormalization.M N) N.size
      NativeLiteralPrimeTest.test B coeff w

theorem main_earlyFactor {N d Q : ℕ} [NeZero N] (coeff : List Bool→Option (List (Option ℤ)×List Bool))
    (w tail : List Bool)
    (h : readFirst (primeWord NativeLiteralPrimeTest.test (FifthIncomingNormalization.M N))
      (N.size^3) w=some (some Q,tail))
    (proper : ProperDivisor N d) (g : guardUnit (Q:ZMod N)=.error (.factor d proper)) :
    mainSlot N coeff w=some (.factor d ⟨proper.2.1,proper.2.2,proper.1⟩,tail) := by
  have pos : 0<FifthWindowCase.mainDegree N :=
    (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  obtain ⟨B,found,_,_,_⟩ := PhysicalBinarySeedFast.actual (FifthWindowCase.mainDegree N) pos
  simp only [mainSlot,found]
  exact slot_earlyFactor NativeLiteralPrimeTest.test B coeff w tail h proper g

end RoughRationalPacketPrefix

set_option linter.hashCommand false in
#print axioms RoughRationalPacketPrefix.read_eq
set_option linter.hashCommand false in
#print axioms RoughRationalPacketPrefix.mean_eq
set_option linter.hashCommand false in
#print axioms RoughRationalPacketPrefix.slot_eq
set_option linter.hashCommand false in
#print axioms RoughRationalPacketPrefix.uniform_law
set_option linter.hashCommand false in
#print axioms RoughRationalPacketPrefix.uniform_reached
set_option linter.hashCommand false in
#print axioms RoughRationalPacketPrefix.main_earlyFactor
