module

public import BitIntegerProbeCursor

@[expose] public section

/-! Astra 6.2. Read one packed probe block from left to right. The first
input bit is the high bit; the native probe interfaces index the low bit
at zero. Keep the reversed prefix in an array for subsequent indexing. -/
namespace BitProbePackedReader
open KalaiExactCoin (Word encode value readWord)
open NativeProbeFairBits (Bits)
open NativeInitializedField (Proposal)
set_option autoImplicit false

def collect : ℕ → List Bool → List Bool → Option (List Bool × List Bool)
  | 0, input, acc => some (acc,input)
  | _+1, [], _ => none
  | k+1, b::rest, acc => collect k rest (b::acc)

private theorem collect_eq (k : ℕ) (input acc : List Bool) :
    collect k input acc = (readWord k input).map (fun (v,tail) => ((encode k v).reverse ++ acc,tail)) := by
  induction k generalizing input acc with
  | zero => rfl
  | succ k ih =>
    cases input with
    | nil => rfl
    | cons b rest =>
      rw [collect,ih,KalaiExactCoin.readWord]
      cases h : readWord k rest with
      | none => rfl
      | some v =>
        obtain ⟨v,tail⟩ := v
        simp [encode,List.append_assoc]

private def lowValue : List Bool → ℕ
  | [] => 0
  | b::rest => (if b then 1 else 0) + 2*lowValue rest

private theorem low_snoc (xs : List Bool) (b : Bool) :
    lowValue (xs++[b])=lowValue xs + 2^xs.length*(if b then 1 else 0) := by
  induction xs with
  | nil => simp [lowValue]
  | cons a xs ih =>
    change (if a then 1 else 0)+2*lowValue (xs++[b])=_
    rw [ih]
    simp only [lowValue,List.length_cons,pow_succ]
    ring

private theorem encode_len (k : ℕ) (v : Word k) : (encode k v).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => obtain ⟨_,v⟩ := v; exact congrArg Nat.succ (ih v)

private theorem reversed_value (k : ℕ) (v : Word k) :
    lowValue (encode k v).reverse=value k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,v⟩ := v
    simp only [encode,List.reverse_cons,low_snoc,List.length_reverse,encode_len,ih]
    cases b <;> simp [value,Nat.add_comm]

private theorem native_value (k : ℕ) (f : Bits k) :
    (NativeProbeFairBits.decode k f).val=lowValue (List.ofFn f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [NativeProbeFairBits.decode_succ,List.ofFn_succ,lowValue,ih]

private def indexed (xs : List Bool) : Fin xs.length → Bool :=
  let a := xs.toArray
  fun i => a[i.val]'(by simpa only [a, List.size_toArray] using i.isLt)

private theorem indexed_eq (xs : List Bool) : List.ofFn (indexed xs)=xs := by
  have eq : indexed xs=xs.get := by
    funext i
    simp only [indexed, List.getElem_toArray, List.get_eq_getElem]
  rw [eq,List.ofFn_get]

private theorem indexed_cast (xs : List Bool) (k : ℕ) (len : xs.length=k) :
    List.ofFn (fun i : Fin k=>indexed xs (Fin.cast len.symm i))=xs := by
  subst k; exact indexed_eq xs

def read (k : ℕ) (input : List Bool) : Option (Bits k × List Bool) :=
  (collect k input []).bind fun (xs,tail) =>
    let buffer := xs.toArray
    if len : buffer.size=k then
      some (fun i=>buffer[i.val]'(Fin.cast len.symm i).isLt,tail)
    else none

theorem read_eq (k : ℕ) (input : List Bool) : read k input=RoughRationalPacketPrefix.readBits k input := by
  rw [read,collect_eq,RoughRationalPacketPrefix.readBits]
  cases h : readWord k input with
  | none => rfl
  | some out =>
    obtain ⟨v,tail⟩ := out
    let xs := (encode k v).reverse
    have len : xs.length=k := List.length_reverse.trans (encode_len k v)
    simp only [Option.map,Option.bind,List.append_nil]
    have sz : xs.toArray.size=k := List.size_toArray.trans len
    change (if h : xs.toArray.size=k then some (fun i=>xs.toArray[i.val]'(Fin.cast h.symm i).isLt,tail) else none)=_
    rw [dif_pos sz]
    apply congrArg (fun f : Bits k=>some (f,tail))
    apply (NativeProbeFairBits.decode k).injective
    apply Fin.ext
    change (NativeProbeFairBits.decode k (fun i=>indexed xs (Fin.cast len.symm i))).val=_
    rw [native_value,indexed_cast xs k len]
    exact (reversed_value k v).trans (by
      unfold RoughRationalPacketPrefix.decode
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl)

theorem short_read (k : ℕ) (input : List Bool) (short : input.length<k) : read k input=none := by
  rw [read_eq,RoughRationalPacketPrefix.readBits]
  cases h : readWord k input with
  | none => rfl
  | some out =>
    obtain ⟨v,tail⟩ := out
    have len := KalaiExactCoin.read_word_length h
    omega

theorem read_prefix (k : ℕ) (v : Word k) (tail : List Bool) :
    read k (encode k v++tail)=some (RoughRationalPacketPrefix.decode k v,tail) := by
  rw [read_eq,RoughRationalPacketPrefix.readBits,KalaiExactCoin.read_word_encode]; rfl

/-- The executable raw reader used at the reached probe trial. Only its
numeric precision and dimensions affect the computation. -/
def raw {N n : ℕ} (P : Proposal N n) (w T : ℕ)
    (h : T=NativeProbeParameters.precision P w) (input : List Bool) :
    Option (NativeProbeLiteralField.Raw P w × List Bool) :=
  let b := NativeProbeLiteralField.cycles N
  let packing := (NativeProbePackedBits.packed (T^8) (n+2) b (by omega)).symm.trans
    (NativeProbeFairBits.literal (T^8) (n+2) b (h.symm ▸ NativeProbeArrayBits.positive P w))
  (read (NativeProbePackedBits.bitCap (T^8) (n+2) b) input).map fun (r,tail) =>
    ((show NativeProbeLiteralField.Raw P w from by
      change NativeProbeLiteralProposal.Tape (2^((NativeProbeParameters.precision P w)^8)) (n+2) b
      rw [←h]
      exact packing r),tail)

theorem raw_eq {N n : ℕ} (P : Proposal N n) (w T : ℕ) (h : T=NativeProbeParameters.precision P w) :
    raw P w T h=BitIntegerProbeCursor.raw P w T h := by
  funext input
  simp only [raw,BitIntegerProbeCursor.raw,read_eq]

/-- At the actual retry loop, agreement holds for every reporting
function and cap, including a rejection followed by a depleted read. -/
def trial {N n : ℕ} {α : Type} (P : Proposal N n) (w T : ℕ)
    (h : T=NativeProbeParameters.precision P w)
    (report : NativeProbeLiteralField.Raw P w → Option α) (cap : ℕ) :=
  RoughProbeTrialReader.firstCursor (raw P w T h) report cap

theorem trial_eq {N n : ℕ} {α : Type} (P : Proposal N n) (w T : ℕ)
    (h : T=NativeProbeParameters.precision P w)
    (report : NativeProbeLiteralField.Raw P w → Option α) (cap : ℕ) :
    trial P w T h report cap =
      RoughProbeTrialReader.firstCursor (RoughProbeTrialReader.rawCursor P w) report cap := by
  rw [trial,raw_eq,BitIntegerProbeCursor.raw_value]

end BitProbePackedReader

-- Both end positions and the unread suffix are observable in this asymmetric block.
set_option linter.hashCommand false in
#guard ((BitProbePackedReader.read 4 [true,false,true,false,false,true]).map
  (fun p=>(List.ofFn p.1,p.2))) == some ([false,true,false,true],[false,true])
set_option linter.hashCommand false in
#guard ((BitProbePackedReader.read 0 [true,false]).map (fun p=>(List.ofFn p.1,p.2))) ==
  some ([],[true,false])
set_option linter.hashCommand false in
#guard (BitProbePackedReader.read 3 [true,false]).isNone

set_option linter.hashCommand false in
#print axioms BitProbePackedReader.raw_eq
set_option linter.hashCommand false in
#print axioms BitProbePackedReader.trial_eq
