module

public import BitYFlagProjection

@[expose] public section

/-! Produce the rational and norm contributions. Only the binary
weight and the numeric column address survive into row reduction. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
variable {S U α : Type} {e x y : S → T} {w n : S → ℕ}

open BitYPublic (RPair RAtom RWord RRecords)
open BitFlagScan (walk atom record pair hit length_le parts)

open BitYPre (Coeff Modulus)
open BitYMetadata (Signed)
open BitYSparseCode (xorCode xor_eval)

open FifthSignedSourceWord (RationalKey correction)
open Request (input width ordinal)
abbrev RItem := Link RRec Request.rs
abbrev AItem := Link RAtom (fun z : RItem=>z.a.2)
abbrev AtInput := Link.input (R:=RAtom) (xs:=fun z : RItem=>z.a.2)
  (Link.input (R:=RRec) (xs:=Request.rs) Request.input)
abbrev AtWidth := Link.width (R:=RAtom) (xs:=fun z : RItem=>z.a.2)
  (Link.width (R:=RRec) (xs:=Request.rs) Request.width)

def slot (z : AItem) := slotID z.src.src.j
def exponent (z : AItem) := z.src.a.1.2

theorem atSlot : Num AtInput AtWidth slot := Link.number (Link.number ordinal)
theorem atExponent : Num AtInput AtWidth exponent := Link.number (mult records)


def ratItem (m : ℕ) (p : RationalKey×ℤ) :=
  entry (Nat.pair 0 (Nat.pair 0 (RetainedColumnCodes.rational p.1))) (((m:ℤ)*p.2:ℤ):ZMod 2)

theorem rat_item {m k : S→ℕ} {v : S→ℤ} (hm : Num e w m) (hk : Num e w k) (hv : Signed e w v) :
    Fast e w (fun s=>entry (Nat.pair 0 (Nat.pair 0 (k s))) (((m s:ℤ)*v s:ℤ):ZMod 2)) :=
  item (pairing (.const 0) (pairing (.const 0) hk)) (intBit ((BitYMetadata.cast hm).mul hv))

theorem atRat : Block AtInput AtWidth (fun z=>(correction (slot z) z.a).map (ratItem (exponent z))) := by
  have h := BitYFlag.rational (atoms records)
  have p := factors h
  simp only [correction,List.map_cons,List.map_map]
  refine Block.cons (rat_item atExponent (.const (Nat.pair 0 0)) (.const 1))
    (Block.cons (rat_item atExponent (pairing (.const 2) atSlot) (.const 1)) ?_)
  refine Block.map h.seq _ (rat_item (Link.number atExponent) (pairing (.const 1) p.1) ?_)
  exact ((Signed.const 0).sub (BitYMetadata.cast p.2)).eq (fun _=>zero_sub _)

def ratEntry (p : RationalKey×ℤ) :=
  entry (Nat.pair 0 (Nat.pair 0 (RetainedColumnCodes.rational p.1))) (p.2:ZMod 2)

theorem rat_eq (r : Records) (i : ℕ) :
    (NativePhysicalExponents.entries i r).map ratEntry =
      (r.map (fun a=>(a.2.map fun x=>(correction i x).map (ratItem a.1.2)).flatten)).flatten := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [NativePhysicalExponents.entries,List.map_append,ih,List.map_cons,List.flatten_cons,
      List.map_flatten,List.map_map]
    simp only [Function.comp_def,List.map_map,ratEntry]
    rfl

theorem rat : Block input width (fun r=>
    (NativePhysicalExponents.entries (slotID r.j) r.rs).map ratEntry) := by
  simp only [rat_eq]
  exact Block.flat records.seq _ (Block.flat (atoms records).seq _ atRat)

def normEntry (p : ℕ×ℕ) := entry (Nat.pair 2 p.1) p.2

theorem atNorm : Block AtInput AtWidth (fun z=>
    z.a.algebraic.map fun pe=>normEntry (pe.1,exponent z*pe.2)) := by
  have h := algebraic (atoms records)
  have p := factors h
  exact Block.map h.seq _ (item (pairing (.const 2) p.1) (castBit ((Link.number atExponent).mul p.2)))

theorem norm : Block input width (fun r=>(LiteralPublicFlags.normEntries r.rs).map normEntry) := by
  simp only [LiteralPublicFlags.normEntries,List.map_flatten,List.map_map,Function.comp_def]
  exact Block.flat records.seq _ (Block.flat (atoms records).seq _ atNorm)

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.norm
