module

public import BitYFlagProbe

@[expose] public section

/-! A row emitter sharing one family argument for all its terms. Every
term is materialized as an address paired with its weight modulo two. -/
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

open Request (input width ordinal)

open LiteralPublicFlags (emit)
open NativePrintedExtras (MatrixKey)

def raw (r : Request) := emit r.F r.j r.rs r.priv

theorem emitted : Block input width (fun r=>(raw r).map (encoded r.F)) := by
  simp only [raw,emit,List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def]
  exact (((rat.append ideal).append probes).append norm).append
    (Block.cons (item (pairing (.const 1) ordinal) occurrence)
    (Block.cons (item (.const (Nat.pair 3 0)) sign)
    (Block.cons (item (.const (Nat.pair 4 0)) (digit Request.flag)) Block.nil)))

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.emitted
