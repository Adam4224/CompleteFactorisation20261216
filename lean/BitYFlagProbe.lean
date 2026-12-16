module

public import BitYFlagPower

@[expose] public section

/-! Probe queries read the selected field's table and tabulate one
entry per actual probe, with parity reduced in the coefficient field. -/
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

open LiteralPublicFlags (rowColumn probeBit probeEntries)
open BitYProbeCount (rowIn rowInput tabulate)
open BitYFeasible (Index)

theorem column {rs : S→Records} (h : Recs e w rs) {z : ∀ s,ZMod (n s)}
    (ctx : Modulus e w n) (v : Coeff e w n z) :
    Bit e w (fun s=>rowColumn (rs s) (fun t=>(t.map (fun a=>
      if probeBit ((a.point.1:ZMod (n s))-(a.point.2:ZMod (n s))*z s)
      then (1:ZMod 2) else 0)).sum)) := by
  unfold rowColumn
  refine sum h.seq _ (Coeff.mul two (castBit (mult h)) (sum (atoms h).seq _ ?_))
  have a := point (atoms h)
  exact digit (test ⟨fun r=>ctx.large r.src.src,Link.number (Link.number ctx.num)⟩
    ⟨Link.lift (Link.lift v.fast)⟩ a.1 a.2)

abbrev PItem := Index Request.count
abbrev pIn := rowIn input Request.count
abbrev pW := fun u : PItem=>width u.1
def prime (u : PItem) := (u.1.F.probes u.1.j u.2).p
def root (u : PItem) : ZMod (prime u) := (u.1.F.probes u.1.j u.2).r

theorem pBase : Fast pIn pW (fun u=>input u.1) := fstFast (rowInput _ _ _)
theorem pIdx : Num pIn pW (fun u=>u.2.val) :=
  Num.of_small (Small.scale.mono (fun u=>u.2.isLt.le.trans u.1.count_le))
    (sndFast (rowInput _ _ _))

theorem query : Fast pIn pW (fun u=>u.1.info.p u.2) :=
  request (Fast.bind (fun u : PItem=>u.1) pBase Request.probes) pIdx.fast
    (Request.fee.pull (fun u : PItem=>u.1)) (fun u=>u.1.info.query u.2)

theorem modulus : Modulus pIn pW prime := by
  refine ⟨fun u=>(u.1.F.probes u.1.j u.2).prime.one_lt,⟨Small.scale.mono ?_,?_⟩⟩
  · exact fun u=>(Nat.le_succ _).trans
      (hit (parts (parts (parts u.1.here).2).2).1 (List.mem_finRange u.2))
  · exact (fstFast query).output_eq (fun u=>(u.1.info.spec u.2).1)

theorem element : Coeff pIn pW prime root :=
  ⟨(fstFast (sndFast (sndFast query))).output_eq (fun u=>(u.1.info.spec u.2).2.2.1)⟩

open NativePrintedExtras (MatrixKey)
def encoded {N k : ℕ} (F : Family N k) (p : MatrixKey F×ZMod 2) :=
  entry (RetainedColumnCodes.code F.probeCount p.1) p.2

theorem probes : Block input width (fun r=>
    (probeEntries r.F r.j r.rs).map (encoded r.F)) := by
  simp only [probeEntries,List.map_ofFn]
  have len : Small width Request.count := Small.scale.mono Request.count_le
  refine ⟨len.mono (fun s=>List.length_ofFn.le),tabulate _ Request.p len ?_⟩
  have h := records.pull (fun u : PItem=>u.1) pBase
  exact item (pairing (.const 0) (pairing (.const 2)
    (pairing (ordinal.bind (fun u : PItem=>u.1) pBase) pIdx))) (column h modulus element)

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.probes
