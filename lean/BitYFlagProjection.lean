module

public import BitYFlagCoefficients

@[expose] public section

/-! Each row can inspect just its own field, including the signed base
and the perturbation tape. Reuse the counted field-table generator. -/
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

open BitYFamily (slot)
open BitYSparseCode (inc plus_eval)
namespace Request

def degree (r : Request) := r.F.level r.j
def count (r : Request) := r.F.probeCount r.j

theorem here (r : Request) : (BitFlagScan.field r.F r.j).bits≤r.width :=
  (parts r.room).1.trans (Nat.le_add_left _ _)

theorem fee : Small width K := Small.scale.mono fun _=>Nat.le_add_right _ _
theorem family : Fast input width f := fstFast Fast.input
theorem tag : Fast input width (fun r=>slot r.j) := fstFast (sndFast Fast.input)
theorem flag : Fast input width (fun r=>.bit r.priv) := sndFast (sndFast (sndFast Fast.input))

theorem deg_le (r : Request) : r.degree+2+1≤r.width :=
  (List.length_finRange (n:=r.degree+2+1)).symm.le.trans ((length_le _ _).trans
    (parts (parts (parts r.here).2).2).2)
theorem count_le (r : Request) : r.count≤r.width :=
  (List.length_finRange (n:=r.count)).symm.le.trans ((length_le _ _).trans
    (parts (parts (parts r.here).2).2).1)
theorem slot_le (r : Request) : (slotID r.j).size≤r.width :=
  (Nat.le_succ _).trans (parts (parts r.here).1).1

theorem ordinal : Num input width (fun r=>slotID r.j) := by
  refine ⟨Small.scale.mono slot_le,?_⟩
  obtain ⟨p,_,hp,hp'⟩ := tag
  refine ⟨.branch p (.literal .nil) (inc (.fst p)),_,
    ((hp.add hp).add ((Small.const 15).mul Small.scale)).add (.const 120),?_⟩
  intro r c
  have t := hp' r c
  have b := r.slot_le
  dsimp only at t ⊢
  cases h : r.j with
  | none =>
    rw [h] at t
    exact (t.no .literal).mono (by omega)
  | some i =>
    rw [h] at t b
    have z := plus_eval t.left (Within.literal (y:=num 1))
    have le : i.val.size≤(i.val+1).size := Nat.size_le_size (Nat.le_succ i.val)
    change (i.val+1).size≤r.width at b
    apply (t.yes z).mono
    rw [show Nat.size 1=1 by decide]
    omega

theorem d : Num input width degree :=
  Num.of_small (Small.scale.mono fun r=>(Nat.le_add_right r.degree 3).trans r.deg_le)
    (request (fstFast family) tag fee fun r=>r.info.level)

theorem o : Fast input width (fun r=>r.info.u) :=
  request (fstFast (sndFast family)) tag fee fun r=>r.info.proposal

theorem bad : Signed input width (fun r=>r.F.bad r.j) :=
  ⟨Small.scale.mono fun r=>(Nat.le_succ _).trans (parts (parts r.here).1).2,
    request (fstFast (sndFast (sndFast family))) tag fee fun r=>r.info.bad⟩

theorem p : Num input width count :=
  Num.of_small (Small.scale.mono count_le)
    (request (fstFast (sndFast (sndFast (sndFast family)))) tag fee fun r=>r.info.count)

theorem probes : Fast input width (fun r=>r.info.g) :=
  request (fstFast (sndFast (sndFast (sndFast (sndFast family))))) tag fee fun r=>r.info.probes

def source (r : Request) : BitYSetup.Field.Guard.Input :=
  let P := r.F.proposal r.j
  ⟨1,r.degree,P.Q,P.r,P.base,r.info.u.right.right.left,P.tape,r.K,r.K,by decide,
    r.info.request,r.info.base,r.info.tape⟩

theorem saved : Fast input width (fun r=>BitYSetup.Field.Guard.input r.source) := by
  have q := (fstFast o).output_eq (y:=fun r=>num (r.F.proposal r.j).Q) (fun r=>r.info.correct.1)
  have a := (fstFast (sndFast o)).output_eq (y:=fun r=>num (r.F.proposal r.j).r)
    (fun r=>r.info.correct.2.1)
  have b := fstFast (sndFast (sndFast o))
  have tape := (fstFast (sndFast (sndFast (sndFast o)))).output_eq
    (y:=fun r=>BitYSetup.Field.Guard.tree (r.F.proposal r.j).tape)
    (fun r=>BitYSetup.Field.Guard.tree_exact r.info.correct.2.2.2.1)
  exact (Fast.const (num 1)).pair (d.fast.pair (q.pair (a.pair (b.pair tape))))

theorem cached : Fast input width (fun r=>BitYSetup.Field.fn (r.F.proposal r.j).form) := by
  have h : Small width (fun r=>BitYSetup.Field.Guard.weight r.source) := by
    refine (((Small.const 6).mul Small.scale).add (.const 1)).mono ?_
    intro r
    have d := r.deg_le
    have q := r.info.Q
    have a := r.info.r
    have l := r.info.len
    dsimp only [BitYSetup.Field.Guard.weight,source]
    rw [show Nat.size 1=1 by decide]
    unfold width at *
    omega
  exact Fast.bind (w:=width) (e:=fun r=>BitYSetup.Field.Guard.input r.source) id saved
    (enlarge (BitYSetup.Field.Guard.fn_fast.pull source) h)

end Request

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.Request.cached
