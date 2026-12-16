module

public import BitTapePackEmitRun
public import BitTapePackWire

@[expose] public section

/-! A demand uses the distinct dictionary from the ranking machine.
The row IDs need not be restored. Their tagged stream is erased. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
open Survey (wr state largest)
open BitPublicDemandClock (select)
noncomputable section
namespace Demand
variable {n M k N : ℕ}

namespace Dictionary
open Rank (labels encoded setup zeros)
variable {w : ℕ} {es : List Rank.Edge}

def compact := ((Rank.prepare.seq (Block.clear .src)).seq (Block.clear .count)).seq
  (Block.move .prev .src (by decide))
def cost (w n : ℕ) :=
  Rank.price w n + 1 + (n*(w+w+3)+2) + 1 + (w+2) + 1 + (4*(n*(w+1))+7)

theorem sorted (f : Rank.Fit w es) (l : es.length<2^w) :
    compact.Exec (setup (encoded w (es.map Prod.swap)) [] (zeros w))
      (setup (labels w (Rank.order es)) [] []) (cost w es.length) := by
  have h := Rank.prepared f l
  let cs := Rank.order es
  let t := encoded w ((Rank.byCode w es).map (Rank.tag cs))
  have len : t.length=es.length*(w+w+3) := by
    rw [show t = encoded w ((Rank.byCode w es).map (Rank.tag cs)) from rfl,
      Rank.encoded_len,List.length_map]
    simp [Rank.byCode]
  have cnt : cs.length≤ es.length := Rank.order_le f
  have width : (Compact.bin cs.length).length≤w := by
    rw [Compact.bin_len]
    exact Nat.size_le.mpr (cnt.trans_lt l)
  have a := Block.clear_exec .src (m:=setup t (labels w cs) (Compact.bin cs.length))
    (s:=setup [] (labels w cs) (Compact.bin cs.length)) (a:=t)
    rfl rfl (by intro i e;cases i <;> first | rfl | cases (e rfl))
  have b := Block.clear_exec .count (m:=setup [] (labels w cs) (Compact.bin cs.length))
    (s:=setup [] (labels w cs) []) (a:=Compact.bin cs.length)
    rfl rfl (by intro i e;cases i <;> first | rfl | cases (e rfl))
  have c := Block.move_exec .prev .src (by decide) (m:=setup [] (labels w cs) [])
    (s:=setup (labels w cs) [] []) (a:=labels w cs)
    rfl rfl rfl rfl (by intro i e g;cases i <;> first | rfl | cases (e rfl) | cases (g rfl))
  apply (((h.seq a).seq b).seq c).mono
  rw [cost,len,Rank.lablen]
  have t' := Nat.mul_le_mul_right (w+1) cnt
  unfold Rank.price Rank.assignFee
  omega

def program := Wire.rankLink.subcall compact
theorem exec (rs : List (List ℕ)) :
    let u := Emit.space rs.length (largest rs)
    program.Exec (Once.bank (zeros u) (Emit.stream u rs 0))
      (Once.bank [] (labels u (SparseOrderedColumns.ordered id rs.flatten)))
      (cost u (Emit.pairs rs 0).length) := by
  have a := sorted (Emit.fits rs) (by have := Emit.room rs;omega)
  rw [Rank.order,Emit.pairs_snd] at a
  exact Wire.rankLink.subrun a (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i e;cases i <;> cases e)

theorem keys_fit (rs : List (List ℕ)) (c : ℕ) (hc : c∈SparseOrderedColumns.ordered id rs.flatten) :
    c<2^(Emit.space rs.length (largest rs)) := by
  have mem := (SparseOrderedColumns.mem_ordered id Function.injective_id rs.flatten c).mp hc
  rw [←Emit.pairs_snd rs 0] at mem
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp mem
  exact (Emit.fits rs _ h).2

theorem mono {u a b : ℕ} (hw : w≤u) (h : a≤b) : cost w a ≤ cost u b := by
  unfold cost Rank.price Rank.assignFee Rank.sortFee Rank.resetFee Rank.scanPrice Rank.per
  gcongr

theorem rate {X : ℕ→Type} {a : ℝ} {u n : Cost X} (h : Rate 0 u) (r : Rate a n) :
    Rate a (fun N x=>cost (u N x) (n N x)) :=
  Wire.seq (Wire.seq (Wire.seq (Rank.cost_rate h r)
    (Wire.clear_rate (r.right ((h.add h).add (.c 3))))) ((Wire.clear_rate h).widen r.sign))
    (Wire.mv_rate (r.right (h.add (.c 1))))

end Dictionary
end Demand
end
end BitTape.Packing
#print axioms BitTape.Packing.Demand.Dictionary.exec
