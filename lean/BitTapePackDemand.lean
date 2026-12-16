module

public import BitTapePackDemandPlan
public import BitTapePackDemandMono

@[expose] public section

/-! Prepare the demand tape from the retained input. Only the emitted
labels are globally sorted. The original records survive for packing. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 360000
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


open BitPublicPivotDebit (needed)
open BitAuxiliaryNumberSchedule (Schedule)
open Once (bank)
open Order.Lift (literal)
open Survey.Before (Info)
open BitTape.Compact (bin)

variable {rs : Returned n} {b : ℕ}
variable (hb : b.size≤M) (w : ∀ r∈rs,width (privateTree r) ≤ M)

theorem upper (b : ℕ) (rs : Returned n) {B : ℕ} (h : (info b rs).size ≤ B) :
    width (info b rs).h ≤ B ∧ (info b rs).u ≤ B := by unfold Info.size at h;omega

include hb w

theorem emit_run :
    (Wire.walk Emit.fast.code).Exec
      (bank (tape (num (info b rs).u)) (Survey.records (load b rs) 0))
      (bank (tape (num (info b rs).u)) (Emit.stream (info b rs).u (load b rs) 0))
      (Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap (room M rs.length))) rs.length) := by
  have h := (upper _ _ (allowed hb w)).2
  apply (Wire.walk_run (emitted (b:=b) (rs:=rs))).mono
  refine walk_mono _ ?_ le_rfl
  unfold Emits.fee Emit.cap
  gcongr

theorem sort_run :
    Dictionary.program.Exec
      (bank (Rank.zeros (info b rs).u) (Emit.stream (info b rs).u (load b rs) 0))
      (bank [] (Rank.labels (info b rs).u (labels (load b rs))))
      (Dictionary.cost (room M rs.length) (rs.length*M)) := by
  have a := Dictionary.exec (load b rs)
  dsimp only at a
  rw [count b rs] at a
  exact a.mono (Dictionary.mono (upper _ _ (allowed hb w)).2 (budget hb w).1)

theorem strip_run :
    Strip.block.Exec
      (bank [] (Rank.labels (info b rs).u (labels (load b rs))))
      (bank (batch num (labels (load b rs))) [])
      (Strip.price (room M rs.length) (rs.length*M)) := by
  have a := Strip.exec _ (Dictionary.keys_fit (load b rs))
  rw [count b rs] at a
  have p := (upper _ _ (allowed hb w)).2
  have i := (budget hb w).2
  apply a.mono
  exact Nat.add_le_add_right (Nat.mul_le_mul i (Nat.add_le_add_right (Nat.mul_le_mul_left _ p) _)) _

theorem run :
    block.Exec (bank (bin b) (retained rs)) (bank (batch num (labels (load b rs))) (retained rs))
      (price M rs.length) := by
  have u := allowed hb w
  obtain ⟨hw,hu⟩ := upper _ _ u
  have c : (tape (info b rs).h).length ≤ room M rs.length := by rw [TreeIO.tape_len];exact hw
  have t : (tape (num (info b rs).u)).length ≤ 4*room M rs.length+1 := by
    rw [TreeIO.tape_len]
    exact (Genus.width_num _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (le_trans (Nat.size_le.mpr Nat.lt_two_pow_self) hu)) _)
  have i := literal 3 (mem (bin b) (retained rs)) [.bit true]
  have j := Wire.thenCopy i 1 2 (retained rs) (batch_length privateTree _ w)
  have a := (Push.run b .nil).mono (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hb) 2)
  have t1 := Wire.thenCall j a 3 0
  have t2 := Wire.thenCall t1 (Push.run 0 (resident b)) 3 4
  have t3 := Wire.thenCall t2 (Push.run 0 (.pair (num 0) (resident b))) 3 4
  have t4 := Wire.thenCall t3 (Wire.walk_run (measured hb w)) 3 2
  have t5 := Wire.thenCall t4 (Survey.Before.exec false _ u) 3 5
  have t6 := Wire.thenCall t5 (Survey.Before.exec true _ u) 3 0
  have t7 := Wire.thenErase t6 3 _ c
  have t8 := Wire.thenCall t7 (emit_run hb w) 5 2
  have t9 := Wire.thenErase t8 5 _ t
  have t10 := Wire.thenCall t9 (sort_run hb w) 0 2
  have t11 := Wire.thenCall t10 (strip_run hb w) 0 2
  apply wire (P:=program)
  exact Wire.close t11 (by intro r;fin_cases r <;> rfl)

omit hb w in
theorem exec (S : Schedule) (rows : Returned (LatePrivateCutoffs.raw k N))
    (h : ∀ r∈rows,width (privateTree r) ≤ M) (small : S.base.size≤M) :
    block.Exec (bank (bin S.base) (retained rows))
      (bank (batch num (needed (k:=k) (N:=N) S rows)) (retained rows))
      (price M rows.length) := by
  rw [agrees]
  exact run small h

omit hb w in
theorem spec : Spec block price := by intro k N M S rows;exact exec S rows

end Demand
end
end BitTape.Packing
#print axioms BitTape.Packing.Demand.spec
