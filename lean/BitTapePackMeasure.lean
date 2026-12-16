module

public import BitTapePackRegisters

@[expose] public section

/-! Copy the input rows for the parity computation. The archive pass
will consume the original tapes. Concatenation preserves chronological order. -/
namespace BitTape.Packing
open BitXCode (T num)
open TreeIO (tape width)
open BitYBackend (Final Rate Cost)
open Order.Lift (Slot Mem put cp cp_run mv mv_run erase)
open Once (Port bank)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 56000
noncomputable section

open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open BitSparseCost (front)
open Pick.Live (actual)
open BitTape.Compact (bin)
open Survey (main aux m₀ largest state target priv piv)
open Header (args info allowance)
variable {k N M : ℕ} {z : Final k N} {ctx : T}
namespace Build
namespace Measure

def block : Block Slot :=
  ((((((cp 0 10).seq (cp 1 11)).seq (Wire.call Push.block 4 23)).seq (Wire.call Push.block 4 23)).seq (Wire.call (Wire.walk priv.code) 4 10)).seq (Wire.call (Wire.walk piv.code) 4 11)).seq (Wire.call Wire.Cat.block 10 11)

def cost (M : ℕ) (z : Final k N) :=
  (3*(z.call.archive.privateRows.length*(M+1))+4) + 1 +
  (3*(z.call.archive.pivotRows.length*(M+1))+4) + 1 +
  (Push.price 0) + 1 +
  (Push.price 0) + 1 +
  (Walk.price priv.code (priv.fee (Survey.cap (Survey.scale M z))) (m₀ z)) + 1 +
  (Walk.price piv.code (piv.fee (Survey.cap (Survey.scale M z))) z.call.archive.pivotRows.length) + 1 +
  (2*(m₀ z * (priv.fee (Survey.cap (Survey.scale M z))))+2)

theorem exec (v : Valid z ctx M) :
    block.Exec (initial z ctx) (measured z ctx) (cost M z) := by
  have a := Survey.priv_rows v
  have b := Survey.piv_rows v
  have h := batch_length privateTree _ v.kept
  have f := batch_length pivotTree _ v.pivots
  have t0 := (cp_run 0 10 (initial z ctx) (retained z.call.archive.privateRows)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 4)
  have t1 := Wire.thenCopy t0 1 11 (pivots z.call.archive.pivotRows) f
  have t2 := Wire.thenCall t1 (Push.run 0 ctx) 4 23
  have t3 := Wire.thenCall t2 (Push.run 0 (.pair (num 0) ctx)) 4 23
  have t4 := Wire.thenCall t3 (Wire.walk_run a) 4 10
  have t5 := Wire.thenCall t4 (Wire.walk_run b) 4 11
  have cat := (Wire.Cat.exec (Survey.records (main z) 0)
    (Survey.records (aux z) (m₀ z))).mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2 a.length) 2)
  have e : Survey.records (Survey.table z) 0 =
      Survey.records (main z) 0 ++ Survey.records (aux z) (m₀ z) := by
    rw [Survey.table,Survey.records_append,zero_add,show (main z).length=m₀ z by
      simp only [main,m₀,List.length_map]]
  rw [←e] at cat
  exact Wire.close (Wire.thenCall t5 cat 10 11) (by intro i;fin_cases i <;> rfl)

theorem rate (late : 15≤k) {m : Cost (Final k)} (h : Rate 0 m) :
    Rate (base k) (fun N z=>cost (m N z) z) := by
  have a := Metrics.kept late
  have b := Metrics.pivots late
  have q := ((Rate.c 30).left (Metrics.measured late h)).add (.c 30)
  have p := priv.fee_rate q
  have r := piv.fee_rate q
  have c := (Rate.c (X:=Final k) (Push.price 0)).widen a.sign
  exact Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.cp_rate (a.right (h.add (.c 1))))
    (Wire.cp_rate (b.right (h.add (.c 1)))))
    (c))
    (c))
    (Walk.price_rate priv.code p a))
    (Walk.price_rate piv.code r b))
    (Wire.cat_rate (a.right p))

end Measure
end Build
end
end BitTape.Packing
#print axioms BitTape.Packing.Build.Measure.exec
#print axioms BitTape.Packing.Build.Measure.rate
