module

public import BitTapePackRegisters

@[expose] public section

/-! The eight independently addressed header tapes have no holes
or shared tails after erasing the resident packet. -/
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
namespace Distribute

def block : Block Slot :=
  ((((((((Wire.call (Header.block .width) 4 15).seq (Wire.call (Header.block .rows) 4 16)).seq (Wire.call (Header.block .marks) 4 17)).seq (Wire.call (Header.block .archive) 4 18)).seq (Wire.call (Header.block .key) 4 19)).seq (Wire.call (Header.block .rational) 4 20)).seq (Wire.call (Header.block .base) 4 21)).seq (Wire.call (Header.block .modulus) 4 22)).seq (Block.clear 4)

def cost (M : ℕ) (z : Final k N) :=
  (Header.fee .width (allowance M z)) + 1 +
  (Header.fee .rows (allowance M z)) + 1 +
  (Header.fee .marks (allowance M z)) + 1 +
  (Header.fee .archive (allowance M z)) + 1 +
  (Header.fee .key (allowance M z)) + 1 +
  (Header.fee .rational (allowance M z)) + 1 +
  (Header.fee .base (allowance M z)) + 1 +
  (Header.fee .modulus (allowance M z)) + 1 +
  (allowance M z+2)

def src (a : Header.Args) (p q s u matrix : L) : Mem := fun i=>match i.val with
  | 0 => p
  | 1 => q
  | 2 => s
  | 4 => tape a.h
  | 7 => u
  | 11 => matrix
  | 14 => Trim.tally a.n
  | _ => []

def dst (a : Header.Args) (p q s u matrix : L) : Mem := fun i=>match i.val with
  | 0 => p
  | 1 => q
  | 2 => s
  | 7 => u
  | 11 => matrix
  | 14 => Trim.tally a.n
  | 15 => Header.output .width a
  | 16 => Header.output .rows a
  | 17 => Header.output .marks a
  | 18 => Header.output .archive a
  | 19 => Header.output .key a
  | 20 => Header.output .rational a
  | 21 => Header.output .base a
  | 22 => Header.output .modulus a
  | _ => []

theorem perform (a : Header.Args) (p q s u matrix : L) (B : ℕ)
    (v : ∀ o, (Header.block o).Exec (bank (tape a.h) [])
      (bank (tape a.h) (Header.output o a)) (Header.fee o B))
    (w : width a.h ≤ B) :
    block.Exec (src a p q s u matrix) (dst a p q s u matrix)
      (Header.fee .width B + 1 + Header.fee .rows B + 1 + Header.fee .marks B + 1 + Header.fee .archive B + 1 + Header.fee .key B + 1 + Header.fee .rational B + 1 + Header.fee .base B + 1 + Header.fee .modulus B + 1 + (B+2)) := by
  have t0 := Wire.run (v .width) 4 15 (src a p q s u matrix)
  have t1 := Wire.thenCall t0 (v .rows) 4 16
  have t2 := Wire.thenCall t1 (v .marks) 4 17
  have t3 := Wire.thenCall t2 (v .archive) 4 18
  have t4 := Wire.thenCall t3 (v .key) 4 19
  have t5 := Wire.thenCall t4 (v .rational) 4 20
  have t6 := Wire.thenCall t5 (v .base) 4 21
  have t7 := Wire.thenCall t6 (v .modulus) 4 22
  have h : (tape a.h).length ≤ B := by
    rw [TreeIO.tape_len];exact w
  exact Wire.close (Wire.thenErase t7 4 _ h) (by intro i;fin_cases i <;> rfl)
theorem align {P : Block Slot} {x y u v : Mem} {m n : ℕ} (r : P.Exec x y m)
    (a : ∀ i,x i=u i) (b : ∀ i,y i=v i) (e : m=n) : P.Exec u v n := by
  rw [← funext a,← funext b,← e]
  exact r

theorem exec (v : Valid z ctx M) :
    block.Exec (packed z ctx) (ready z) (cost M z) := by
  have r := perform (args z ctx) (retained z.call.archive.privateRows) (pivots z.call.archive.pivotRows)
    (scalars z.scalars) (Rational.Build.Prepare.source z.call.F) (Chart.data z)
    (allowance M z) (fun o=>Header.exec o v) (Header.header_len v)

  refine align r ?_ ?_ ?_
  · intro t
    simp only [src,packed,args]
    fin_cases t <;> rfl
  · intro t
    simp only [dst,ready,args]
    fin_cases t <;> rfl
  · rfl

theorem rate (late : 15≤k) {m : Cost (Final k)} (h : Rate 0 m) :
    Rate 0 (fun N z=>cost (m N z) z) := by
  have a := Header.rate late h
  exact Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Header.fee_rate .width a)
    (Header.fee_rate .rows a))
    (Header.fee_rate .marks a))
    (Header.fee_rate .archive a))
    (Header.fee_rate .key a))
    (Header.fee_rate .rational a))
    (Header.fee_rate .base a))
    (Header.fee_rate .modulus a))
    (Wire.clear_rate a)

end Distribute
end Build
end
end BitTape.Packing
#print axioms BitTape.Packing.Build.Distribute.exec
#print axioms BitTape.Packing.Build.Distribute.rate
