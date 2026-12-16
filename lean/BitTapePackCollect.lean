module

public import BitTapePackRegisters

@[expose] public section

/-! Merge the scalar binary fields into the same short context.
The denominator tape stays opaque and occupies its own register. -/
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
namespace Collect

def block : Block Slot :=
  (((((Wire.call Push.block 4 13).seq (Wire.call Push.block 4 9)).seq (Wire.call Push.block 4 8)).seq (Wire.call Push.block 4 5)).seq (Wire.call Push.block 4 6)).seq (Wire.call Push.block 4 3)

def cost (_M : ℕ) (z : Final k N) :=
  (Push.price (z.call.chart.1)) + 1 +
  (Push.price (z.call.mark)) + 1 +
  (Push.price (raw k N)) + 1 +
  (Push.price (k)) + 1 +
  (Push.price (N)) + 1 +
  (5*(N.size+3)+2)

def src (a : Header.Args) (p q s u matrix : L) : Mem := fun i=>match i.val with
  | 0 => p
  | 1 => q
  | 2 => s
  | 3 => bin a.start
  | 4 => tape (state a.ctx a.m a.d)
  | 5 => bin a.k
  | 6 => bin a.N
  | 7 => u
  | 8 => bin a.raw
  | 9 => bin a.j
  | 11 => matrix
  | 13 => bin a.n
  | 14 => Trim.tally a.n
  | _ => []

def dst (a : Header.Args) (p q s u matrix : L) : Mem := fun i=>match i.val with
  | 0 => p
  | 1 => q
  | 2 => s
  | 4 => tape a.h
  | 7 => u
  | 11 => matrix
  | 14 => Trim.tally a.n
  | _ => []

theorem perform (a : Header.Args) (p q s u matrix : L) (h : a.start.size ≤ a.N.size+3) :
    block.Exec (src a p q s u matrix) (dst a p q s u matrix)
      (Push.price a.n+1+Push.price a.j+1+Push.price a.raw+1+Push.price a.k+1+Push.price a.N+1+(5*(a.N.size+3)+2)) := by
  let h0 := (state a.ctx a.m a.d)
  have a0 := Push.run a.n h0
  have b0 := Wire.run a0 4 13 (src a p q s u matrix)
  let h1 := T.pair (num a.n) h0
  have a1 := Push.run a.j h1
  have b1 := Wire.thenCall b0 a1 4 9
  let h2 := T.pair (num a.j) h1
  have a2 := Push.run a.raw h2
  have b2 := Wire.thenCall b1 a2 4 8
  let h3 := T.pair (num a.raw) h2
  have a3 := Push.run a.k h3
  have b3 := Wire.thenCall b2 a3 4 5
  let h4 := T.pair (num a.k) h3
  have a4 := Push.run a.N h4
  have b4 := Wire.thenCall b3 a4 4 6
  let h5 := T.pair (num a.N) h4
  have a5 := Push.run (a.start) h5
  have l := a5.mono (show Push.price a.start ≤ 5*(a.N.size+3)+2 by
    unfold Push.price;omega)
  have b5 := Wire.thenCall b4 l 4 3
  exact Wire.close b5 (by intro i;fin_cases i <;> rfl)
theorem align {P : Block Slot} {x y u v : Mem} {m n : ℕ} (r : P.Exec x y m)
    (a : ∀ i,x i=u i) (b : ∀ i,y i=v i) (e : m=n) : P.Exec u v n := by
  rw [← funext a,← funext b,← e]
  exact r

theorem exec (v : Valid z ctx M) :
    block.Exec (ranked z ctx) (packed z ctx) (cost M z) := by
  have r := perform (args z ctx) (retained z.call.archive.privateRows) (pivots z.call.archive.pivotRows)
    (scalars z.scalars) (Rational.Build.Prepare.source z.call.F) (Chart.data z) v.start

  refine align r ?_ ?_ ?_
  · intro t
    simp only [src,ranked,args]
    fin_cases t <;> rfl
  · intro t
    simp only [dst,packed,args]
    fin_cases t <;> rfl
  · simp only [args,cost]

theorem rate (late : 15≤k) {m : Cost (Final k)} (_h : Rate 0 m) :
    Rate 0 (fun N z=>cost (m N z) z) := by
  have fee {p : Cost (Final k)} (b : Rate 0 p) :
      Rate 0 (fun N z=>5*p N z+2) := ((Rate.c 5).left b).add (.c 2)
  exact Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (fee (Metrics.cols late).size)
    (fee (Metrics.marks late).size))
    (fee (Final.raw_rate late).size))
    (Rate.c (Push.price k)))
    (fee Rate.bits))
    (fee (Rate.bits.add (.c 3)))

end Collect
end Build
end
end BitTape.Packing
#print axioms BitTape.Packing.Build.Collect.exec
#print axioms BitTape.Packing.Build.Collect.rate
