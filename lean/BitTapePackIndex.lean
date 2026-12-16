module

public import BitTapePackRegisters

@[expose] public section

/-! Size both radix tapes, emit one record per occurrence, form
the dense column IDs and convert the column count to a tally. -/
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
namespace Index

def block : Block Slot :=
  (((((Wire.call (Survey.Before.block false) 4 12).seq (Wire.call (Survey.Before.block true) 4 13)).seq (Wire.call (Wire.walk Emit.fast.code) 12 11)).seq (Wire.call Wire.rank 13 11)).seq (Block.clear 12)).seq (Wire.call Wire.expand 13 14)

def cost (M : ℕ) (z : Final k N) :=
  (Survey.Before.cost false (allowance M z)) + 1 +
  (Survey.Before.cost true (allowance M z)) + 1 +
  (Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap (Chart.u z))) z.call.rows) + 1 +
  (Rank.price (Chart.u z) z.call.entries) + 1 +
  (4*(Chart.u z)+1+2) + 1 +
  (Expand.price z.call.chart.1.size z.call.chart.1)

def src (p q s a k N u r j : L) (h : T) (v : L) : Mem := fun i=>match i.val with
  | 0 => p
  | 1 => q
  | 2 => s
  | 3 => a
  | 4 => tape h
  | 5 => k
  | 6 => N
  | 7 => u
  | 8 => r
  | 9 => j
  | 11 => v
  | _ => []

def dst (p q s a k N u r j : L) (h : T) (d : L) (n : ℕ) : Mem := fun i=>match i.val with
  | 0 => p
  | 1 => q
  | 2 => s
  | 3 => a
  | 4 => tape h
  | 5 => k
  | 6 => N
  | 7 => u
  | 8 => r
  | 9 => j
  | 11 => d
  | 13 => bin n
  | 14 => Trim.tally n
  | _ => []

theorem perform (p q s a k N u r j : L) {h : T} {v d y : L} {n w m B H : ℕ}
    (f : (Survey.Before.block false).Exec (bank (tape h) [])
      (bank (tape h) (tape (num w))) (Survey.Before.cost false B))
    (g : (Survey.Before.block true).Exec (bank (tape h) [])
      (bank (tape h) (Rank.zeros w)) (Survey.Before.cost true B))
    (emit : Walk.Rounds Emit.fast.code (Emit.fast.fee (Emit.cap w)) v (num w) y (num w) m)
    (rank : Rank.block.Exec (Rank.setup y [] (Rank.zeros w)) (Rank.setup d [] (bin n)) H) :
    block.Exec (src p q s a k N u r j h v) (dst p q s a k N u r j h d n)
      (Survey.Before.cost false B+1+Survey.Before.cost true B+
      1+Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap w)) m+1+H+1+(4*w+1+2)+
      1+Expand.price n.size n) := by
  have t0 := Wire.run f 4 12 (src p q s a k N u r j h v)
  have t1 := Wire.thenCall t0 g 4 13
  have t2 := Wire.thenCall t1 (Wire.walk_run emit) 12 11
  have t3 := Wire.thenCall t2 (Wire.rank_run rank) 13 11
  have le : (tape (num w)).length≤4*w+1 := by
    rw [TreeIO.tape_len]
    exact (Genus.width_num _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.size_le.mpr Nat.lt_two_pow_self)) _)
  have t4 := Wire.thenErase t3 12 _ le
  exact Wire.close (Wire.thenCall t4 (Wire.expand_run n) 13 14) (by intro i;fin_cases i <;> rfl)

theorem align {P : Block Slot} {x y u v : Mem} {m n : ℕ} (r : P.Exec x y m)
    (a : ∀ i,x i=u i) (b : ∀ i,y i=v i) (e : m=n) : P.Exec u v n := by
  rw [← funext a,← funext b,← e]
  exact r

theorem exec (v : Valid z ctx M) :
    block.Exec (measured z ctx) (ranked z ctx) (cost M z) := by
  have r := perform (w:=Chart.u z) (retained z.call.archive.privateRows) (pivots z.call.archive.pivotRows)
    (scalars z.scalars) (bin z.start) (bin k) (bin N) (Rational.Build.Prepare.source z.call.F)
    (bin (raw k N)) (bin z.call.mark)
    (Survey.Before.exec false (info z ctx) (Header.allowed v).2)
    (Survey.Before.exec true (info z ctx) (Header.allowed v).2)
    (Chart.emit z) (Chart.rank z)

  refine align r ?_ ?_ ?_
  · intro t
    simp only [src,measured]
    all_goals fin_cases t <;> rfl
  · intro t
    simp only [dst,ranked]
    all_goals fin_cases t <;> rfl
  · rfl

theorem u_rate (late : 15≤k) : Rate 0 (fun N (z : Final k N)=>Chart.u z) :=
  ((Metrics.rows late).size.add (Metrics.largest late)).add (.c 1)

theorem rate (late : 15≤k) {m : Cost (Final k)} (h : Rate 0 m) :
    Rate (base k) (fun N z=>cost (m N z) z) := by
  have a := Metrics.rows late
  have b := Metrics.cols late
  have c := Header.rate late h
  have u := u_rate late
  have t := Emit.fast.fee_rate ((Rate.c 20).left ((u.add (.c 1)).pow 2))
  have exp := (Rate.c 5).left (((b.size.widen b.sign).add b).add ((Rate.c 1).widen b.sign))
  exact Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq ((Survey.Before.rate false c).widen a.sign)
    ((Survey.Before.rate true c).widen a.sign))
    (Walk.price_rate Emit.fast.code t a))
    (Rank.cost_rate u (Metrics.entries late)))
    ((Wire.clear_rate (((Rate.c 4).left u).add (.c 1))).widen a.sign))
    (exp)

end Index
end Build
end
end BitTape.Packing
#print axioms BitTape.Packing.Build.Index.exec
#print axioms BitTape.Packing.Build.Index.rate
