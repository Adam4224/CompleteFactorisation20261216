module

public import BitTapePackIndex

@[expose] public section

/-! Rewrite the three original logs, merge the metadata and settle
the kept values, denominator and actual sparse matrix in their output slots. -/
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
namespace Deliver

def block : Block Slot :=
  ((((((((Wire.call convert 15 11).seq (Wire.call (Wire.walk Archive.main_code.code) 18 0)).seq (Wire.call (Wire.walk Archive.pivot_code.code) 18 1)).seq (Wire.call (Wire.walk Archive.scalar_code.code) 18 2)).seq (Block.clear 18)).seq (Wire.call Wire.Cat.block 0 1)).seq (mv 1 24)).seq (mv 2 25)).seq (mv 7 26)

def cost (M : ℕ) (z : Final k N) :=
  (Trim.price (Chart.u z) (Chart.w z) z.call.entries) + 1 +
  (Walk.price Archive.main_code.code (Archive.main_code.fee (Archive.extra (Archive.room M z))) z.call.archive.privateRows.length) + 1 +
  (Walk.price Archive.pivot_code.code (Archive.pivot_code.fee (Archive.extra (Archive.room M z))) z.call.archive.pivotRows.length) + 1 +
  (Walk.price Archive.scalar_code.code (Archive.scalar_code.fee (Archive.extra (Archive.room M z))) z.scalars.length) + 1 +
  (8*Archive.room M z+3+2) + 1 +
  (2*(z.call.archive.privateRows.length*(Archive.main_code.fee (Archive.extra (Archive.room M z))))+2) + 1 +
  (4*(z.call.archive.privateRows.length*(Archive.main_code.fee (Archive.extra (Archive.room M z))) + z.call.archive.pivotRows.length*(Archive.pivot_code.fee (Archive.extra (Archive.room M z))))+7) + 1 +
  (4*(z.scalars.length*(Archive.scalar_code.fee (Archive.extra (Archive.room M z))))+7) + 1 +
  (4*(Rational.Build.Prepare.source z.call.F).length+7)

def src (p q s d x c w r j h u v i n : L) : Mem := fun slot=>match slot.val with
  | 0 => p
  | 1 => q
  | 2 => s
  | 7 => d
  | 11 => x
  | 14 => c
  | 15 => w
  | 16 => r
  | 17 => j
  | 18 => h
  | 19 => u
  | 20 => v
  | 21 => i
  | 22 => n
  | _ => []

def dst (a x d y c w r j u v i n : L) : Mem := fun slot=>match slot.val with
  | 11 => y
  | 14 => c
  | 15 => w
  | 16 => r
  | 17 => j
  | 19 => u
  | 20 => v
  | 21 => i
  | 22 => n
  | 24 => a
  | 25 => x
  | 26 => d
  | _ => []

theorem perform {p q s d x y w a b e t : L} (c r j u v i n : L) {h : T}
    {W H A B D a₁ b₁ e₁ : ℕ}
    (trim : convert.Exec (bank w x) (bank w y) W)
    (scan : Walk.Rounds Archive.main_code.code A p h a h a₁)
    (more : Walk.Rounds Archive.pivot_code.code B q h b h b₁)
    (log : Walk.Rounds Archive.scalar_code.code D s h e h e₁)
    (le : (tape h).length≤H) (eq : t=a++b) :
    block.Exec (src p q s d x c w r j (tape h) u v i n) (dst t e d y c w r j u v i n)
      (W+1+Walk.price Archive.main_code.code A a₁+
      1+Walk.price Archive.pivot_code.code B b₁+1+Walk.price Archive.scalar_code.code D e₁+
      1+(H+2)+1+(2*(a₁*A)+2)+1+(4*(a₁*A+b₁*B)+7)+1+(4*(e₁*D)+7)+1+(4*d.length+7)) := by
  subst t
  have t0 := Wire.run trim 15 11 (src p q s d x c w r j (tape h) u v i n)
  have t1 := Wire.thenCall t0 (Wire.walk_run scan) 18 0
  have t2 := Wire.thenCall t1 (Wire.walk_run more) 18 1
  have t3 := Wire.thenCall t2 (Wire.walk_run log) 18 2
  have t4 := Wire.thenErase t3 18 _ le
  have cat := (Wire.Cat.exec a b).mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2 scan.length) 2)
  have t5 := Wire.thenCall t4 cat 0 1
  have joined := Nat.add_le_add scan.length more.length
  rw [←List.length_append] at joined
  have t6 := Wire.thenMove t5 1 24 _ joined
  have t7 := Wire.thenMove t6 2 25 _ log.length
  have t8 := Wire.thenMove t7 7 26 d le_rfl
  exact Wire.close t8 (by intro o;fin_cases o <;> rfl)

theorem align {P : Block Slot} {x y u v : Mem} {m n : ℕ} (r : P.Exec x y m)
    (a : ∀ i,x i=u i) (b : ∀ i,y i=v i) (e : m=n) : P.Exec u v n := by
  rw [← funext a,← funext b,← e]
  exact r

theorem exec (v : Valid z ctx M) (r : Archive.reached z) :
    block.Exec (ready z) (deliver z) (cost M z) := by
  have le : (tape (Archive.header (Archive.W z) N.size)).length ≤ 8*Archive.room M z+3 := by
    rw [TreeIO.tape_len]
    exact Archive.header_size (by unfold Archive.room;omega) (by unfold Archive.room;omega)
  have ticket := perform (d:=Rational.Build.Prepare.source z.call.F)
    (Trim.tally z.call.chart.1) (bin z.call.rows) (Trim.tally z.call.mark)
    (Tickets.template (Archive.W z)) (Rational.Build.zeros (Rational.Build.Live.width z.call))
    (Pick.Scalar.num N.size (z.start%N)) (Pick.Scalar.num N.size N) (convert_run z)
    (Archive.kept_walk v r) (Archive.pivot_walk v r) (Archive.scalar_walk v) le
    (Archive.parts z.call.archive (Archive.W z))

  refine align ticket ?_ ?_ ?_
  · intro t
    simp only [src,ready]
    fin_cases t <;> rfl
  · intro t
    simp only [dst,deliver]
    fin_cases t <;> rfl
  · rfl

theorem rate (late : 15≤k) {m : Cost (Final k)} (h : Rate 0 m) :
    Rate (2*base k) (fun N z=>cost (m N z) z) := by
  have a := (Metrics.kept late).double
  have b := (Metrics.pivots late).double
  have c := Metrics.count late
  have i := (Metrics.entries late).double
  have w := ((Metrics.rows late).add (Metrics.cols late)).size
  have u := Index.u_rate late
  have each := (((Rate.c 2).left u).add ((Rate.c 4).left w)).add (.c 12)
  have trim := Wire.clear_rate (i.right each)
  have d := Archive.rate late h
  have lim := ((Rate.c 10).left d).add (.c 10)
  have p := Archive.main_code.fee_rate lim
  have q := Archive.pivot_code.fee_rate lim
  have s := Archive.scalar_code.fee_rate lim
  have head := (((Rate.c 8).left d).add (.c 3)).widen a.sign
  exact Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (Wire.seq (trim)
    (Walk.price_rate _ p a))
    (Walk.price_rate _ q b))
    (Walk.price_rate _ s c))
    (Wire.clear_rate head))
    (Wire.cat_rate (a.right p)))
    (Wire.mv_rate ((a.right p).add (b.right q))))
    (Wire.mv_rate (c.right s)))
    (Wire.mv_rate ((Metrics.denom late).widen a.sign))

end Deliver
end Build
end
end BitTape.Packing
#print axioms BitTape.Packing.Build.Deliver.exec
#print axioms BitTape.Packing.Build.Deliver.rate
