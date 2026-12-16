module

public import BitTapePackHeaderRun
public import BitTapePackChart
public import BitTapePackWire
public import BitTapePackPush
public import BitTapePackTrimRun

@[expose] public section

/-! Physical banks at each of the five preparation boundaries. Every
port comes from the same finite allocation. Registers not listed in
the corresponding layout are blank. -/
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

def initial (z : Final k N) (ctx : T) : Mem := fun i=>match i.val with
  | 0 => retained z.call.archive.privateRows
  | 1 => pivots z.call.archive.pivotRows
  | 2 => scalars z.scalars
  | 3 => bin z.start
  | 4 => tape ctx
  | 5 => bin k
  | 6 => bin N
  | 7 => Rational.Build.Prepare.source z.call.F
  | 8 => bin (raw k N)
  | 9 => bin z.call.mark
  | _ => []

def measured (z : Final k N) (ctx : T) : Mem := fun i=>match i.val with
  | 0 => retained z.call.archive.privateRows
  | 1 => pivots z.call.archive.pivotRows
  | 2 => scalars z.scalars
  | 3 => bin z.start
  | 4 => tape (state ctx z.call.rows (target z))
  | 5 => bin k
  | 6 => bin N
  | 7 => Rational.Build.Prepare.source z.call.F
  | 8 => bin (raw k N)
  | 9 => bin z.call.mark
  | 11 => Survey.records (Survey.table z) 0
  | _ => []

def ranked (z : Final k N) (ctx : T) : Mem := fun i=>match i.val with
  | 0 => retained z.call.archive.privateRows
  | 1 => pivots z.call.archive.pivotRows
  | 2 => scalars z.scalars
  | 3 => bin z.start
  | 4 => tape (state ctx z.call.rows (target z))
  | 5 => bin k
  | 6 => bin N
  | 7 => Rational.Build.Prepare.source z.call.F
  | 8 => bin (raw k N)
  | 9 => bin z.call.mark
  | 11 => Chart.data z
  | 13 => bin z.call.chart.1
  | 14 => Trim.tally z.call.chart.1
  | _ => []

def packed (z : Final k N) (ctx : T) : Mem := fun i=>match i.val with
  | 0 => retained z.call.archive.privateRows
  | 1 => pivots z.call.archive.pivotRows
  | 2 => scalars z.scalars
  | 4 => tape (args z ctx).h
  | 7 => Rational.Build.Prepare.source z.call.F
  | 11 => Chart.data z
  | 14 => Trim.tally z.call.chart.1
  | _ => []

def ready (z : Final k N) : Mem := fun i=>match i.val with
  | 0 => retained z.call.archive.privateRows
  | 1 => pivots z.call.archive.pivotRows
  | 2 => scalars z.scalars
  | 7 => Rational.Build.Prepare.source z.call.F
  | 11 => Chart.data z
  | 14 => Trim.tally z.call.chart.1
  | 15 => Trim.tally (Chart.w z)
  | 16 => bin z.call.rows
  | 17 => Trim.tally z.call.mark
  | 18 => tape (Archive.header (Archive.W z) N.size)
  | 19 => Tickets.template (Archive.W z)
  | 20 => Rational.Build.zeros (Rational.Build.Live.width z.call)
  | 21 => Pick.Scalar.num N.size (z.start%N)
  | 22 => Pick.Scalar.num N.size N
  | _ => []

def deliver (z : Final k N) : Mem := fun i=>match i.val with
  | 11 => Trial.matrix (front (actual z.call)) (Chart.w z)
  | 14 => Trim.tally z.call.chart.1
  | 15 => Trim.tally (Chart.w z)
  | 16 => bin z.call.rows
  | 17 => Trim.tally z.call.mark
  | 19 => Tickets.template (Archive.W z)
  | 20 => Rational.Build.zeros (Rational.Build.Live.width z.call)
  | 21 => Pick.Scalar.num N.size (z.start%N)
  | 22 => Pick.Scalar.num N.size N
  | 24 => Pick.source (Archive.W z) z.call.archive (Pick.Content.body z.call.archive)
  | 25 => Chrono.Scalar.table (Archive.W z) z.scalars
  | 26 => Rational.Build.Prepare.source z.call.F
  | _ => []


def trimLink : Link Trim.Port Port where
  toSlot
    | .width => some .x
    | .src => some .out
    | _ => none
  fromSlot
    | .x => some .width
    | .out => some .src
  forward := by intro i j e;cases i <;> cases e <;> rfl
  backward := by intro i j e;cases i <;> cases e <;> rfl
def convert := trimLink.subcall Trim.block

theorem convert_aux {x y : L} {n w : ℕ}
    (a : Trim.block.Exec (Trim.setup x w) (Trim.setup y w) n) :
    convert.Exec (bank (Trim.tally w) x) (bank (Trim.tally w) y) n :=
  trimLink.subrun a (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i e;cases i <;> cases e)

theorem convert_run (z : Final k N) :
    convert.Exec (bank (Trim.tally (Chart.w z)) (Chart.data z))
      (bank (Trim.tally (Chart.w z)) (Trial.matrix (front (actual z.call)) (Chart.w z)))
      (Trim.price (Chart.u z) (Chart.w z) z.call.entries) := by
  have a := Trim.run (Chart.narrow z) (Rank.withRank (Chart.es z))
  rw [Chart.incidence,show (Rank.withRank (Chart.es z)).length=z.call.entries by
    rw [Rank.withRank,List.length_map,Chart.entries]] at a
  exact convert_aux a

end Build
end
end BitTape.Packing
#print axioms BitTape.Packing.Build.convert_run
