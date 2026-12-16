module

public import BitTapePackMatrix
public import BitTapePackEmitRun
public import BitTapePackSurveyRows

@[expose] public section

/-! Prepare the installed chart on each reached archive. The number
of dense columns comes from the distinct counter in the very same
pass that generates the rank of each occurrence. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 60000

open BitYBackend (Final)
open SparseSequentialProducts (edges)
open BitSparseCost (front)
open Pick.Live (actual)
open BitSparseResidentLayout (archiveFlags archiveSupports)
open RetainedColumnCodes (code)
open Survey (table main aux target)
open Emit (pairs space)
noncomputable section
variable {k N : ℕ}
namespace Chart

variable (z : Final k N)
def w := (z.call.rows+z.call.chart.1).size
def u := space z.call.rows (target z)
def es := pairs (table z) 0
def data := Orient.raw (u z) (Rank.withRank (es z))

theorem table_eq :
    table z = (archiveFlags z.call.F z.call.archive.privateRows z.call.archive.pivotRows).map
      (List.map (code z.call.F.probeCount)) := by
  simp only [table,main,aux,Survey.keys,archiveFlags,LiteralPublicFlags.flags,List.map_append,
    List.map_map,Function.comp_def]

theorem card : (Rank.order (es z)).length=z.call.chart.1 := by
  rw [es,table_eq]
  rw [←Matrix.incidences,Matrix.index (RetainedColumnCodes.injective _),List.length_map]
  unfold BitYBackend.Call.chart
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]

theorem entries : (es z).length=z.call.entries := by
  rw [es,Emit.pairs_length,table_eq,←List.map_flatten,List.length_map]
  rfl

theorem forward {m n : ℕ} (rs : Fin m→ List (Fin n)) :
    edges rs = edges (BitSparseLiveReserve.fromSupports rs).forward.get :=
  congrArg edges (funext (fun i=>(BitSparseIndexed.get_tabulate rs i).symm))

theorem incidence :
    (Rank.withRank (es z)).map Prod.swap=edges (front (actual z.call)).get := by
  rw [actual,Pick.Live.forward,es,table_eq,←Matrix.incidences,
    Matrix.agree (RetainedColumnCodes.injective _) _ (BitYSparse.flags_length _ _ _)]
  unfold BitYBackend.Call.chart
  rw [BitFlagMountedCall.build_value,BitMountArchive.reached_value]
  exact forward (archiveSupports z.call.F z.call.archive.privateRows z.call.archive.pivotRows)

theorem cap : z.call.rows+(es z).length < 2^u z := by
  have t := Emit.room (table z)
  rw [Survey.table_len] at t
  exact t

theorem fit : Rank.Fit (u z) (es z) := by
  have t := Emit.fits (table z)
  rw [Survey.table_len] at t
  exact t

theorem narrow : w z ≤ u z := by
  rw [w,←card]
  exact Nat.size_le.mpr ((Nat.add_le_add_left (Rank.order_le (fit z)) _).trans_lt (cap z))

theorem ordered : Rank.Ordered (es z) := by
  apply Emit.ordered
  intro xs hx
  rcases List.mem_append.mp hx with a|b
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp a
    exact Survey.strict _ _ _
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp b
    exact Survey.strict _ _ _

theorem rank :
    Rank.block.Exec (Rank.setup (Emit.stream (u z) (table z) 0) [] (Rank.zeros (u z)))
      (Rank.setup (data z) [] (Compact.bin z.call.chart.1)) (Rank.price (u z) z.call.entries) := by
  have t := Rank.run (fit z) (by have := cap z;omega) (ordered z)
  rw [card z,entries z] at t
  simpa only [Emit.stream,Orient.raw,data,Rank.withRank,List.map_map,Function.comp_def,
    Prod.fst_swap,Prod.snd_swap,es] using t

theorem emit :
    Rounds Emit.fast.code (Emit.fast.fee (Emit.cap (u z)))
      (Survey.records (table z) 0) (num (u z))
      (Emit.stream (u z) (table z) 0) (num (u z)) z.call.rows := by
  have t := Emit.compiled (table z)
  rw [Survey.table_len] at t
  exact t

end Chart
end
end BitTape.Packing
#print axioms BitTape.Packing.Chart.incidence
#print axioms BitTape.Packing.Chart.rank
