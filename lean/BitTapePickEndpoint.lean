module

public import BitTapePickPhysical

@[expose] public section

/-! The movable deadline covers all choices of the marked row and
all random samples. The validity proof needs no separate length or
support bound on the chronological input. -/
noncomputable section
namespace BitTape.Pick.Finish
open BitYBackend (Call Final Rate Cost)
open BitSparseResidentLayout (archiveFlags archiveSupports)
open BitSparseLiveReserve (Mounted fromSupports)
open BitSparseCost (front back)
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open SparsePrintedIteration (Pattern)
open NativeMixedLedger (Archive)
open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open BitTape.Pass (weight)
open _root_.Filter
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 100000
variable {k N : ℕ}
open Live (actual answer budget)
open Content (body)
open BitTape.Site (keyWidth key_fit)
open Scalar (num)
open SparseSolverField (Seed width)
open BitPublicFinalClock (foldRun selectRun)
open BitTape.Law (Input seeds)

variable (x : Call k N) (s : Seed (width (Fintype.card (Fin x.rows)))) (i : Fin x.rows)
variable (xs : Stage.Log N)

theorem length (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N) :
    xs.length≤raw k N := by
  have h : (xs.map Prod.fst).Nodup := order.imp (fun e=>ne_of_lt e)
  have le : (xs.map Prod.fst).toFinset ⊆ Finset.range (raw k N) := by
    intro a e
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
    exact Finset.mem_range.mpr (fit _ hr)
  simpa only [List.toFinset_card_of_nodup h,List.length_map,Finset.card_range] using
    Finset.card_le_card le

theorem movement (late : 15≤k) {X : ℕ → Type} (call : ∀ N, X N → Call k N)
    (log : ∀ N, X N → Stage.Log N)
    (order : ∀ N z, ((log N z).map Prod.fst).Pairwise (·<·))
    (fit : ∀ N z, ∀ a∈log N z, a.1 < raw k N) :
    Rate (2*base k) (fun N z=>time (call N z) (log N z)) := by
  have trial := Live.movement late call (fun N z=>(log N z).length)
    (fun N z=>length _ (order N z) (fit N z))
  have prod := Fold.rate ((Call.rows_rate late).pull call)
  exact (trial.add ((Rate.c 2).widen trial.sign)).add ((Rate.c 2).left prod.double)

theorem final_rate (late : 15≤k) :
    Rate (2*base k) (fun N (z : Final k N)=>time z.call z.scalars) := by
  have trial := Live.final_rate late
  have prod := Fold.rate ((Call.rows_rate late).pull fun N (z : Final k N)=>z.call)
  exact (trial.add ((Rate.c 2).widen trial.sign)).add ((Rate.c 2).left prod.double)

end BitTape.Pick.Finish
#print axioms BitTape.Pick.Finish.movement
#print axioms BitTape.Pick.Finish.final_rate
