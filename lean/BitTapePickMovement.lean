module

public import BitTapePickPayload

@[expose] public section

/-! Specialize the joint deadline to reached public invocations.
The log may occupy the full raw capacity. Its length enters once. -/
noncomputable section
namespace BitTape.Pick.Live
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
set_option maxHeartbeats 320000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 50000
variable {m n k N : ℕ}

open Content (body)
open RetainedBitPreparation (orderedRows)

theorem packed_le {X : Type} (f : X → List Bool) (rows : List X) (b : ℕ)
    (le : ∀ x, (f x).length≤b) :
    (bodies f rows).length ≤ rows.length*(b+1) := by
  induction rows with
  | nil => simp [bodies]
  | cons r rs ih =>
    have h := le r
    simp only [bodies,List.flatMap_cons,List.length_append,ScaleRun.maskRow,bits,List.length_map,
      List.length_cons,List.length_nil,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

def dense (x : Call k N) : Final k N where
  call := { x with payload := List.replicate x.rows (0,0) }
  start := 0
  scalars := []
  count := Nat.zero_le _
  indices _ h := by cases h
  dense := List.length_replicate

def budget (x : Call k N) (l : ℕ) :=
  Join.cost (weight (front (actual x))) (Fintype.card (Fin x.rows))
    (Fintype.card (Fin x.chart.1)) (count x.archive) (raw k N) l
    (source (Stage.width x.archive) x.archive (body x.archive)).length N.size

theorem exact_time (x : Call k N) (xs : Stage.Log N) :
    Join.time (actual x) x.archive (body x.archive) xs = budget x xs.length := rfl

variable (late : 15≤k)
include late

theorem payload_rate : Rate (base k)
    (fun N (x : Call k N)=>Join.volume x.archive (body x.archive)) := by
  have w := ((Rate.bits (X:=Call k)).size.add (Rate.c 1)).add (Rate.small (BitYBackend.bound_small k))
  have lim := (Rate.c 2).left (w.add (Rate.c 1))
  refine ((Call.rows_rate late).right (lim.add (Rate.c 1))).mono ?_
  filter_upwards [Call.reached late] with N h
  intro x
  unfold Join.volume
  rw [show x.rows=(orderedRows x.archive).length from (count_eq x.archive).symm]
  apply packed_le
  intro r
  have bound := ((h x).2 r).1
  exact (Content.body_bound _ _).trans (by gcongr)

theorem raw_rate : Rate (2*base k) (fun N (_ : Call k N)=>raw k N) :=
  (Final.raw_rate late).pull fun _ x=>dense x

theorem metadata_rate : Rate (base k)
    (fun N (x : Call k N)=>(source (Stage.width x.archive) x.archive (body x.archive)).length) :=
  Join.source_rate (raws:=fun N _=>raw k N) (ks:=fun N _=>N.size)
    (fun N (x : Call k N)=>x.archive) (fun _ x=>body x.archive)
    (Call.rows_rate late) (raw_rate late) (payload_rate late)

theorem budget_rate : Rate (2*base k) (fun N (x : Call k N)=>budget x (raw k N)) := by
  have h := (Call.visits_rate late).mono (g:=fun N (x : Call k N)=>weight (front (actual x)))
    (Eventually.of_forall fun _ x=>sparsity x)
  have m := Call.rows_rate late
  have n := Call.columns_rate late
  have b := raw_rate late
  simp only [budget,Fintype.card_fin]
  exact Join.rate h m n m.double b b (metadata_rate late).double Rate.bits

theorem movement {X : ℕ → Type} (x : ∀ N, X N → Call k N) (l : Cost X)
    (hl : ∀ N z, l N z ≤ raw k N) :
    Rate (2*base k) (fun N z=>budget (x N z) (l N z)) := by
  refine ((budget_rate late).pull x).mono (Eventually.of_forall ?_)
  intro N z
  have h := hl N z
  unfold budget Join.cost Join.ticks Stage.cost Chrono.Plain.price
  gcongr

theorem final_rate : Rate (2*base k) (fun N (x : Final k N)=>budget x.call x.scalars.length) :=
  movement (X:=Final k) late (fun _ x=>x.call) (fun _ x=>x.scalars.length) (fun _ x=>x.count)

end BitTape.Pick.Live
#print axioms BitTape.Pick.Live.payload_rate
#print axioms BitTape.Pick.Live.final_rate
