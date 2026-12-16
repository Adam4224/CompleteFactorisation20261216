module

public import BitTapePickFinish

@[expose] public section

/-! Physical halting, readout and stream cursor for the joint program
on the actual reached chart. A private fold is emitted even if the
public side will later stop before it is needed. -/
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
set_option maxHeartbeats 280000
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

def fromInput (start p : ℕ) :=
  enter program.start (Block.fill program.Aux (initial x s i xs start)) p

def stoppedState (clock start p : ℕ) (r : Stream) :=
  enter program.done (Block.fill program.Aux (result x s i xs clock start
    (Pipeline.sample s (actual x) p r))) (p+Law.size (m x) (n x) (width (m x)))

def statusPort : Stack ⊕ program.Aux := .inl (.inl (.inl (.inl (.inr .status))))
def port (j : Join.Extra) : Stack ⊕ program.Aux := .inl (.inl (.inr j))
def residuePort : Stack ⊕ program.Aux := .inl (.inr .product)

theorem finite : Finite (Stack ⊕ program.Aux) ∧ Finite (Control (Stack ⊕ program.Aux) Cell program.PC) :=
  program.finite

variable (big : 1<N) (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N)
include big order fit

theorem halts (clock start p : ℕ) (r : Stream) :
    machine.Halts r (fromInput x s i xs start p) (stoppedState x s i xs clock start p r)
      (time x xs) := by
  let v := Packet.sample 0 (m x) (n x) (width (m x)) r p
  have h := (run x s i xs big clock start v order fit).paid p r
    ((Packet.covers_write r p v).mpr rfl)
  rw [Law.write_length,price_eq] at h
  exact h

theorem physical (clock start p : ℕ) (r : Stream) :
    let v := stoppedState x s i xs clock start p r
    let ans := (BitSparseCost.canonical s (actual x) i (Pipeline.sample s (actual x) p r)).reply
    let out := finish x xs clock start ans
    machine.Halts r (fromInput x s i xs start p) v (time x xs) ∧
      v.cursor = p+(3*x.rows+x.chart.1)*width x.rows ∧
      (v.tapes statusPort).head = some (.bit ans.isSome) ∧
      v.tapes (port .rows) = load (bodies (body x.archive) (selected x.archive ans)) ∧
      v.tapes (port .ok) = load (Fold.validity out) ∧
      v.tapes residuePort = load (num N.size (out.getD 1).val) ∧
      v.tapes (port .log) = load (Chrono.Scalar.table (Stage.width x.archive) xs) ∧
      v.tapes (port .data) = load (source (Stage.width x.archive) x.archive (body x.archive)) := by
  intro v ans out
  have h := halts x s i xs big order fit clock start p r
  have len : p+Law.size (m x) (n x) (width (m x)) = p+(3*x.rows+x.chart.1)*width x.rows := by
    simp only [m,n,Fintype.card_fin,Law.size]
  have valid := congrArg load (Fold.selected big clock start (ids x.archive ans) xs).1
  have read : (load [Cell.bit ans.isSome]).head = some (.bit ans.isSome) :=
    load_head [Cell.bit ans.isSome]
  refine ⟨h,?_,?_,?_,?_,?_,?_,?_⟩
  · exact len
  · exact read
  · simp only [v,ans,stoppedState,port,enter,mount,Block.fill,result,bank,clear,pending,Join.result,Join.bank]
    rfl
  · simp only [v,stoppedState,port,enter,mount,Block.fill,result,bank,clear,pending,Join.result,Join.bank]
    exact valid
  · simp only [v,ans,out,stoppedState,residuePort,enter,mount,Block.fill,result,bank]
    rfl
  · simp only [v,stoppedState,port,enter,mount,Block.fill,result,bank,clear,pending,Join.result,Join.bank]
  · simp only [v,stoppedState,port,enter,mount,Block.fill,result,bank,clear,pending,Join.result,Join.bank]

end BitTape.Pick.Finish
#print axioms BitTape.Pick.Finish.finite
#print axioms BitTape.Pick.Finish.physical
