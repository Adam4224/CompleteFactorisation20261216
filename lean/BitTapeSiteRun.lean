module

public import BitTapeSiteMasks

@[expose] public section

/-! Joint preparation and all observations, from the row-major
matrix representation. The time bound includes every mask, switch,
rewind, loop iteration and final output reversal. -/
namespace BitTape.Site
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open SparseSolverField (Seed)
open SparseRecoveryCodec (Code)
open BitTape.Pass (vector weight)
set_option maxHeartbeats 6500000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096

local instance eqSample : DecidableEq Sample.PC := inferInstance
local instance eqObserve : DecidableEq Observe.PC := inferInstance
local instance eqMask : DecidableEq MaskPC := inferInstance

abbrev PC := (Orient.PC ⊕ Zero.PC ⊕ Zero.PC) ⊕ MaskPC ⊕ Observe.PC
def start : PC := .inl headStart
def done : PC := .inr (.inr Observe.done)
def readout := chain build maskDone (observer.wire Observe.rule) Observe.start
def rule : Rule Stack Cell PC := chain headers headDone readout (.inl maskStart)
theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (observer.stopped Observe.stopped))

def ticks (i m n w k t : ℕ) :=
  headerFee i w k m n + 1 + (maskFee m n k + 1 + Observe.price i i m n w k t)

def bound (i m n w k t : ℕ) :=
  1000*(i+m+n+1)*(w+k+3)^3 + 500*(t+1)*(i+m+n+1)*(w+k+3)^2

theorem fits (i m n w k t : ℕ) : 2*ticks i m n w k t ≤ bound i m n w k t := by
  have j := Observe.price_le i i m n w k t
  unfold ticks headerFee maskFee MaskPrepare.price Zero.price Orient.price Orient.sortPrice bound
  ring_nf at j ⊢
  omega

variable {m n k w : ℕ}

theorem same_weight (a : Table m (List (Fin n))) (hn : n ≤ 2^w)
    (nd : ∀ i,(a.get i).Nodup) : weight (columns a.get) = weight a := by
  unfold weight
  rw [←Orient.swapped a hn nd,List.length_map,SparseSequentialJoin.sortedEdges,List.length_mergeSort]

variable (s : Seed k) (a : Table m (List (Fin n)))
variable (d : Table m (Code k)) (e : Table n (Code k)) (u : Table m (Code k))
variable (t : ℕ) (x : Table m (Code k))

noncomputable def initial (w : ℕ) : Layout :=
  raw (source s d e u w t x) w k m n (edges a.get)

noncomputable def finalLayout (w : ℕ) : Layout :=
  let bw := columns a.get
  let last := (Iterate.step s a bw d e)^[t] x
  placed (base (source s d e u w t x)) (result s a d e u w)
    (vector w last) ((Sample.samples s a bw d e u t x).flatMap ScaleRun.maskRow)

theorem run (hm : m ≤ 2^w) (hn : n ≤ 2^w) (nd : ∀ i,(a.get i).Nodup) :
    Runs rule start (bank (initial s a d e u t x w))
      done (bank (finalLayout s a d e u t x w)) (ticks (weight a) m n w k t) := by
  let b := source s d e u w t x
  have h := header_run b w k a hm hn nd
  have msk := masks_run s a d e u w t x
  have obs := (Observe.run s a (columns a.get) d e u hm hn t x).wire observer (bank (base b))
  rw [observe_bank,observe_bank,same_weight a hn nd] at obs
  exact h.follow headers_stop (msk.follow build_stop obs)

theorem halts (hm : m ≤ 2^w) (hn : n ≤ 2^w) (nd : ∀ i,(a.get i).Nodup) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r (enter start (bank (initial s a d e u t x w)) p)
      (enter done (bank (finalLayout s a d e u t x w)) p) (bound (weight a) m n w k t) :=
  ((run s a d e u t x hm hn nd).toMachine stopped p r).mono (fits _ _ _ _ _ _)
    |>.halts (by simp [compile,enter])

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.Site
#print axioms BitTape.Site.halts
#print axioms BitTape.Site.finite
