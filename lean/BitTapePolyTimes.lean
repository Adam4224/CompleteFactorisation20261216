module

public import BitTapePolyTimesStep

@[expose] public section

/-! Physical Horner multiplication consumes only the left operand.
One reversal of its coefficient order permits evaluation by complete
sequential scans of the retained right operand and running product. -/
namespace BitTape.PolyTimes
open SparseRecoveryCodec (Code PolyTape plus times scale)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

open BitTape.Replay
open BitSparseRecovery (times_length)
open Sparse (encode)

local instance eqStep : DecidableEq Step := inferInstance
local instance eqPC : DecidableEq PC := inferInstance

def price (k m n : ℕ) := 1600*(m+1)*(m+n+1)*(k+1)^3

theorem walk (s : Seed k) (q b : PolyTape k) (extra : L) {m : ℕ} (len : q.length ≤ m) :
    let f := seedWord s
    Runs loop While.start (frame (literal f) (poly q.reverse++extra) (poly b) [])
      While.start (frame (literal f) extra (poly b) (poly (times f q b)))
      (q.length * unitPrice k m b.length) := by
  intro f
  induction q generalizing extra with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact .refl _ _
  | cons x q ih =>
    rw [List.length_cons] at len
    have u := ih (word x++extra) (by omega)
    have h := once s x extra b (times f q b) (m:=m)
      ((times_length f q b).trans (by omega))
    have eq : poly (x::q).reverse ++ extra = poly q.reverse ++ (word x++extra) := by
      simp [poly]
    rw [eq,List.length_cons,Nat.succ_mul]
    exact u.trans h

theorem rev (f : L) (q b : PolyTape k) :
    Runs (revPort.wire Reverse.rule) Reverse.start (setup f (poly q) (poly b) [])
      Reverse.done (frame f (poly q.reverse) (poly b) []) (2*(q.length*(k+1))+q.length+1) := by
  have h := (Reverse.walk (q.map encode) []).wire revPort (setup f [] (poly b) [])
  rw [rev_store,rev_store,List.append_nil,Reverse.price,List.length_map,
    ← List.map_reverse,List.flatMap_map,List.flatMap_map] at h
  rw [←BitTape.Field.poly_length q]
  exact h

theorem price_le (k m n : ℕ) :
    2*(m*(k+1))+m+1+1+(m*unitPrice k m n+1) ≤ price k m n := by
  unfold unitPrice price
  ring_nf
  omega

theorem run (s : Seed k) (q b : PolyTape k) :
    let f := seedWord s
    Runs rule start (setup (literal f) (poly q) (poly b) [])
      done (setup (literal f) [] (poly b) (poly (times f q b)))
      (price k q.length b.length) := by
  intro f
  have h := walk s q b [] le_rfl
  dsimp only at h
  rw [List.append_nil] at h
  have l : Runs loop While.start (frame (literal f) (poly q.reverse) (poly b) [])
      While.done (setup (literal f) [] (poly b) (poly (times f q b)))
      (q.length*unitPrice k q.length b.length+1) := h.trans (While.exit rfl)
  exact ((rev (literal f) q b).follow (revPort.stopped Reverse.stopped) l).mono (price_le _ _ _)

theorem halts (s : Seed k) (q b : PolyTape k) (p : ℕ) (r : Stream) :
    let f := seedWord s
    (compile rule done).Halts r (enter start (setup (literal f) (poly q) (poly b) []) p)
      (enter done (setup (literal f) [] (poly b) (poly (times f q b))) p)
      (2*price k q.length b.length) :=
  (run s q b).halts stopped p r

end BitTape.PolyTimes
#print axioms BitTape.PolyTimes.run
#print axioms BitTape.PolyTimes.halts
