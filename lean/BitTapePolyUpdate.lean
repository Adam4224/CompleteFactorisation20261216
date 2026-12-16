module

public import BitTapePolyUpdatePorts

@[expose] public section

/-! Euclidean coefficient update. Erase the intermediate product before
returning the raw next coefficient polynomial. Trimming is separate. -/
namespace BitTape.PolyUpdate
open SparseRecoveryCodec (Code PolyTape plus times scale)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

attribute [local instance] eqStep eqTimes
local instance eqPC : DecidableEq PC := inferInstance

def price (k m n a : ℕ) := 3000*(m+1)*(a+m+n+1)*(k+1)^3

theorem priced {k m n a p : ℕ} (hp : p ≤ m+n) :
    PolyTimes.price k m n+1+(PolyPlus.price k a p+1+(p*(k+1)+1)) ≤ price k m n a := by
  calc
    _ ≤ PolyTimes.price k m n+1+(PolyPlus.price k a (m+n)+1+((m+n)*(k+1)+1)) := by
      unfold PolyPlus.price
      gcongr
    _ ≤ _ := by
      unfold PolyTimes.price PolyPlus.price price
      ring_nf
      omega

theorem run (s : Seed k) (q b a : PolyTape k) :
    let f := seedWord s
    Runs rule start (setup (literal f) (poly q) (poly b) (poly a) [])
      done (setup (literal f) [] (poly b) (poly a) (poly (plus a (times f q b))))
      (price k q.length b.length a.length) := by
  intro f
  let p := times f q b
  have h := (PolyTimes.run s q b).wire timesPort (setup [] [] [] (poly a) [])
  rw [times_bank,times_bank] at h
  have g := (PolyPlus.run a p).wire addPort (setup (literal f) [] (poly b) [] [])
  rw [add_bank,add_bank] at g
  have u := (Erase.right (poly p)).wire erasePort
    (setup (literal f) [] (poly b) (poly a) (poly (plus a p)))
  rw [erase_bank,erase_bank,BitTape.Field.poly_length] at u
  exact (h.follow (timesPort.stopped PolyTimes.stopped)
    (g.follow (addPort.stopped PolyPlus.stopped) u)).mono (priced (BitSparseRecovery.times_length f q b))

theorem halts (s : Seed k) (q b a : PolyTape k) (p : ℕ) (r : Stream) :
    let f := seedWord s
    (compile rule done).Halts r (enter start (setup (literal f) (poly q) (poly b) (poly a) []) p)
      (enter done (setup (literal f) [] (poly b) (poly a) (poly (plus a (times f q b)))) p)
      (2*price k q.length b.length a.length) :=
  (run s q b a).halts stopped p r

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.PolyUpdate
#print axioms BitTape.PolyUpdate.run
#print axioms BitTape.PolyUpdate.halts
