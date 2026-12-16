module

public import BitTapePolyTimesPorts
public import BitSparseRecovery

@[expose] public section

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
open BitSparseRecovery (times_length scale_length plus_length)

def unitPrice (k m n : ℕ) := 1500*(m+n+1)*(k+1)^3

theorem priced {k m n a y : ℕ} (ha : a ≤ m+n) (hy : y ≤ m+n+1) :
    2*k+4+1+(FieldScale.price k n+1+(PolyPlus.price k n (a+1)+1+
      (k+1+(k+1+a*(k+1))+n*(k+1)+2*(y*(k+1))+5)))+2 ≤ unitPrice k m n := by
  unfold FieldScale.price PolyPlus.price unitPrice
  calc
    _ ≤ 2*k+4+1+((n+1)*(1200*(k+1)^3)+1+(3*((n+(m+n+1))*(k+1))+4+1+
          (k+1+(k+1+(m+n)*(k+1))+n*(k+1)+2*((m+n+1)*(k+1))+5)))+2 := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem once (s : Seed k) (x : Code k) (r : L) (b a : PolyTape k) {m : ℕ}
    (ha : a.length ≤ m+b.length) :
    let f := seedWord s
    Runs loop While.start (frame (literal f) (word x++r) (poly b) (poly a))
      While.start (frame (literal f) r (poly b) (poly (plus (scale f x b) (0::a))))
      (unitPrice k m b.length) := by
  intro f
  let l := literal f
  let p := scale f x b
  let y := plus p (0::a)
  have u := (Turn.extract x r (poly a)).wire turnPort (setup l [] (poly b) [])
  rw [turn_store,turn_store] at u
  have v := (FieldScale.run s x b).wire scalePort (frame l r [] (poly (0::a)))
  rw [scale_store,scale_store] at v
  have g := (PolyPlus.run p (0::a)).wire addPort (store l [] r (poly b) (word x) [] [] [])
  rw [add_store,add_store] at g
  have h := (Turn.clean r (word x) (word (0 : Code k)++poly a) (poly p) (poly y)).wire
    turnPort (setup l [] (poly b) [])
  rw [turn_store,turn_store] at h
  have z := u.follow (turnPort.stopped Turn.stopped)
    (v.follow (scalePort.stopped FieldScale.stopped) (g.follow (addPort.stopped PolyPlus.stopped) h))
  have read : store l [] (word x++r) (poly b) [] (poly a) [] [] (.inr .queue) ≠ [] := by
    change word x++r ≠ []
    intro he
    have t := congrArg List.length he
    simp at t
  have fin := While.once read step_stopped z
  have hp : p.length=b.length := scale_length _ _ _
  have hy : y.length ≤ m+b.length+1 := by
    rw [show y=plus p (0::a) from rfl,plus_length,hp,List.length_cons]
    omega
  rw [hp,List.length_cons,BitTape.Field.word_length,List.length_append,
    BitTape.Field.word_length,BitTape.Field.poly_length,BitTape.Field.poly_length,
    BitTape.Field.poly_length,hp] at fin
  exact fin.mono (priced ha hy)

end BitTape.PolyTimes
#print axioms BitTape.PolyTimes.once
