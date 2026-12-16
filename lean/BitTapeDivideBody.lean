module

public import BitTapeDivideRound

@[expose] public section

/-! The quotient is already in low-first order on exit. An arbitrary
existing suffix of higher quotient coefficients remains untouched. -/
namespace BitTape.Divide.Body
open BitTape.Field (word poly literal)
open SparseRecoveryCodec (Code PolyTape degree? inverseCode shift plus)
open SparseRecoveryDivision (loop eliminate steps divide)
open SparseRecoveryEuclid (trim)
open SparseBitField (seedWord)
open SparseSequentialBits (prod)
open SparseSolverField (Seed)
set_option maxRecDepth 32000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 6000000
variable {k : ℕ}

def charge (k n m j : ℕ) := j*(Round.charge k n+2)+2+Finish.price k n m

theorem run (s : Seed k) (a orig b : PolyTape k) (inv : Code k)
    (d j : ℕ) (x q : PolyTape k) (len : b.length=d+1) (room : d+j ≤ x.length) :
    let out := loop (seedWord s) d b inv j x
    Runs rule start (bank (frame s a orig b inv d j x q))
      done (setup (literal (seedWord s)) (poly a) (poly orig) (poly (out.1++q)) (poly out.2))
      (charge k x.length b.length j) := by
  induction j generalizing x q with
  | zero =>
    let w := frame s a orig b inv d 0 x q
    have h : Runs iterate Replay.While.start (bank w) Replay.While.done (bank w) 1 :=
      Replay.While.exit rfl
    have c := Finish.run w x b inv d room
    simp only [charge,Nat.zero_mul,Nat.zero_add]
    exact h.follow iter_stopped c
  | succ j ih =>
    let out := eliminate (seedWord s) d j b inv x
    have width : out.2.length=x.length := Round.width s b inv d j x len room
    have h : Runs iterate Replay.While.start (bank (frame s a orig b inv d (j+1) x q))
        Replay.While.start (bank (frame s a orig b inv d j out.2 (out.1::q)))
        (Round.charge k x.length+2) :=
      Replay.While.once (by intro e; cases e) Round.stopped (Round.run s a orig b inv d j x q len room)
    have u := ih out.2 (out.1::q) (by rw [width]; omega)
    rw [width] at u
    have v := (h.front iter_stopped Finish.rule .next).trans u
    simp only [loop,List.append_assoc,List.singleton_append]
    apply v.mono
    unfold charge
    rw [Nat.succ_mul]
    omega

end BitTape.Divide.Body
#print axioms BitTape.Divide.Body.run
