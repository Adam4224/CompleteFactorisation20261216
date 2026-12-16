module

public import BitTapeDivideBody
public import BitTapeDividePrepare

@[expose] public section

/-! Physical polynomial division with work proportional to stored input
size times one plus true quotient length, for nonzero divisor of degree
at most the stored length of the dividend. -/
namespace BitTape.Divide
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

theorem priced (k n m t j : ℕ) (ht : t≤m) :
    Prepare.charge k n m+1+Body.charge k n t j ≤ price k n m j := by
  have unit : Round.charge k n+2 ≤ per k n m := by
    calc
      _ ≤ Round.charge k (n+m)+2 := by unfold Round.charge; gcongr; omega
      _ ≤ _ := by
        unfold Round.charge per
        nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le m,
          Nat.zero_le (k*k),Nat.zero_le (k*k*k),Nat.zero_le (k*k*k*k),
          Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le (n*k*k*k),Nat.zero_le (n*k*k*k*k),
          Nat.zero_le (m*k),Nat.zero_le (m*k*k),Nat.zero_le (m*k*k*k),Nat.zero_le (m*k*k*k*k)]
  have fixed : Prepare.charge k n m+3+Finish.price k n t ≤ per k n m := by
    calc
      _ ≤ Prepare.charge k n m+3+Finish.price k n m := by unfold Finish.price; gcongr
      _ ≤ _ := by
        unfold Prepare.charge Finish.price per
        nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le m,
          Nat.zero_le (k*k),Nat.zero_le (k*k*k),Nat.zero_le (k*k*k*k),
          Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le (n*k*k*k),Nat.zero_le (n*k*k*k*k),
          Nat.zero_le (m*k),Nat.zero_le (m*k*k),Nat.zero_le (m*k*k*k),Nat.zero_le (m*k*k*k*k)]
  have h := Nat.mul_le_mul_left j unit
  unfold Body.charge price
  rw [Nat.succ_mul j]
  omega

theorem run (s : Seed k) (pos : 0<k) (a b : PolyTape k) {d : ℕ}
    (db : degree? b=some d) (da : d≤a.length) :
    let f := seedWord s
    let out := divide f a b
    Runs rule start (setup (literal f) (poly a) (poly b) [] [])
      done (setup (literal f) (poly a) (poly b) (poly out.1) (poly out.2))
      (price k a.length b.length out.1.length) := by
  let i := inverseCode (seedWord s) ((trim b).getD d 0)
  have room : d+steps a d ≤ a.length := by
    rw [←Counter.shifts]
    have := BitSparseRecovery.trim_le a
    omega
  have h := (Prepare.run s pos a b db).follow Prepare.stopped
    (Body.run s a b (trim b) i d (steps a d) a [] (Degree.length_trim db) room)
  have trimB : b.take (d+1)=trim b := by simp [trim,db]
  simp only [List.append_nil] at h
  simp only [divide,db,trimB,SparseRecoveryDivision.quotient_length]
  exact h.mono (priced k a.length b.length (trim b).length (steps a d) (BitSparseRecovery.trim_le b))

local instance prepEq : DecidableEq Prepare.PC := inferInstance
local instance roundEq : DecidableEq Round.PC := inferInstance
local instance bodyEq : DecidableEq Body.PC := inferInstance

theorem halts (s : Seed k) (pos : 0<k) (a b : PolyTape k) {d : ℕ}
    (db : degree? b=some d) (da : d≤a.length) (p : ℕ) (r : Stream) :
    let f := seedWord s
    let out := divide f a b
    (compile rule done).Halts r
      (enter start (setup (literal f) (poly a) (poly b) [] []) p)
      (enter done (setup (literal f) (poly a) (poly b) (poly out.1) (poly out.2)) p)
      (2*price k a.length b.length out.1.length) :=
  (run s pos a b db da).halts stopped p r

end BitTape.Divide
#print axioms BitTape.Divide.halts
