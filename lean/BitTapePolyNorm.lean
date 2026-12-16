module

public import BitTapePolyNormLinks

@[expose] public section

/-! Normalize a polynomial whose trailing zeros have already been
removed. The test on the leading word admits exactly one inversion and
one scale for a nonempty polynomial. No scalar is read for the zero
polynomial. -/
namespace BitTape.PolyNorm
open SparseRecoveryCodec (Code PolyTape degree? natDegree scale inverseCode)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

open SparseRecoveryEuclid (trim normalize)
open BitTape.Degree (peak tally)


def price (k n : ℕ) := 6000*(n+1)*(k+1)^4
def scanPrice (k n : ℕ) := Degree.price k n+1+(n+2)+1+(n*(k+1)+2)
def bodyPrice (k n : ℕ) :=
  FieldInverse.price k+1+FieldScale.price k n+1+(k+1+2)+1+(k+1+2)

theorem priced (k n : ℕ) : scanPrice k n+1+(bodyPrice k n+2+1) ≤ price k n := by
  unfold scanPrice Degree.price bodyPrice FieldInverse.price FieldScale.price price
  ring_nf
  omega

theorem inspect_run (f : L) (a : PolyTape k) (ok : trim a=a) :
    inspect.Exec (setup f (poly a) []) (bank f (poly a) [] (peak a) [] [] [])
      (scanPrice k a.length) := by
  have h := scan_run f a
  rw [ok] at h
  have n : (Block.clear .size).Exec
      (bank f (poly a) [] (peak a) [] (tally a.length) (poly a))
      (bank f (poly a) [] (peak a) [] [] (poly a)) ((tally a.length).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  have t : (Block.clear .trimmed).Exec (bank f (poly a) [] (peak a) [] [] (poly a))
      (bank f (poly a) [] (peak a) [] [] []) ((poly a).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  have z := (h.seq n).seq t
  rw [show (tally a.length).length = a.length from List.length_replicate,BitTape.Field.poly_length] at z
  exact z

theorem finish_run (s : Seed k) (pos : 0<k) (a : PolyTape k) (x : Code k) :
    let f := seedWord s
    finish.Exec (bank (literal f) (poly a) [] (word x) [] [] [])
      (setup (literal f) (poly a) (poly (scale f (inverseCode f x) a)))
      (bodyPrice k a.length) := by
  intro f
  let l := literal f
  let y := inverseCode f x
  let d := poly (scale f y a)
  have h := invert_run s pos (poly a) x
  have g := multiply_run s a (word x) y
  have u : (Block.clear .lead).Exec (bank l (poly a) d (word x) (word y) [] [])
      (bank l (poly a) d [] (word y) [] []) ((word x).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  have v : (Block.clear .inv).Exec (bank l (poly a) d [] (word y) [] [])
      (setup l (poly a) d) ((word y).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i ne; cases i <;> first | rfl | contradiction)
  have z := ((h.seq g).seq u).seq v
  rw [BitTape.Field.word_length,BitTape.Field.word_length] at z
  exact z

theorem run (s : Seed k) (pos : 0<k) (a : PolyTape k) (ok : trim a=a) :
    let f := seedWord s
    program.Exec (setup (literal f) (poly a) [])
      (setup (literal f) (poly a) (poly (normalize f a))) (price k a.length) := by
  intro f
  have h := inspect_run (literal f) a ok
  have bound := priced k a.length
  cases e : degree? a with
  | none =>
    have z : a=[] := ok.symm.trans (by simp [trim,e])
    subst a
    have t : (finish.loop .lead).Exec (setup (literal f) [] []) (setup (literal f) [] []) 1 :=
      Block.exit _ rfl
    exact (h.seq t).mono (by simp only [List.length_nil] at *; omega)
  | some d =>
    rw [Degree.peak_eq e] at h
    let x := a.getD d 0
    have g := finish_run s pos a x
    have nz : word x≠[] := by
      intro eq
      have t := congrArg List.length eq
      simp at t
    have u := Block.Exec.iter (i:=Stack.lead) g nz (Block.exit finish (i:=Stack.lead) rfl)
    rw [SparseRecoveryEuclid.normalize,natDegree,e]
    exact (h.seq u).mono bound

theorem paid (s : Seed k) (pos : 0<k) (a : PolyTape k) (ok : trim a=a) :
    let f := seedWord s
    program.Paid (setup (literal f) (poly a) [])
      (setup (literal f) (poly a) (poly (normalize f a))) (2*price k a.length) :=
  (run s pos a ok).paid

end BitTape.PolyNorm
#print axioms BitTape.PolyNorm.paid
