module

public import BitTapeEuclidRotate
public import BitTapePolyUpdate

@[expose] public section

namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim Row first second)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

set_option synthInstance.maxSize 65536
set_option maxRecDepth 26000
attribute [local instance] PolyUpdate.eqStep PolyUpdate.eqTimes PolyUpdate.eqPC

def coeffLink : Link PolyUpdate.Stack Stack where
  toSlot
    | .inl (.inl (.inl .literal)) => some .f
    | .inl (.inr .q) => some .q
    | .inl (.inl (.inr .src)) => some .b
    | .inr .a => some .a
    | .inr .dst => some .u
    | _ => none
  fromSlot
    | .f => some (.inl (.inl (.inl .literal)))
    | .q => some (.inl (.inr .q))
    | .b => some (.inl (.inl (.inr .src)))
    | .a => some (.inr .a)
    | .u => some (.inr .dst)
    | _ => none
  forward := by rintro (((i|i)|i)|i) j h <;> cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def coeff := coeffLink.call PolyUpdate.rule PolyUpdate.start PolyUpdate.done PolyUpdate.stopped

def divided (f m x y a b q r : L) : Frame := {f,m,x,y,a,b,q,r}

theorem coeff_run (s : Seed k) (m x y r : L) (a b q : PolyTape k) :
    let f := seedWord s
    coeff.Exec (bank (divided (literal f) m x y (poly a) (poly b) (poly q) r))
      (bank (staged (literal f) m x y (poly a) (poly b) r (poly (plus a (times f q b)))))
      (PolyUpdate.price k q.length b.length a.length) := by
  intro f
  apply coeffLink.invoke PolyUpdate.stopped (PolyUpdate.run s q b a)
  · rintro (((i|i)|i)|i) <;> cases i <;> rfl
  · rintro (((i|i)|i)|i) <;> cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

abbrev ERow := SparseRecoveryEuclid.Row
abbrev next (f : SparseBitPolynomial.Word) (x y : ERow k) := SparseRecoveryEuclid.update f x y

def afterPrice (k : ℕ) (x y : ERow k) (q r u : PolyTape k) :=
  PolyUpdate.price k q.length y.den.length x.den.length + 1 +
    (rotatePrice (poly x.rem) (poly y.rem) (poly x.den) (poly y.den) +
      1 + cleanPrice k r.length + 1 + cleanPrice k u.length)

theorem after_run (s : Seed k) (m : ℕ) (x y : ERow k) :
    let f := seedWord s
    let q := (divide f x.rem y.rem).1
    let r := (divide f x.rem y.rem).2
    let u := plus x.den (times f q y.den)
    (coeff.seq finish).Exec
      (bank (divided (literal f) (tally m) (poly x.rem) (poly y.rem)
        (poly x.den) (poly y.den) (poly q) (poly r)))
      (bank (rows s m y (next f x y))) (afterPrice k x y q r u) := by
  intro f q r u
  have h := coeff_run s (tally m) (poly x.rem) (poly y.rem) (poly r) x.den y.den q
  have t := finish_run (literal f) (tally m) (poly x.rem) (poly y.rem)
    (poly x.den) (poly y.den) r u
  exact h.seq t

end BitTape.Euclid
#print axioms BitTape.Euclid.after_run
