module

public import BitTapeEuclidPrice
public import BitTapeDivide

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

set_option maxRecDepth 34000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 5600000
open BitSparseRecovery (fits)
open SparseRecoveryCodec (interpret)

local instance prepEq : DecidableEq Divide.Prepare.PC := inferInstance
local instance roundEq : DecidableEq Divide.Round.PC := inferInstance
local instance bodyEq : DecidableEq Divide.Body.PC := inferInstance

def divLink : Link Divide.Stack Stack where
  toSlot
    | .inl .f => some .f
    | .inl .a => some .x
    | .inl .b => some .y
    | .inl .q => some .q
    | .inl .r => some .r
    | _ => none
  fromSlot
    | .f => some (.inl .f)
    | .x => some (.inl .a)
    | .y => some (.inl .b)
    | .q => some (.inl .q)
    | .r => some (.inl .r)
    | _ => none
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def division := divLink.call Divide.rule Divide.start Divide.done Divide.stopped

variable (s : Seed k)
theorem division_run (pos : 0<k) (m : ℕ) (x y : ERow k) {d : ℕ}
    (db : degree? y.rem = some d) (da : d ≤ x.rem.length) :
    let f := seedWord s
    let out := divide f x.rem y.rem
    division.Exec (bank (rows s m x y))
      (bank (divided (literal f) (tally m) (poly x.rem) (poly y.rem)
        (poly x.den) (poly y.den) (poly out.1) (poly out.2)))
      (Divide.price k x.rem.length y.rem.length out.1.length) := by
  intro f out
  apply divLink.invoke Divide.stopped (Divide.run s pos x.rem y.rem db da)
  · rintro (i|i) <;> cases i <;> rfl
  · rintro (i|i) <;> cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

def body : Block Stack :=
  (((Block.clear .flag).seq division).seq (coeff.seq finish)).seq test

theorem body_run (pos : 0<k) {m w : ℕ} (mp : 0<m) (small : m≤w) (x y : ERow k)
    (go : ¬natDegree y.rem < m)
    (ord : (interpret s y.rem).degree < (interpret s x.rem).degree)
    (fx : fits w w x) (fy : fits w w y) :
    let f := seedWord s
    let q := (divide f x.rem y.rem).1
    let r := (divide f x.rem y.rem).2
    let u := plus x.den (times f q y.den)
    body.Exec (bank (live s m x y)) (bank (live s m y (next f x y))) (stepPrice k m x y q r u) ∧
      stepPrice k m x y q r u + 2 ≤ (q.length+1)*unitPrice k w := by
  intro f q r u
  obtain ⟨nz,d,db,da⟩ := divisor s mp go ord
  obtain ⟨hq,hr,hu⟩ := width s fx fy nz
  refine ⟨?_,price_bound small fx fy q r u hq hr hu⟩
  have c := clear (live s m x y) .flag
  have e : bank (live s m x y) .flag = [.mark] := by simp [bank,live,Gate.flag,go]
  rw [e] at c
  have h := division_run s pos m x y db da
  have t := after_run s m x y
  have z := test_run s m mp y (next f x y)
  exact ((c.seq h).seq t).seq z

end BitTape.Euclid
#print axioms BitTape.Euclid.body_run
