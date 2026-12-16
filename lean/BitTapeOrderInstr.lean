module

public import BitTapeOrderRegisters

@[expose] public section

/-! The Hensel file has a permanent monic modulus at register 0 and
a negative unit at 10. The paired-prefix adder borrows two empty slots
and discharges its input scans against the paired source cost. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


def mul (i j k : Slot) := (cp i k).seq (call Stream.multiply k j 0)

theorem mul_exec (A : ℕ) (l p q : Word) (pos : 0<l.length)
    (lp : p.length=l.length) (lq : q.length=l.length) (i j k : Slot) (m : Mem)
    (h : Apart k j 0 := by decide) (ne : i ≠ k := by decide)
    (a : m 0=word l := by rfl) (b : m i=word p := by rfl)
    (c : m j=word q := by rfl) (e : m k=[] := by rfl) :
    (mul i j k).Exec m (put m k (word (multiplyRun A l p q).1))
      (36*(multiplyRun A l p q).2+5) := by
  have p' : p≠[] := by intro e; simp [e] at lp; omega
  have q' : q≠[] := by intro e; simp [e] at lq; omega
  have size := Stream.multiply_lengths A l p q pos p' q'
  have r := cp_run i k m (word p) ne b e
  have g := call_run (Stream.multiply_run A l p q pos p' q') k j 0 (put m k (word p))
    (put m k (word (multiplyRun A l p q).1)) h (by simp [put]) (by simp [put,h.1.symm,c])
    (by simp [put,h.2.1.symm,a]) (by simp [put]) (by simp [put,h.1.symm,c])
    (by simp [put,h.2.1.symm,a]) (by intro t n _ _; simp [put,n])
  exact (r.seq g).mono (by omega)

def commit (k : Slot) := call (Stream.add Add.block) 30 k 31
def plus (i j k : Slot) := ((cp i 30).seq (cp j k)).seq (commit k)
def minus (i j k : Slot) := ((cp i 30).seq (call Stream.scale 10 j k)).seq (commit k)

theorem commit_exec (A : ℕ) (p q : Word) (k : Slot) (m : Mem)
    (h : Apart 30 k 31) (e : m 30=[]) (z : m 31=[]) :
    (commit k).Exec (put (put m 30 (word p)) k (word q)) (put m k (word (addRun A p q).1))
      (2*(addRun A p q).2+2*(word p).length+7) := by
  apply call_run (Stream.add_exec Stream.addition A p q) 30 k 31 _ _ h
  · simp [put,h.1]
  · simp [put]
  · simp [put,h.2.2.symm,z]
  · simp [put,h.1,e]
  · simp [put]
  · simp [put,h.2.2.symm,z]
  · intro t u v _; simp [put,u,v]

theorem plus_exec (A : ℕ) (p q : Word) (len : p.length=q.length) (i j k : Slot) (m : Mem)
    (h : Apart 30 k 31 := by decide) (ni : i≠30 := by decide) (hj : Apart j 30 k := by decide)
    (a : m i=word p := by rfl) (b : m j=word q := by rfl)
    (e : m k=[] := by rfl) (t : m 30=[] := by rfl) (z : m 31=[] := by rfl) :
    (plus i j k).Exec m (put m k (word (addRun A p q).1))
      (7*(addRun A p q).2+17) := by
  have a1 := cp_run i 30 m (word p) ni a t
  have a2 := cp_run j k (put m 30 (word p)) (word q) hj.2.1
    (by simp [put,hj.1,b]) (by simp [put,h.1.symm,e])
  have a3 := commit_exec A p q k m h t z
  have size := Stream.add_equal_lengths A p q len
  exact ((a1.seq a2).seq a3).mono (by omega)

theorem minus_exec (A : ℕ) (p q : Word) (len : p.length=q.length) (i j k : Slot) (m : Mem)
    (h : Apart 30 k 31 := by decide) (ni : i≠30 := by decide)
    (hj : Apart 10 j k := by decide) (jn : j≠30 := by decide)
    (a : m i=word p := by rfl) (b : m j=word q := by rfl)
    (c : m 10=term (-1) := by rfl)
    (e : m k=[] := by rfl) (t : m 30=[] := by rfl) (z : m 31=[] := by rfl) :
    (minus i j k).Exec m (put m k (word (subRun A p q).1))
      (7*(subRun A p q).2+18) := by
  have a1 := cp_run i 30 m (word p) ni a t
  have a2 := store (Stream.scale_exec A (-1) q) 10 j k (put m 30 (word p)) hj
    (by simp [put,c]) (by simp [put,jn,b]) (by simp [put,h.1.symm,e])
  have a3 := commit_exec A p (scaleRun A (-1) q).1 k m h t z
  have size := Stream.add_equal_lengths A p (scaleRun A (-1) q).1 (by simpa [scale_value,scale] using len)
  simp only [subRun]
  exact ((a1.seq a2).seq a3).mono (by omega)

def square (i k : Slot) := ((cp i 30).seq (call Mul.block i 30 k)).seq (Block.clear 30)

theorem square_exec (A : ℕ) (q : ℤ) (i k : Slot) (m : Mem) (h : Apart i 30 k := by decide)
    (a : m i=term q := by rfl) (b : m k=[] := by rfl) (e : m 30=[] := by rfl) :
    (square i k).Exec m (put m k (term (signedProduct q q))) (mulTicks A q q+8) := by
  have h₁ := cp_run i 30 m (term q) h.1 a e
  have h₂ := store (Mul.exec q q) i 30 k (put m 30 (term q)) h
    (by simp [put,h.1,a]) (by simp [put]) (by simp [put,h.2.2.symm,b])
  have h₃ := Block.clear_exec (m:=put (put m 30 (term q)) k (term (q*q)))
    (s:=put m k (term (q*q))) 30 (a:=term q) (by simp [put,h.2.2]) (by simp [put,h.2.2,e])
    (by intro t ht; simp [put,ht])
  have w : (term q).length = width q := Add.term_length _
  have p := Mul.price_le A q q
  have d := Stream.mul_base A q q
  rw [signed_value]
  exact ((h₁.seq h₂).seq h₃).mono (by omega)

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.minus_exec
#print axioms BitTape.Order.Lift.mul_exec
#print axioms BitTape.Order.Lift.square_exec
