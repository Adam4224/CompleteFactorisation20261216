module

public import BitTapePolyPlusRule

@[expose] public section

/-! Charge the whole scan, including restoration of both operands
and transfer of the sum into ascending coefficient order. -/
namespace BitTape.PolyPlus
set_option autoImplicit false
set_option maxRecDepth 8192
open SparseRecoveryCodec (Code PolyTape plus)
open BitTape.Field (word poly)
variable {k : ℕ}

def price (k m n : ℕ) := 3*((m+n)*(k+1))+4

theorem scan (x y a b o : L) :
    Runs rule .scan (bank x y [] a b o) .backLeft
      (bank [] [] [] (x.reverse++a) (y.reverse++b) ((blend x y).reverse++o))
      (x.length+y.length+1) := by
  induction x generalizing y a b o with
  | nil =>
    induction y generalizing b o with
    | nil => exact .one rfl (by intro i; cases i <;> rfl)
    | cons d y ih =>
      have h := ih (d::b) (d::o)
      simp only [blend,List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
      exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)
  | cons c x ih =>
    cases y with
    | nil =>
      have h := ih [] (c::a) b (c::o)
      have eq : blend x []=x := by cases x <;> rfl
      rw [eq] at h
      simp only [blend,List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
      exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)
    | cons d y =>
      have h := ih y (c::a) (d::b) (combine c d::o)
      simp only [blend,List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
      exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem backLeft (x y d a b o : L) :
    Runs rule .backLeft (bank x y d a b o) .backRight
      (bank (a.reverse++x) y d [] b o) (a.length+1) := by
  induction a generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    have h := ih (c::x)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem backRight (x y d a b o : L) :
    Runs rule .backRight (bank x y d a b o) .emit
      (bank x (b.reverse++y) d a [] o) (b.length+1) := by
  induction b generalizing y with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c b ih =>
    have h := ih (c::y)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem emit (x y d a b o : L) :
    Runs rule .emit (bank x y d a b o) .stop
      (bank x y (o.reverse++d) a b []) (o.length+1) := by
  induction o generalizing d with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c o ih =>
    have h := ih (c::d)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem raw (x y : L) :
    Runs rule start (setup x y []) done (setup x y (blend x y))
      (3*(x.length+y.length)+4) := by
  have s := scan x y [] [] []
  simp only [List.append_nil] at s
  have a := backLeft [] [] [] x.reverse y.reverse (blend x y).reverse
  have b := backRight x [] [] [] y.reverse (blend x y).reverse
  have o := emit x y [] [] [] (blend x y).reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at a b o
  exact (((s.trans a).trans b).trans o).mono (by have := blend_len x y; omega)

theorem run (a b : PolyTape k) :
    Runs rule start (setup (poly a) (poly b) []) done
      (setup (poly a) (poly b) (poly (plus a b))) (price k a.length b.length) := by
  have h := raw (poly a) (poly b)
  rwa [blend_poly,BitTape.Field.poly_length,BitTape.Field.poly_length,← Nat.add_mul] at h

theorem halts (a b : PolyTape k) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (setup (poly a) (poly b) []) p)
      (enter done (setup (poly a) (poly b) (poly (plus a b))) p)
      (2*price k a.length b.length) :=
  (run a b).halts stopped p r

end BitTape.PolyPlus
#print axioms BitTape.PolyPlus.run
#print axioms BitTape.PolyPlus.halts
