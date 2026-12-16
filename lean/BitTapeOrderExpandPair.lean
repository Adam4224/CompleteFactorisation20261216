module

public import BitTapeOrderExpandRead
public import BitTapeOrderExpandRepeat

@[expose] public section

/-! Read a signed-magnitude pair from two tagged naturals. After
replaying that pair, consume both factor lists in full without
expanding any of their own exponents. -/
namespace BitTape.Order.Expand
open NativeMixedLedger (Archive FieldSlot slotID)
open BitTape.Pick.Content (bundle summary view coordinates line body item seq coords atom_bound many factors atoms)
open BitTape.Order.Stream (L record)
open BitTape.Order.Field (points)
open MainInternalRequestLoop (Atom)
open LiteralPhysicalFieldData (copies)

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {raw k : ℕ}

open BitXHeap (encode)

theorem words_append (xs ys : List Bool) : bits (xs++ys)=bits xs++bits ys := List.map_append

theorem coord_eq (p : ℕ×ℕ) : coords.put p=number p.1++number p.2 := rfl

theorem coord_length (x : Atom) : (point x).length ≤ 2*(coords.put x.point).length := by
  simp only [point,coord_eq,List.length_append,Stream.record_length,BitPublicOrderClock.width,
    Int.natAbs_natCast,number_length]
  omega

theorem positive (n : ℕ) :
    record (n:ℤ) = (.bit false::bits (encode n.size n))++[.last] := by
  have e : Rect.Signed.sign (n:ℤ)=false := by simp [Rect.Signed.sign]
  simp only [record,Add.term,Rect.Signed.tape,e,Int.natAbs_natCast,Rect.nat]

theorem pair (k s o : L) (x : Atom) (n : ℕ) :
    Run (.tag .x) (st k (bits (coords.put x.point)++s) o [.bit false] n)
      .next (st k s o (point x).reverse n) ((coords.put x.point).length+1) := by
  let t := packed .x (encode x.point.1.size x.point.1) [.bit false]
  let a := bits (number x.point.2)++s
  have h := read_run .x k a o [.bit false] n x.point.1
  have g : Run .ysign (st k a o t n) (.tag .y) (st k a o (.bit false::t) n) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have r := read_run .y k s o (.bit false::t) n x.point.2
  have e : packed .y (encode x.point.2.size x.point.2) (.bit false::t)=(point x).reverse := by
    simp [packed,t,point,positive]
  rw [e] at r
  rw [coord_eq,words_append,List.append_assoc,List.length_append]
  exact ((h.trans g).trans r).mono (by omega)

theorem ignore_pair (k s o : L) (n : ℕ) (p : ℕ × ℕ) (b : Bool) :
    Run (.tag (.left b)) (st k (bits (coords.put p)++s) o [] n)
      (.factors b) (st k s o [] n) (coords.put p).length := by
  rw [coord_eq,words_append,List.append_assoc,List.length_append]
  exact (read_run (.left b) k (bits (number p.2)++s) o [] n p.1).trans
    (read_run (.right b) k s o [] n p.2)

theorem factors_cons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    factors.put (x::xs)=true::(coords.put x++factors.put xs) := rfl

theorem skip_factors (k s o : L) (n : ℕ) (xs : List (ℕ × ℕ)) (b : Bool) :
    Run (.factors b) (st k (bits (factors.put xs)++s) o [] n)
      (if b then .atom else .factors true) (st k s o [] n) (factors.put xs).length := by
  induction xs with
  | nil =>
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons p xs ih =>
    let t := bits (coords.put p)++(bits (factors.put xs)++s)
    have h : Run (.factors b) (st k (.bit true::t) o [] n) (.tag (.left b)) (st k t o [] n) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have g := ignore_pair k (bits (factors.put xs)++s) o n p b
    rw [factors_cons,show ∀ a, bits (true::a)=.bit true::bits a from fun _=>rfl,
      words_append,List.cons_append,List.append_assoc,List.length_cons,List.length_append]
    exact ((h.trans g).trans ih).mono (by omega)

def payload (x : Atom) := atoms.put (coordinates x)
theorem payload_eq (x : Atom) :
    payload x = coords.put x.point ++ (factors.put x.algebraic ++ factors.put x.rational) := rfl

def expanded (x : Atom) (n : ℕ) := (points (List.replicate n x)).reverse

theorem atom (k s o : L) (x : Atom) (n : ℕ) :
    Run .atom (st k (.bit true::(bits (payload x)++s)) o [] n) .atom
      (st k s (expanded x n++o) [] n)
      (12*(n+1)*((payload x).length+1)) := by
  let a := bits (factors.put x.rational)++s
  let b := bits (factors.put x.algebraic)++a
  let c := bits (coords.put x.point)++b
  have h : Run .atom (st k (.bit true::c) o [] n) (.tag .x) (st k c o [.bit false] n) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have g := pair k b o x n
  have f := emit k b o x n
  have r := skip_factors k a (expanded x n++o) n x.algebraic false
  have w := skip_factors k s (expanded x n++o) n x.rational true
  rw [payload_eq,words_append,words_append,List.append_assoc,List.append_assoc,
    List.length_append,List.length_append]
  apply ((((h.trans g).trans f).trans r).trans w).mono
  have len := coord_length x
  have lim := Nat.mul_le_mul_left n len
  ring_nf at lim ⊢
  omega

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.atom
