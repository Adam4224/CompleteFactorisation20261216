module

public import BitTapeOrderDerivativeRow

@[expose] public section

/-! Compute all nonleading derivative contributions in one pass,
followed by the implicit monic coefficient. -/
namespace BitTape.Order.Derivative
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call cp cp_run mv mv_run erase tick_run fuel)
open BitArchiveProductCost (mass)
open BitYReconstruct (derivativeFrom)
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

def slope (i : ℕ) : Word → Word
  | [] => []
  | x::xs => x*(i:ℤ)::slope (i+1) xs

theorem slope_eq (i : ℕ) (p : Word) :
    slope i p ++ [((i+p.length:ℕ):ℤ)] = derivativeFrom i p := by
  induction p generalizing i with
  | nil => rfl
  | cons x p ih =>
    simp only [slope,derivativeFrom,List.cons_append,List.length_cons]
    rw [show i+(p.length+1)=i+1+p.length by omega,ih]

theorem total_slope (p : Word) :
    slope 0 p ++ [(p.length:ℤ)] = 0 :: LiteralPublicSquare.derivativeWord p := by
  have e := slope_eq 0 p
  rw [zero_add] at e
  rw [e]
  cases p with
  | nil => simp [derivativeFrom,LiteralPublicSquare.derivativeWord]
  | cons x p => simp [derivativeFrom,BitYReconstruct.derivative_tail]

theorem rows (p q : Word) (i n : ℕ) (a : L) (H J : ℕ) (h : (n+mass q).size≤H)
    (j : (i+q.length).size≤J) :
    (row.loop 1).Exec (input p q i n a)
      (input p [] (i+q.length) (n+mass q) ((word (slope i q)).reverse++a))
      (q.length*(180*unit H J+2)+1) := by
  induction q generalizing i n a with
  | nil =>
    simp only [mass,slope,Stream.word_nil,List.reverse_nil,List.nil_append,List.length_nil,
      Nat.add_zero,zero_mul,zero_add]
    exact Block.exit row rfl
  | cons x q ih =>
    rw [mass,←Nat.add_assoc] at h
    rw [List.length_cons,show i+(q.length+1)=i+1+q.length by omega] at j
    have hn := (Nat.size_le_size (Nat.le_add_right _ _)).trans h
    have hj := (Nat.size_le_size (Nat.le_add_right _ _)).trans j
    have head := row_exec p q i n a x H J hn hj
    have tail := ih _ _ ((record (x*(i:ℤ))).reverse++a) h j
    have test : input p (x::q) i n a 1 ≠ [] := Stream.word_ne x q
    simp only [slope,Stream.word_cons,List.reverse_append,List.append_assoc,List.length_cons,
      mass,←Nat.add_assoc n x.natAbs,show i+(q.length+1)=i+1+q.length by omega]
    rw [Nat.succ_mul q.length]
    exact (head.iter test tail).mono (by omega)

def source (p : Word) := put (fun _ => []) 0 (word p)
def beginScan :=
  (((cp 0 1).seq (lit 2 (term 0))).seq (lit 3 (term 0))).seq (lit 4 (term 1))

theorem begin_exec (p : Word) :
    beginScan.Exec (source p) (input p p 0 0 []) (3*(word p).length+18) := by
  let m1 := put (source p) 1 (word p)
  let m2 := put m1 2 (term 0)
  let m3 := put m2 3 (term 0)
  have a := cp_run 0 1 (source p) (word p)
  have b := literal 2 m1 (term 0)
  have c := literal 3 m2 (term 0)
  have d := literal 4 m3 (term 1)
  have eq : put m3 4 (term 1++[]) = input p p 0 0 [] := by funext j; fin_cases j <;> rfl
  rw [eq] at d
  have one : (term 1).length=2 := rfl
  have zero : (term 0).length=1 := rfl
  exact (((a.seq b).seq c).seq d).mono (by omega)

def endRows (p : Word) := input p [] p.length (mass p) (word (slope 0 p)).reverse

def scan := beginScan.seq (row.loop 1)

theorem scan_exec (p : Word) (H J : ℕ) (h : (mass p).size≤H) (j : p.length.size≤J) :
    scan.Exec (source p) (endRows p) (200*(p.length+1)*unit H J) := by
  have r := rows p p 0 0 [] H J (by simpa using h) (by simpa using j)
  simp only [zero_add,List.append_nil] at r
  have f := word_bound p H h
  have e : H+2 ≤ 2*unit H J := by have := widths H J; omega
  have le := f.trans (Nat.mul_le_mul_left _ e)
  have k : p.length ≤ p.length*unit H J :=
    Nat.le_mul_of_pos_right _ (by have := widths H J; omega)
  have u := widths H J
  apply ((begin_exec p).seq r).mono
  ring_nf at le k ⊢
  omega

end BitTape.Order.Derivative
#print axioms BitTape.Order.Derivative.scan_exec
