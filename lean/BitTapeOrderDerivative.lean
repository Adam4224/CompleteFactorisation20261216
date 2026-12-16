module

public import BitTapeOrderDerivativeLoop

@[expose] public section

/-! The highest derivative term is the binary degree itself. Drop the
zero at index zero, leaving exactly the prescribed derivative word. -/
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

def unwind := call (Stream.Shift.action (.turn false)) 6 1 31
def finish := ((((cp 2 8).seq push).seq unwind).seq consume).seq (Block.clear 7)

def output (p : Word) := input p (LiteralPublicSquare.derivativeWord p) p.length (mass p) []

theorem finish_exec (p : Word) : finish.Exec (endRows p) (output p)
    (4*p.length.size+(word (slope 0 p)).length+p.length.size+30) := by
  let d : ℤ := p.length
  let tail := LiteralPublicSquare.derivativeWord p
  let a := (word (slope 0 p)).reverse
  let t := input p [] p.length (mass p) ((record d).reverse++a)
  let u := input p (0::tail) p.length (mass p) []
  let v := loaded p tail p.length (mass p) [] 0
  have h1 := cp_run 2 8 (endRows p) (term d)
  have h2 := Lift.call_run (Stream.Shift.close_exec d a []) 8 6 31
    (put (endRows p) 8 (term d)) t (by decide)
    rfl rfl rfl rfl rfl rfl (by intro j h e _; simp [endRows,t,input,put,h,e,a])
  have g := Stream.Shift.turn_exec ((record d).reverse++a) [] []
  have eq : ((record d).reverse++a).reverse++[] = word (0::tail) := by
    rw [List.append_nil,List.reverse_append,List.reverse_reverse]
    unfold tail
    rw [List.reverse_reverse,←total_slope,Stream.word_append,Stream.word_cons,Stream.word_nil,
      List.append_nil]
  rw [eq] at g
  have h3 := Lift.call_run g 6 1 31 t u (by decide) rfl rfl rfl rfl rfl rfl
    (by intro j h e _; simp [t,u,input,put,h,e])
  have h4 := consume_run p tail p.length (mass p) [] 0
  have h5 := Block.clear_exec (m:=v) (s:=output p) 7 (a:=term 0) rfl rfl
    (by intro j h; simp [v,loaded,output,put,h,tail])
  apply ((((h1.seq h2).seq h3).seq h4).seq h5).mono
  simp only [Add.term_length,List.length_append,List.length_reverse,Stream.record_length,
    width,a,d,Int.natAbs_natCast,Int.natAbs_zero,Nat.size_zero]
  omega

def block := scan.seq finish

theorem exec (p : Word) (H J : ℕ) (h : (mass p).size≤H) (j : p.length.size≤J) :
    block.Exec (source p) (output p) (450*(p.length+1)*unit H J) := by
  have s := scan_exec p H J h j
  have le : (word (slope 0 p)).reverse.length ≤ 0 + 200*(p.length+1)*unit H J := s.length 6
  rw [List.length_reverse] at le
  have ord := widths H J
  have z : unit H J ≤ (p.length+1)*unit H J := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  apply (s.seq (finish_exec p)).mono
  rw [mul_assoc 200] at le
  rw [mul_assoc 200,mul_assoc 450]
  omega

end BitTape.Order.Derivative
#print axioms BitTape.Order.Derivative.exec
