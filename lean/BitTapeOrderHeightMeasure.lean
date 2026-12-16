module

public import BitTapeOrderPower
public import BitTapeOrderDerivative

@[expose] public section

/-! Binary and unary lengths of a positive or zero integer in one pass.
Reading the sign cell costs one transition of the stack machine. -/
namespace BitTape.Order.Height
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call cp cp_run mv mv_run erase tick_run fuel)
open BitArchiveProductCost (mass)
open BitYReconstruct.Height (value Room room exact_height)
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

namespace Measure
def state (i : ℕ) (a : L) := Derivative.input [] [] i 0 a
def body := Derivative.advance.seq (tick 6 .pop)
def init := ((lit 2 (term 0)).seq (lit 3 (term 0))).seq (lit 4 (term 1))
def stop : Block Slot := (Block.clear 3).seq (Block.clear 4)
def src (n : ℕ) := put (fun _ => []) 6 (nat n)
def dst (n : ℕ) := put (put (fun _ => []) 2 (nat n)) 5 (fuel n)

theorem advance (i H : ℕ) (x : Cell) (a : L) (lim : i+1≤H) :
    body.Exec (state i (x::a)) (state (i+1) a) (42*(H+1)+2) := by
  have r := Derivative.advance_exec [] [] i 0 (x::a) H ((Nat.size_le.mpr Nat.lt_two_pow_self).trans lim)
  have t := tick_run 6 (state (i+1) (x::a)) .pop (x::a)
  have e : put (state (i+1) (x::a)) 6 (Cmd.pop.act (x::a)) = state (i+1) a := by
    funext j; by_cases g : j=6 <;> simp [state,Derivative.input,put,g,Cmd.act]
  rw [e] at t
  exact r.seq t

theorem loop_run (i H : ℕ) (a : L) (lim : i+a.length=H) :
    (body.loop 6).Exec (state i a) (state H []) (a.length*(42*(H+1)+4)+1) := by
  induction a generalizing i with
  | nil =>
    simp only [List.length_nil,add_zero] at lim
    subst i
    simp only [List.length_nil,zero_mul,zero_add]
    exact Block.exit _ rfl
  | cons x a ih =>
    rw [List.length_cons] at lim
    have t := advance i H x a (by omega)
    have ne : state i (x::a) 6 ≠ [] := by intro e;cases e
    rw [List.length_cons,Nat.succ_mul]
    exact (t.iter ne (ih _ (by omega))).mono (by omega)

def program := ((tick 6 .pop).seq init).seq ((body.loop 6).seq stop)

theorem init_run (n : ℕ) :
    ((tick 6 .pop).seq init).Exec (src n) (state 0 (Rect.nat n)) 15 := by
  let m1 := put (src n) 6 (Rect.nat n)
  let m2 := put m1 2 (term 0)
  let m3 := put m2 3 (term 0)
  have a := tick_run 6 (src n) .pop (nat n)
  have b := literal 2 m1 (term 0)
  have c := literal 3 m2 (term 0)
  have d := literal 4 m3 (term 1)
  have e : put m3 4 (term 1++[]) = state 0 (Rect.nat n) := by
    funext j; fin_cases j <;> rfl
  rw [e] at d
  have t : Cmd.pop.act (nat n) = Rect.nat n := by
    simp only [nat,Add.term,Rect.Signed.tape,Int.natAbs_natCast];rfl
  rw [t] at a
  exact a.seq ((b.seq c).seq d)

theorem stop_run (i : ℕ) : stop.Exec (state i []) (dst i) 8 := by
  have a := erase 3 (state i []) (term 0)
  have b := erase 4 (put (state i []) 3 []) (term 1)
  have e : put (put (state i []) 3 []) 4 [] = dst i := by
    funext j;fin_cases j <;> rfl
  rw [e] at b
  exact a.seq b

def ports : Link Slot Port where
  toSlot i := match i.val with
    | 6 => some .x
    | 2 => some .y
    | 5 => some .out
    | _ => none
  fromSlot
    | .x => some 6
    | .y => some 2
    | .out => some 5
  forward := by intro i j h;fin_cases i <;> cases h <;> rfl
  backward := by intro i j h;cases i <;> cases h <;> rfl

def block := ports.subcall program

theorem exec (n H : ℕ) (h : n.size≤H) :
    block.Exec (bank (nat n) [] []) (bank [] (nat n.size) (fuel n.size)) (80*square H) := by
  have l : (Rect.nat n).length = n.size := by simp [Rect.nat,bits]
  have g := loop_run 0 n.size (Rect.nat n) (by omega)
  have p := (init_run n).seq (g.seq (stop_run _))
  apply Block.Exec.mono (ports.subrun p (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl) (by intro i e; cases i <;> cases e))
  rw [l]
  have le : square n.size ≤ square H := Nat.pow_le_pow_left (Nat.add_le_add_right h _) _
  unfold square at le ⊢
  ring_nf at le ⊢
  omega

end Measure
end BitTape.Order.Height
#print axioms BitTape.Order.Height.Measure.exec
