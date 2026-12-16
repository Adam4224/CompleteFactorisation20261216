module

public import BitTapeOrderFieldPair

@[expose] public section

/-! The two accumulators use the same point order. The second factor
is the retained padded denominator. Only the first depends on the
current point. -/
namespace BitTape.Order.Field
open LiteralPublicOrder (Word initial)
open LiteralPhysicalFieldData (atomWord copies)
open BitPublicOrderClock BitPublicBackendClock BitPublicModularClock
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put call call_run store tick lit literal tick_run cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
open BitTape.Order.Evaluate (enc)
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {N : ℕ}

def item (A : ℕ) (a : ℤ) (x : Atom) :=
  (scaleRun A a (atomWord a x)).2 + mulTicks A a x.point.1 +
    16*(A+1)*(width x.point.2+1)

theorem neg_cost (A : ℕ) (y : ℤ) :
    Mul.price (-1:ℤ).natAbs.size y.natAbs.size ≤ 3*(16*(A+1)*(width y+1)) := by
  have h := Mul.price_le 0 (-1) y
  have ge : 16*(width y+1)≤16*(A+1)*(width y+1) := Nat.mul_le_mul_right _ (by omega)
  rw [mulTicks,show width (-1)=2 by rfl] at h
  omega

def make := (((pair.seq products).seq pack).seq (call Stream.scale 6 15 16))

def made (A : ℕ) (a : ℤ) (x : Atom) (s : Mem) :=
  put (put (loaded s x.point.1 x.point.2) 15 (word (atomWord a x)))
    16 (word (scaleRun A a (atomWord a x)).1)

theorem make_exec (A : ℕ) (l : Word) (a : ℤ) (m : ZMod N) (x : Atom) (xs : List Atom) (p v : Word) :
    make.Exec (running l a m (x::xs) p v) (made A a x (running l a m xs p v))
      (10*item A a x) := by
  let s := running l a m xs p v
  let t := loaded s x.point.1 x.point.2
  have h₁ := pair_exec l a m x xs p v
  have h₂ := products_exec a x.point.1 x.point.2 s
  have h₃ := pack_exec (a*x.point.1) (- (x.point.2:ℤ)) t
  have h₄ := store (Stream.scale_exec A a (atomWord a x)) 6 15 16
    (put t 15 (word (atomWord a x)))
  apply (((h₁.seq h₂).seq h₃).seq h₄).mono
  have u := Stream.mul_base A a x.point.1
  have g := Mul.price_le A a x.point.1
  have j := neg_cost A x.point.2
  have c := Stream.scale_lengths A a (atomWord a x)
  have k : 16*(width x.point.2+1)≤16*(A+1)*(width x.point.2+1) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold item
  unfold atomWord at *
  omega

def accumulate := (call Stream.multiply 3 16 2).seq (call Stream.multiply 4 8 2)

theorem not_nil {l p : Word} (pos : 0<l.length) (lp : p.length=l.length) : p≠[] := by
  intro e;rw [e,List.length_nil] at lp;omega

theorem factor_ne (A : ℕ) (a : ℤ) (x : Atom) : (scaleRun A a (atomWord a x)).1≠[] := by
  rw [scale_value];simp [LiteralPublicOrder.scale,atomWord]

def advance (A : ℕ) (l : Word) (a : ℤ) (p : Word) (x : Atom) :=
  multiplyRun A l p (scaleRun A a (atomWord a x)).1
def denom (A : ℕ) (l : Word) (a : ℤ) (v : Word) :=
  multiplyRun A l v (initial l.length a)

theorem accumulate_exec (A : ℕ) (l : Word) (a : ℤ) (m : ZMod N) (x : Atom) (xs : List Atom)
    (p v : Word) (pos : 0<l.length) (lp : p.length=l.length) (lv : v.length=l.length) :
    accumulate.Exec (made A a x (running l a m xs p v))
      (made A a x (running l a m xs (advance A l a p x).1 (denom A l a v).1))
      (30*(advance A l a p x).2+1+30*(denom A l a v).2) := by
  let s := made A a x (running l a m xs p v)
  let t := made A a x (running l a m xs (advance A l a p x).1 v)
  let w := made A a x (running l a m xs (advance A l a p x).1 (denom A l a v).1)
  have h := call_run (Stream.multiply_run A l p _ pos (not_nil pos lp) (factor_ne A a x))
    3 16 2 s t (by decide) rfl rfl rfl rfl rfl rfl
    (by intro i u _ _;simp [s,t,made,loaded,running,put,u])
  have h' := call_run (Stream.multiply_run A l v (initial l.length a) pos (not_nil pos lv)
    (not_nil pos (LiteralPublicOrder.initial_length _ _))) 4 8 2 t w (by decide)
    rfl rfl rfl rfl rfl rfl (by intro i u _ _;simp [w,t,made,loaded,running,put,u])
  exact h.seq h'

def keep (i : Slot) := decide (i.val<10)
def row := (make.seq accumulate).seq (Sweep.program keep)

theorem row_exec (A : ℕ) (l : Word) (a : ℤ) (m : ZMod N) (x : Atom) (xs : List Atom)
    (p v : Word) (pos : 0<l.length) (lp : p.length=l.length) (lv : v.length=l.length) :
    row.Exec (running l a m (x::xs) p v)
      (running l a m xs (advance A l a p x).1 (denom A l a v).1)
      (60*(item A a x+(advance A l a p x).2+(denom A l a v).2)+6) := by
  have h := (make_exec A l a m x xs p v).seq (accumulate_exec A l a m x xs p v pos lp lv)
  apply Block.Exec.mono (h.sweep (b:=0) keep ?_ ?_)
  · omega
  · intro i e;fin_cases i <;> first | exact absurd e (by decide) | exact le_rfl
  · funext i;fin_cases i <;> rfl

end BitTape.Order.Field
#print axioms BitTape.Order.Field.row_exec
