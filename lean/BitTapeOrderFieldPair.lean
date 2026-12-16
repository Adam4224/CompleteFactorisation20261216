module

public import BitTapeOrderFieldData

@[expose] public section

/-! Point stream consumption and ordered two-term coefficient assembly. -/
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

open Stream.Shift (action read_exec close_exec turn_exec)

def pair := (call (action (.read false)) 7 10 31).seq
  (call (action (.read false)) 7 11 31)

def loaded (s : Mem) (x y : ℤ) := put (put s 10 (term x)) 11 (term y)

theorem pair_exec (l : Word) (a : ℤ) (m : ZMod N) (x : Atom) (xs : List Atom) (p v : Word) :
    pair.Exec (running l a m (x::xs) p v)
      (loaded (running l a m xs p v) x.point.1 x.point.2)
      (2*width x.point.1+2*width x.point.2+5) := by
  let s := running l a m xs p v
  let t := put (put s 7 (record x.point.2++points xs)) 10 (term x.point.1)
  have h := call_run (read_exec false x.point.1 (record x.point.2++points xs) [])
    7 10 31 (running l a m (x::xs) p v) t (by decide) (points_cons _ _) rfl rfl rfl rfl rfl
    (by intro i u w _;simp [t,s,running,input,put,u,w])
  have g := call_run (read_exec false x.point.2 (points xs) [])
    7 11 31 t (loaded s x.point.1 x.point.2) (by decide) rfl rfl rfl rfl rfl rfl
    (by intro i u w _;simp [t,loaded,put,u,w])
  exact (h.seq g).mono (by omega)

def products := (call Mul.block 6 10 12).seq (call Mul.block 9 11 13)

theorem products_exec (a x y : ℤ) (s : Mem)
    (e : s 6=term a := by rfl) (f : s 9=term (-1) := by rfl)
    (g : s 12=[] := by rfl) (h : s 13=[] := by rfl) :
    products.Exec (loaded s x y) (put (put (loaded s x y) 12 (term (a*x))) 13 (term (-y)))
      (Mul.price a.natAbs.size x.natAbs.size+1+Mul.price (-1:ℤ).natAbs.size y.natAbs.size) := by
  have j := store (Mul.exec a x) 6 10 12 (loaded s x y) (by decide) e rfl g
  have k := store (Mul.exec (-1) y) 9 11 13 (put (loaded s x y) 12 (term (a*x)))
    (by decide) f rfl h
  rw [neg_one_mul] at k
  exact j.seq k

def pack := ((call (action (.turn true)) 12 14 31).seq
  (call (action (.turn true)) 13 14 31)).seq (call (action (.turn false)) 14 15 31)

theorem pack_exec (x y : ℤ) (s : Mem) (e : s 12=[] := by rfl)
    (f : s 13=[] := by rfl) (g : s 14=[] := by rfl) (h : s 15=[] := by rfl)
    (u : s 31=[] := by rfl) :
    pack.Exec (put (put s 12 (term x)) 13 (term y)) (put s 15 (word [x,y]))
      (2*(word [x,y]).length+3) := by
  let t := put (put s 13 (term y)) 14 (record x).reverse
  let w := put s 14 (word [x,y]).reverse
  have c := close_exec x [] []
  rw [List.append_nil] at c
  have h₁ := call_run c 12 14 31 (put (put s 12 (term x)) 13 (term y)) t
    (by decide) rfl g u e rfl u (by intro i a b _;simp [t,put,a,b])
  have d := close_exec y (record x).reverse []
  rw [show (record y).reverse++(record x).reverse=(word [x,y]).reverse by simp] at d
  have h₂ := call_run d 13 14 31 t w (by decide)
    rfl rfl u f rfl u (by intro i a b _;simp [w,t,put,a,b])
  have z := turn_exec (word [x,y]).reverse [] []
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at z
  have h₃ := call_run z 14 15 31 w (put s 15 (word [x,y])) (by decide)
    rfl h u g rfl u (by intro i a b _;simp [w,put,a,b])
  apply ((h₁.seq h₂).seq h₃).mono
  simp only [Stream.word_cons,List.length_append,Stream.word_nil,Stream.record_length]
  omega

end BitTape.Order.Field
#print axioms BitTape.Order.Field.pack_exec
