module

public import BitTapeOrderFieldAtom
public import BitTapeOrderAnswer

@[expose] public section

/-! Simultaneous folds over the same physical points. Only the two
current products survive across row boundaries. -/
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

def factors (l : Word) (a : ℤ) (xs : List Atom) := xs.map fun _ => initial l.length a

def folds (A : ℕ) (l : Word) (a : ℤ) (xs : List Atom) (p v : Word) : Run (Word×Word) :=
  let xs' := atomsRun A a xs
  let pp := productRun A l xs'.1 p
  let vv := productRun A l (factors l a xs) v
  ((pp.1,vv.1),xs'.2+pp.2+vv.2)

theorem fold_step (A : ℕ) (l : Word) (a : ℤ) (x : Atom) (xs : List Atom) (p v : Word) :
    folds A l a (x::xs) p v =
      let r := advance A l a p x
      let d := denom A l a v
      let t := folds A l a xs r.1 d.1
      (t.1,item A a x+r.2+d.2+t.2+(A+1)+(A+1)) := by
  simp only [folds,atomsRun,productRun,advance,denom,factors,List.map_cons,item]
  congr 1;omega

theorem nonempty (x : Atom) (xs : List Atom) : points (x::xs)≠[] := by
  simp [record,term,Rect.Signed.tape]

def scan := row.loop 7

theorem scan_exec (A : ℕ) (l : Word) (a : ℤ) (m : ZMod N) (xs : List Atom)
    (p v : Word) (pos : 0<l.length) (lp : p.length=l.length) (lv : v.length=l.length) :
    scan.Exec (running l a m xs p v)
      (running l a m [] (folds A l a xs p v).1.1 (folds A l a xs p v).1.2)
      (60*(folds A l a xs p v).2) := by
  induction xs generalizing p v with
  | nil =>
    simp only [folds,atomsRun,factors,List.map_nil,productRun]
    exact (Block.exit row rfl).mono (by omega)
  | cons x xs ih =>
    have b := row_exec A l a m x xs p v pos lp lv
    have lp' : (advance A l a p x).1.length=l.length := by
      rw [advance,multiply_value,LiteralPublicOrder.multiply_length _ _ _ pos]
    have lv' : (denom A l a v).1.length=l.length := by
      rw [denom,multiply_value,LiteralPublicOrder.multiply_length _ _ _ pos]
    have ne : running l a m (x::xs) p v 7≠[] := nonempty x xs
    have r := b.iter ne (ih _ _ lp' lv')
    rw [fold_step]
    dsimp only
    exact r.mono (by omega)

def one (l : Word) := initial l.length 1
def productsRun (A : ℕ) (l : Word) (a : ℤ) (xs : List Atom) :=
  folds A l a xs (one l) (one l)

theorem products_len (A : ℕ) (l : Word) (a : ℤ) (xs : List Atom) (pos : 0<l.length) :
    (productsRun A l a xs).1.1.length=l.length := by
  simp only [productsRun,folds,one,product_value]
  exact LiteralPhysicalFieldData.product_width _ pos _

def link : Link Slot Slot where
  toSlot i := if i.val<6 then some i else none
  fromSlot i := if i.val<6 then some i else none
  forward := by intro i j h;split at h <;> cases h;split <;> first | contradiction | rfl
  backward := by intro i j h;split at h <;> cases h;split <;> first | contradiction | rfl

def answer := link.subcall Answer.block

theorem answer_exec [NeZero N] (A : ℕ) (l : Word) (a : ℤ) (m : ZMod N) (p v : Word)
    (big : 1<N) (pos : 0<l.length) (lp : p.length=l.length) :
    answer.Exec (running l a m [] p v)
      (put (running l a m [] p v) 5 (Answer.result (answerRun A l p v m).1))
      (Answer.price N l.length (answerRun A l p v m).2) := by
  apply link.subrun (Answer.exec A l p v m big pos lp)
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl
  · intro i h
    have ne : i≠5 := by intro eq;subst i;cases h
    simp [put,ne]

end BitTape.Order.Field
#print axioms BitTape.Order.Field.scan_exec
#print axioms BitTape.Order.Field.answer_exec
