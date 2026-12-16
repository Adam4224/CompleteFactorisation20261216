module

public import BitTapeOrderTrunc
public import BitTapeOrderAdd
public import BitTapeModBranch

@[expose] public section

/-! Correct a truncating result only when the signed remainder is
negative. Quotient correction adds -1 and remainder correction adds d. -/
namespace BitTape.Order.Euclid
open BitTape.Order.Add (Port term term_length bank)

inductive Work where
  | q | r | offset | flag
  deriving DecidableEq

instance : Fintype Work where
  elems := {.q,.r,.offset,.flag}
  complete i := by cases i <;> simp

abbrev Wide := Port ⊕ Work

def store (a b out q r o f : List Cell) : Store Wide Cell
  | .inl i => bank a b out i
  | .inr .q => q
  | .inr .r => r
  | .inr .offset => o
  | .inr .flag => f

theorem fill (a b out : List Cell) : store a b out [] [] [] []=Block.fill Work (bank a b out) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def truncLink : Link Trunc.Port Wide where
  toSlot
    | .x => some (.inl .x)
    | .y => some (.inl .y)
    | .quo => some (.inr .q)
    | .rem => some (.inr .r)
  fromSlot
    | .inl .x => some .x
    | .inl .y => some .y
    | .inr .q => some .quo
    | .inr .r => some .rem
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def trunc := truncLink.subcall Trunc.block

theorem trunc_exec {a d : ℤ} (pos : 0<d) :
    trunc.Exec (store (term a) (term d) [] [] [] [] [])
      (store (term a) (term d) [] (term (Trunc.quotient a d)) (term (Trunc.remainder a d)) [] [])
      (Trunc.price a.natAbs.size d.natAbs.size) := by
  apply truncLink.subrun (Trunc.exec (a:=a) pos)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

def flag : Wide := .inr .flag
def offset : Wide := .inr .offset

def mark := Control.one (I:=Wide) (fun v i =>
  if i=flag then match v (.inr .r) with | some c => .push c | none => .stay else .stay)

private theorem mark_exec (x y q : List Cell) (r : ℤ) :
    mark.Exec (store x y [] q (term r) [] [])
      (store x y [] q (term r) [] [.bit (Rect.Signed.sign r)]) 1 := by
  apply Control.exec
  rintro (i|i) <;> cases i <;> rfl

def pushOne := Control.one (I:=Wide) (fun _ i => if i=offset then .push (.bit true) else .stay)

def literal := pushOne.seq pushOne

def copy := Block.copy (Sum.inl Port.y : Wide) offset Sum.inl_ne_inr

def produce (r : Bool) : Block Wide := if r then copy else literal

def gate (r : Bool) := Mod.Branch.block (produce r) flag

def ensure := Control.one (I:=Wide) (fun v i =>
  if i=offset && (v offset).isNone then .push (.bit false) else .stay)

def adjustment (remainder : Bool) (d r : ℤ) : ℤ := if r<0 then if remainder then d else -1 else 0

private theorem adjust_exec (b : Bool) (x q : List Cell) (d r : ℤ) :
    ((mark.seq (gate b)).seq ensure).Exec (store x (term d) [] q (term r) [] [])
      (store x (term d) [] q (term r) (term (adjustment b d r)) []) (3*d.natAbs.size+13) := by
  let y := term d
  let data := term r
  let s := Rect.Signed.sign r
  have start := mark_exec x y q r
  have frame (c : Bool) : ∀ i,i ≠ flag →
      store x y [] q data [] [.bit c] i=store x y [] q data [] [] i := by
    rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim
  by_cases neg : r<0
  · have s' : s=true := decide_eq_true neg
    change mark.Exec (store x y [] q data [] []) (store x y [] q data [] [.bit s]) 1 at start
    rw [s'] at start
    let t := if b then d else -1
    let dst := (term t)
    have move : (produce b).Exec (store x y [] q data [] []) (store x y [] q data dst [])
        (3*d.natAbs.size+7) := by
      cases b with
      | false =>
        have h₁ : pushOne.Exec (store x y [] q data [] []) (store x y [] q data [.bit true] []) 1 := by
          apply Control.exec
          rintro (i|i) <;> cases i <;> rfl
        have h₂ : pushOne.Exec (store x y [] q data [.bit true] [])
            (store x y [] q data [.bit true,.bit true] []) 1 := by
          apply Control.exec
          rintro (i|i) <;> cases i <;> rfl
        change (pushOne.seq pushOne).Exec (store x y [] q data [] []) (store x y [] q data (term (-1)) []) _
        rw [show term (-1)=[.bit true,.bit true] by decide]
        refine (h₁.seq h₂).mono ?_
        omega
      | true =>
        have h : copy.Exec (store x y [] q data [] []) (store x y [] q data y []) (3*y.length+4) :=
          Block.copy_exec (Sum.inl Port.y) offset Sum.inl_ne_inr rfl rfl rfl
            (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
        refine h.mono ?_
        simp only [y,term_length]
        omega
    have taken := Mod.Branch.run (produce b) flag (m:=store x y [] q data [] [.bit true]) rfl (frame true) move
    have keep : ensure.Exec (store x y [] q data dst []) (store x y [] q data dst []) 1 := by
      apply Control.exec
      rintro (i|i)
      · cases i <;> rfl
      · cases i with
        | offset => simp [offset,store,peek,Cmd.act,dst,Rect.Signed.tape]
        | _ => rfl
    rw [adjustment,ite_eq_left neg]
    exact ((start.seq taken).seq keep).mono (by omega)
  · have s' : s=false := decide_eq_false neg
    change mark.Exec (store x y [] q data [] []) (store x y [] q data [] [.bit s]) 1 at start
    rw [s'] at start
    have skip := Mod.Branch.skip (produce b) flag (m:=store x y [] q data [] [.bit false])
      (s:=store x y [] q data [] []) rfl (frame false)
    have finish : ensure.Exec (store x y [] q data [] []) (store x y [] q data (term 0) []) 1 := by
      apply Control.exec
      rintro (i|i) <;> cases i <;> rfl
    rw [adjustment,ite_eq_right neg]
    exact ((start.seq skip).seq finish).mono (by omega)

def sumLink (remainder : Bool) : Link Port Wide where
  toSlot
    | .x => some (.inr (if remainder then .r else .q))
    | .y => some offset
    | .out => some (.inl .out)
  fromSlot
    | .inr .q => if remainder then none else some .x
    | .inr .r => if remainder then some .x else none
    | .inr .offset => some .y
    | .inl .out => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> cases remainder <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases remainder <;> cases h <;> rfl

def sum (b : Bool) := (sumLink b).subcall Add.block

private theorem sum_exec (b : Bool) (x y : List Cell) (q r e : ℤ) :
    (sum b).Exec (store x y [] (term q) (term r) (term e) [])
      (store x y (term ((if b then r else q)+e)) (term q) (term r) (term e) [])
      (Add.price (if b then r.natAbs.size else q.natAbs.size) e.natAbs.size) := by
  cases b
  case false =>
    apply (sumLink false).subrun (Add.exec q e)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) h <;> cases i <;> first | rfl | cases h
  case true =>
    apply (sumLink true).subrun (Add.exec r e)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) h <;> cases i <;> first | rfl | cases h

def cleanup :=
  (Block.clear (Sum.inr Work.q : Wide)).seq ((Block.clear (Sum.inr Work.r : Wide)).seq (Block.clear offset))

theorem cleanup_exec (x y o q r e : List Cell) :
    cleanup.Exec (store x y o q r e []) (store x y o [] [] [] []) (q.length+r.length+e.length+8) := by
  have a : (Block.clear (Sum.inr Work.q : Wide)).Exec (store x y o q r e []) (store x y o [] r e []) (q.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have b : (Block.clear (Sum.inr Work.r : Wide)).Exec (store x y o [] r e []) (store x y o [] [] e []) (r.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have c : (Block.clear offset).Exec (store x y o [] [] e []) (store x y o [] [] [] []) (e.length+2) :=
    Block.clear_exec _ rfl rfl (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  exact (a.seq (b.seq c)).mono (by omega)

def inner (b : Bool) := trunc.seq ((((mark.seq (gate b)).seq ensure)).seq ((sum b).seq cleanup))
def block (b : Bool) : Block Port := Mod.Mount.hide (inner b)

def price (a b : ℕ) : ℕ := Trunc.price a b+20*(a+b+3)

theorem exec (b : Bool) {a d : ℤ} (pos : 0<d) :
    (block b).Exec (bank (term a) (term d) []) (bank (term a) (term d) (term (if b then a%d else a/d)))
      (price a.natAbs.size d.natAbs.size) := by
  let q := Trunc.quotient a d
  let r := Trunc.remainder a d
  let e := adjustment b d r
  have t := trunc_exec (a:=a) pos
  have g := adjust_exec b (term a) (term q) d r
  have s := sum_exec b (term a) (term d) q r e
  have c := cleanup_exec (term a) (term d) (term ((if b then r else q)+e)) (term q) (term r) (term e)
  have res : (if b then r else q)+e = (if b then a%d else a/d) := by
    change (if b then r else q)+adjustment b d r = _
    have h := Trunc.euclid (a:=a) pos
    change a/d=(if r<0 then q-1 else q) ∧ a%d=(if r<0 then d+r else r) at h
    cases b <;> by_cases neg : r<0 <;> simp [adjustment,neg,h.1,h.2,sub_eq_add_neg,add_comm]
  have run := t.seq (g.seq (s.seq c))
  rw [res] at run
  apply Mod.Mount.hide_exec (P:=inner b)
  rw [←fill,←fill]
  refine run.mono ?_
  have hq : q.natAbs.size≤a.natAbs.size := Trunc.quotient_width a d
  have hr : r.natAbs.size≤d.natAbs.size := Trunc.remainder_width pos
  have he : e.natAbs.size≤d.natAbs.size+1 := by
    by_cases h : r<0 <;> cases b <;> simp [e,adjustment,h]
  cases b <;> simp only [term_length,price,Add.price,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem clock_bound (A : ℕ) (a d : ℤ) :
    price a.natAbs.size d.natAbs.size≤4*BitPublicLiftClock.divideTicks A a d := by
  unfold price Trunc.price Mod.Rem.price BitPublicLiftClock.divideTicks BitPublicOrderClock.width
  ring_nf
  omega

end BitTape.Order.Euclid

namespace BitTape.Order.Div
abbrev block := Euclid.block false
abbrev price := Euclid.price

theorem exec {q a : ℤ} (pos : 0<q) :
    block.Exec (Add.bank (Add.term a) (Add.term q) [])
      (Add.bank (Add.term a) (Add.term q) (Add.term (a/q))) (price a.natAbs.size q.natAbs.size) :=
  Euclid.exec false pos

theorem paid (A : ℕ) {q a : ℤ} (pos : 0<q) :
    block.Exec (Add.bank (Add.term a) (Add.term q) [])
      (Add.bank (Add.term a) (Add.term q) (Add.term (a/q))) (4*BitPublicLiftClock.divideTicks A a q) :=
  (exec pos).mono (Euclid.clock_bound A a q)

end BitTape.Order.Div

namespace BitTape.Order.Rem
abbrev block := Euclid.block true
abbrev price := Euclid.price

theorem exec {q a : ℤ} (pos : 0<q) :
    block.Exec (Add.bank (Add.term a) (Add.term q) [])
      (Add.bank (Add.term a) (Add.term q) (Add.term (a%q))) (price a.natAbs.size q.natAbs.size) :=
  Euclid.exec true pos

end BitTape.Order.Rem
#print axioms BitTape.Order.Div.paid
