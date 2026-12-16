module

public import BitTapeOrderNormalize
public import BitTapeOrderEuclidMath
public import BitTapeModMount

@[expose] public section

/-! Divide a retained positive coefficient by two, choosing the sign
of the result. The low digit is removed before canonicalization. -/
namespace BitTape.Order.Half
open BitTape.Order.Add (term term_length ofMag)
open BitTape.Mod

def bank (d r : List Cell) : Store Bool Cell
  | false => d
  | true => r

abbrev Wide := Bool ⊕ Bool

def store (d r x s : List Cell) : Store Wide Cell
  | .inl i => bank d r i
  | .inr false => x
  | .inr true => s

private theorem fill (d r : List Cell) : store d r [] []=Block.fill Bool (bank d r) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def copy := Block.copy (Sum.inl false : Wide) (.inr false) Sum.inl_ne_inr

def strip (neg : Bool) := Control.one (I:=Wide) (fun _ => fun
  | .inr false => .pop
  | .inr true => .push (.bit neg)
  | _ => .stay)

def halve := Control.one (I:=Wide) (fun _ => fun
  | .inr false => .pop
  | _ => .stay)

def ports : Link Add.Port Wide where
  toSlot
    | .x => some (.inr false)
    | .y => some (.inr true)
    | .out => some (.inl true)
  fromSlot
    | .inr false => some .x
    | .inr true => some .y
    | .inl true => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def normalize := ports.subcall Normalize.block
def clear := Block.clear (Sum.inr true : Wide)
def inner (neg : Bool) := copy.seq ((strip neg).seq (halve.seq (normalize.seq clear)))

def block (neg : Bool) : Block Bool := Mount.hide (inner neg)

def result (neg : Bool) (d : ℤ) := ofMag neg (d.natAbs/2)

def price (w : ℕ) : ℕ := 5*w+24

theorem exec {d : ℤ} (pos : 0<d) (neg : Bool) :
    (block neg).Exec (bank (term d) []) (bank (term d) (term (result neg d))) (price d.natAbs.size) := by
  let w := d.natAbs.size
  let m := term d
  let raw := Rect.nat d.natAbs
  let r := term (result neg d)
  let tail := bits (BitXHeap.encode (w-1) (d.natAbs/2))
  let s : List Cell := [.bit neg]
  have dc : d.natAbs<2^w := Nat.lt_size_self _
  have wp : 0<w := Nat.size_pos.mpr (Trunc.abs_pos pos)
  have lower : d.natAbs/2<2^(w-1) := by
    rw [show w=w-1+1 by omega,pow_succ] at dc
    omega
  have strip_eq : raw.tail=tail := by
    change (bits (BitXHeap.encode w d.natAbs)).tail=tail
    have sw : w=w-1+1 := by omega
    conv_lhs => rw [sw,BitXHeap.encode]
    rfl
  have c : copy.Exec (store m [] [] []) (store m [] m []) (3*m.length+4) :=
    Block.copy_exec (Sum.inl false) (Sum.inr false) Sum.inl_ne_inr rfl rfl rfl
      (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have d₀ : (strip neg).Exec (store m [] m []) (store m [] raw s) 1 := by
    apply Control.exec
    rintro (i|i) <;> cases i <;> rfl
  have d₁ : halve.Exec (store m [] raw s) (store m [] tail s) 1 := by
    apply Control.exec
    rintro (i|i) <;> cases i <;> first | rfl | exact strip_eq
  have e : normalize.Exec (store m [] tail s) (store m r [] s) (Normalize.price (w-1)) := by
    apply ports.subrun (Normalize.exec_nat lower neg)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) h <;> cases i <;> first | rfl | cases h
  have f : clear.Exec (store m r [] s) (store m r [] []) 3 :=
    Block.clear_exec (a:=[.bit neg]) (Sum.inr true) rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  apply Mount.hide_exec (P:=inner neg)
  rw [←fill,←fill]
  refine (c.seq (d₀.seq (d₁.seq (e.seq f)))).mono ?_
  simp only [m,term_length,price,Normalize.price,w]
  omega

theorem positive_value {d : ℤ} (pos : 0<d) : result false d=d/2 := by
  simp only [result,ofMag,Bool.false_eq_true,ite_false]
  have h := Trunc.abs_eq pos
  exact (Int.natCast_ediv _ _).trans (by rw [h]; rfl)

theorem negative_value {d : ℤ} (pos : 0<d) : result true d=-(d/2) := by
  simp only [result,ofMag,ite_true]
  rw [←positive_value pos]
  rfl

theorem width {d : ℤ} (neg : Bool) : (result neg d).natAbs.size≤d.natAbs.size := by
  rw [result,Add.abs_mag]
  exact Nat.size_le_size (Nat.div_le_self _ _)

end BitTape.Order.Half
