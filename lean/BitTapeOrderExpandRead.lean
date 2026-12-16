module

public import BitTapeOrderExpandCore

@[expose] public section

/-! The same finite parser reads multiplicities, both point coordinates,
and the two factor lists. Only the multiplicity and coordinates are
retained. The input offset after reading a natural is its exact code
length, including the terminal false bit. -/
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

open BitXHeap (encode value value_encode encode_length)

def number (x : ℕ) := Pick.Content.nat.put x
def rawSeq (x : List Bool) := seq item x

theorem number_eq (x : ℕ) : number x=rawSeq (encode x.size x) := by
  change rawSeq (low x x.size)=_
  rw [Mod.Update.low_eq]

theorem number_length (x : ℕ) : (number x).length=2*x.size+1 := by
  have aux (xs : List Bool) : (rawSeq xs).length=2*xs.length+1 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (true::a::rawSeq xs).length=_
      rw [List.length_cons,List.length_cons,List.length_cons,ih];omega
  rw [number_eq,aux,encode_length]

def after : Mode → PC
  | .mult => .read
  | .x => .ysign
  | .y => .next
  | .left b => .tag (.right b)
  | .right b => .factors b

def packed (t : Mode) (xs : List Bool) (b : L) : L :=
  match t with
  | .mult => (bits xs).reverse ++ b
  | .x | .y => .last :: ((bits xs).reverse ++ b)
  | .left _ | .right _ => b

def putBit (t : Mode) (x : Bool) (b : L) : L :=
  match t with
  | .left _ | .right _ => b
  | _ => .bit x :: b

theorem digit_run (t : Mode) (k s o b : L) (n : ℕ) (xs : List Bool) :
    Run (.tag t) (st k (bits (rawSeq xs)++s) o b n)
      (after t) (st k s o (packed t xs b) n) (2*xs.length+1) := by
  induction xs generalizing b with
  | nil =>
    cases t <;> exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    let a := bits (rawSeq xs)++s
    have h : Run (.tag t) (st k (bits (rawSeq (x::xs))++s) o b n)
        (.digit t) (st k (.bit x::a) o b n) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    have g : Run (.digit t) (st k (.bit x::a) o b n)
        (.tag t) (st k a o (putBit t x b) n) 1 := by
      cases t <;> exact Runs.one rfl (by intro i;cases i <;> rfl)
    have eq : packed t (x::xs) b=packed t xs (putBit t x b) := by
      cases t <;> simp [packed,putBit,bits]
    rw [eq,List.length_cons]
    exact ((h.trans g).trans (ih _)).mono (by omega)

theorem read_run (t : Mode) (k s o b : L) (n x : ℕ) :
    Run (.tag t) (st k (bits (number x)++s) o b n)
      (after t) (st k s o (packed t (encode x.size x) b) n) (number x).length := by
  have h := digit_run t k s o b n (encode x.size x)
  rw [encode_length] at h
  rw [number_length,number_eq]
  exact h

theorem twice (k s o t : L) (n a : ℕ) :
    Run .twice (st k s o t n a) .restore (st k s o t 0 (2*n+a)) (2*n+1) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact .one rfl (by intro i;cases i <;> rfl)
  | succ n ih =>
    have h : Run .twice (st k s o t (n+1) a) .again (st k s o t n (a+1)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have g : Run .again (st k s o t n (a+1)) .twice (st k s o t n (a+2)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [show 2*(n+1)+a=2*n+(a+2) by omega]
    exact ((h.trans g).trans (ih _)).mono (by omega)

theorem restore (k s o t : L) (n a : ℕ) :
    Run .restore (st k s o t n a) .read (st k s o t (n+a)) (a+1) := by
  induction a generalizing n with
  | zero =>
    rw [Nat.add_zero]
    exact .one rfl (by intro i;cases i <;> rfl)
  | succ a ih =>
    have h : Run .restore (st k s o t n (a+1)) .restore (st k s o t (n+1) a) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [show n+(a+1)=n+1+a by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem count (k s o : L) (xs : List Bool) (t : L) :
    Run .read (st k s o ((bits xs).reverse++t)) .read (st k s o t (value xs))
      (3*xs.length+4*value xs) := by
  induction xs generalizing t with
  | nil => exact .refl _ _
  | cons b xs ih =>
    have h : Run .read (st k s o (.bit b::t) (value xs))
        .twice (st k s o t (value xs) b.toNat) 1 := by
      cases b <;> exact Runs.one rfl (by intro i;cases i <;> rfl)
    have g := twice k s o t (value xs) b.toNat
    have r := restore k s o t 0 (2*value xs+b.toNat)
    rw [Nat.zero_add] at r
    rw [show bits (b::xs)=.bit b::bits xs by rfl,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons,value]
    exact ((((ih (.bit b::t)).trans h).trans g).trans r).mono (by omega)

theorem multiplicity (k s o : L) (m : ℕ) :
    Run (.tag .mult) (st k (bits (number m)++s) o) .atom (st k s o [] m)
      ((number m).length+3*m.size+4*m+1) := by
  have h := read_run .mult k s o [] 0 m
  have g := count k s o (encode m.size m) []
  rw [value_encode (Nat.lt_size_self m),encode_length] at g
  have r : Run .read (st k s o [] m) .atom (st k s o [] m) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  exact ((h.trans g).trans r).mono (by omega)

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.multiplicity
