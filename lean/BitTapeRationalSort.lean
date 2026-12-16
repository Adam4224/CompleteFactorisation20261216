module

public import BitTapeRationalCombine
public import BitTapeOrder
public import BitTapeRadix
public import BitTapeLink

@[expose] public section

namespace BitTape.Rational
open BitTape.Reduce (Stack L bank setup both idle row recBody output_eq row_size no_last header header_size row_form)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 700000
open LiteralPublicRational (Entry code combine sorted grouped)
open FifthSignedSourceWord (RationalKey)
open BitPublicRationalReserve (exponentMass exponent_member exponent_cons combine_mass combine_length)
open BitPublicBackendClock (keyWidths)
variable {w d N : ℕ} {a b : Entry} {xs : List Entry}


def extra (r : RationalKey → ZMod N) (k : RationalKey) :=
  negative k :: high (r k).val N.size

namespace Group
variable {n : ℕ} (aux : RationalKey → List Bool)

theorem radix_sorted (h : Fit w d xs) : radix w (rows aux d xs)=rows aux d (sorted xs) := by
  rw [radix_eq_mergeSort]
  · unfold rows sorted
    rw [List.map_mergeSort (s:=fun a b : Row => decide (a.1≤b.1)) ?_]
    intros
    rfl
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (h.1 a ha).1

def size (w d n : ℕ) := w+(2*n+1+d)+3

theorem cells (fixed : ∀ k,(aux k).length=n) (p q d : ℕ) (xs : List Entry) :
    (block p q (rows aux d xs)).length=xs.length * size (q+p) d n := by
  induction xs with
  | nil => simp [rows,block]
  | cons a xs ih =>
    simp only [rows,block,List.map_cons,List.flatMap_cons,List.length_append,length_stage,
      List.length_cons,Nat.succ_mul] at ih ⊢
    rw [ih,Nat.add_comm]
    simp [word,data,fixed,size]

def stage : Link StableRadix.Stack Unit where
  toSlot | .src => some () | _ => none
  fromSlot _ := some .src
  forward := by intro i j; cases i <;> simp
  backward := by intro j i; cases i <;> simp

def reduce : Link Stack Unit where
  toSlot | .main => some () | _ => none
  fromSlot _ := some .main
  forward := by intro i j; cases i <;> simp
  backward := by intro j i; cases i <;> simp

def program : Block Unit :=
  (stage.call StableRadix.rule .start .done StableRadix.stopped).seq
    (reduce.call rule .start .done stopped)

def price (w d n l : ℕ) :=
  10*(w+1)*(l*size w d n+1)+1+(6*(l*size w d n)+5*l+2)

theorem exec (fixed : ∀ k,(aux k).length=n) (h : Fit w d xs) :
    program.Exec (fun _=>input w (rows aux d xs))
      (fun _=>output w (rows aux d (grouped xs))) (price w d n xs.length) := by
  have left := StableRadix.runs w (rows aux d xs)
  rw [radix_sorted aux h,show (input w (rows aux d xs)).length=_ from cells aux fixed 0 w d xs,
    Nat.add_zero] at left
  have right := run aux h.sorted
  unfold Rational.price at right
  rw [show (output w (rows aux d (sorted xs))).length=_ from cells aux fixed w 0 d (sorted xs),
    Nat.zero_add,(LiteralPublicRational.sorted_perm xs).length_eq] at right
  let mid : Store Unit Cell := fun _=>output w (rows aux d (sorted xs))
  refine Block.Exec.seq (s:=mid) (stage.invoke StableRadix.stopped left ?_ ?_ ?_)
    (reduce.invoke stopped right ?_ ?_ ?_) <;> intro i <;> cases i <;> first | rfl | intro h; cases h

end Group

theorem extra_length (r : RationalKey → ZMod N) (k : RationalKey) :
    (extra r k).length=N.size+1 := by simp [extra,high,low]

theorem group_paid (r : RationalKey → ZMod N) (h : Fit w d xs) :
    Group.program.Paid (fun _=>input w (rows (extra r) d xs))
      (fun _=>output w (rows (extra r) d (grouped xs))) (2*Group.price w d (N.size+1) xs.length) :=
  (Group.exec _ (extra_length r) h).paid

end BitTape.Rational
#print axioms BitTape.Rational.group_paid
