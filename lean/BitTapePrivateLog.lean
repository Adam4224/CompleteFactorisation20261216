module

public import BitYPublicData
public import BitYPrivateCaptureData
public import BitTapeTreeStep

@[expose] public section

/-! Each private chronology tape is a stream of local tree records.
The absolute slot number is part of every record. -/
namespace BitTape.Private.Log
open BitXCode (T num RL RP RN more)
open BitYPrivate (listTree pairTree rowTree)
open BitYPublic (RPair RAtom RWord RRecords)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)

open TreeIO (tape width)
variable {N : ℕ}

def pointTree : ℕ × ℕ → T := pairTree num num
def factorsTree := listTree pointTree

def atomTree (x : Atom) : T :=
  .pair (num x.parent) (.pair (pointTree x.point)
    (.pair (factorsTree x.rational) (.pair (factorsTree x.algebraic) .nil)))

def wordTree (xs : Word) := listTree atomTree xs

def recordTree : (ℕ × ℕ) × Word → T := pairTree pointTree wordTree
def recordsTree (r : Records) := listTree recordTree r

def item (i : ℕ) (x : T) := tape (.pair (num i) x) ++ [Cell.last]
def encode {A : Type} (out : A→T) (xs : List (ℕ × A)) : List Cell := xs.flatMap (fun (i,y) => item i (out y))
def obs (xs : List (ℕ×ℕ)) := encode num xs
def kept (xs : List (ℕ×Records)) := encode recordsTree xs
def scalars (xs : List (ℕ×PrivateChronological.Row N)) := encode rowTree xs

@[simp] theorem encode_nil {A : Type} (f : A→T) : encode f []=[] := rfl
@[simp] theorem encode_cons {A : Type} (f : A→T) (x : ℕ × A) (xs : List (ℕ × A)) :
    encode f (x::xs)=item x.1 (f x.2)++encode f xs := rfl
theorem encode_append {A : Type} (f : A→T) (xs ys : List (ℕ × A)) :
    encode f (xs++ys)=encode f xs++encode f ys := List.flatMap_append

@[simp] theorem item_length (i : ℕ) (x : T) :
    (item i x).length=width (num i)+width x+2 := by
  simp only [item,List.length_append,List.length_singleton,TreeIO.tape_len,TreeIO.pair_width,Nat.add_assoc]

theorem item_clean (i : ℕ) (x : T) : Cell.last ∉ tape (.pair (num i) x) := by
  simp [tape,bits]

private theorem list_rep {A : Type} {R : BitXCode.Rel A} {enc : A→T} (law : ∀ x,R x (enc x))
    (xs : List A) : RL R xs (listTree enc xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨_,_,rfl,law x,ih⟩

theorem point_repr (p : ℕ×ℕ) : RPair p (pointTree p) := ⟨_,_,rfl,rfl,rfl⟩
theorem factors_repr (l : SmallPart.Factors) : RL RPair l (factorsTree l) := list_rep point_repr l
theorem atom_repr (a : Atom) : RAtom a (atomTree a) :=
  ⟨rfl,point_repr _,factors_repr _,factors_repr _,trivial⟩
theorem word_repr (w : Word) : RWord w (wordTree w) := list_rep atom_repr w
theorem record_repr (r : (ℕ×ℕ)×Word) : RP RPair RWord r (recordTree r) :=
  ⟨_,_,rfl,point_repr _,word_repr _⟩
theorem records_repr (r : Records) : RRecords r (recordsTree r) := list_rep record_repr r

theorem encode_eq_of_tree {A : Type} (f : A→T) (x : ℕ×A) (xs : List (ℕ×A)) :
    (encode f (x::xs)).reverse=(encode f xs).reverse++(item x.1 (f x.2)).reverse := by
  rw [encode_cons,List.reverse_append]

end BitTape.Private.Log
#print axioms BitTape.Private.Log.records_repr
