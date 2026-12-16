module

public import BitYReconstructPair
public import BitYReconstructAtoms
public import BitYReconstructProductsFee
public import BitYReconstructLiftSupport

@[expose] public section

noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}

def secondList (a : ℤ) (d : ℕ) (xs : List Atom) := xs.map (fun _ => initial d a)

theorem second_eq (a : ℤ) (d : ℕ) (xs : List Atom) :
    secondList a d xs = List.replicate xs.length (initial d a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,←ih]
    rfl

theorem point_length {xs : List Atom} (h : Within x ρ (listTree coordTree xs) i)
    (fit : xs.length.size≤B) :
    Within (measureWord x) ρ (num xs.length) (i+xs.length*(15*B+18)+6) := by
  have r := list_repr (R:=fun a t=>t=coordTree a) (enc:=coordTree) (fun _ => rfl) xs
  exact (Within.app Within.lam h (BitYScalar.length_counted r fit ρ)).mono (by omega)

def buildProducts : T :=
  let m := T.arg.fst
  let a := T.arg.snd.fst
  let d := T.arg.snd.snd.snd.fst
  let n := T.arg.snd.snd.snd.snd.fst
  let xs := T.arg.snd.snd.snd.snd.snd
  let size := measureWord xs
  let first := atomsCode m a xs
  let one := initialCode d (signed 1)
  let second := copiesCode size (initialCode d a)
  .mk first (.mk one (.mk second (feeCode m d size n a)))

def buildCost (B d m : ℕ) (a : ℤ) :=
  (d+1)*(30*B+50)+(d+1)*(30*B+50)+m*(15*B+18)+m*(15*B+18)+m*(15*B+22)+
    68*width a+10*feeBook B+160

theorem build_products (A n : ℕ) (a : ℤ) (low : Word) (xs : List Atom) (ρ : T)
    (large : (atomsRun A a xs).2.size≤B)
    (fit : (productsFee A low.length xs.length n a).size≤B) :
    Within buildProducts (T.pair (productData A a low n xs) ρ)
      (finalData (atomsRun A a xs) (initial low.length 1) (secondList a low.length xs)
        (productsFee A low.length xs.length n a))
      (atomsWork B*(atomsRun A a xs).2 + buildCost B low.length xs.length a) := by
  let e := T.pair (productData A a low n xs) ρ
  have q : Within .arg e (productData A a low n xs) 2 := .arg
  have m : Within T.arg.fst e (num A) 3 := q.fst
  have h : Within T.arg.snd.fst e (integer a) 4 := q.snd.fst
  have d : Within T.arg.snd.snd.snd.fst e (num low.length) 6 := q.snd.snd.snd.fst
  have r : Within T.arg.snd.snd.snd.snd.fst e (num n) 7 := q.snd.snd.snd.snd.fst
  have x : Within T.arg.snd.snd.snd.snd.snd e (listTree coordTree xs) 7 := q.snd.snd.snd.snd.snd
  have paid := fee_ge A low.length xs.length n a
  have wd := (Nat.size_le_size (show low.length≤productsFee A low.length xs.length n a by omega)).trans fit
  have wx := (Nat.size_le_size (show xs.length≤productsFee A low.length xs.length n a by omega)).trans fit
  have size := point_length x wx
  have first := atoms_counted m h x large
  have one := initial_counted d (Within.literal (y:=integer 1)) wd
  have second := copies_counted wordTree (initial low.length a) size (initial_counted d h wd) wx
  have fee := fee_counted m d size r h fit
  rw [second_eq]
  exact (first.mk (one.mk (second.mk fee))).mono (by unfold buildCost; omega)

end BitYReconstruct
#print axioms BitYReconstruct.build_products
