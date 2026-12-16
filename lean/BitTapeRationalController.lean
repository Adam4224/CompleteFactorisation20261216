module

public import BitTapeRationalFold
public import BitTapePickInitOne

@[expose] public section

namespace BitTape.Rational
open BitTape.Reduce (L header row row_form output_eq)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code grouped)
open FifthSignedSourceWord (RationalKey)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 11000
variable {N w d : ℕ} {a : Entry} {xs : List Entry}

open MainInternalChildLoop (Outcome)
open BitPublicBackendClock (rationalRun rational_value)

inductive Port where
  | src | acc | modulus | fail | factor
  deriving DecidableEq
instance : Fintype Port := ⟨{.src,.acc,.modulus,.fail,.factor},by intro i;cases i <;> simp⟩

def setup (s z m f g : L) : Store Port Cell
  | .src => s
  | .acc => z
  | .modulus => m
  | .fail => f
  | .factor => g

def result : Outcome N (ZMod N) → Store Port Cell
  | .row z => setup [] (num N.size z.val) (num N.size N) [] []
  | .factor d _ => setup [] [] (num N.size N) [] (num N.size d)
  | .failed => setup [] [] (num N.size N) [.bit true] []

def groupLink : Link Unit Port where
  toSlot _ := some .src
  fromSlot | .src => some () | _ => none
  forward := by intro i j h;cases i;cases h;rfl
  backward := by intro j i h;cases j <;> cases h; rfl

def initLink : Link Pick.Scalar.Read.I Port where
  toSlot
    | .src => some .modulus
    | .dst => some .acc
    | _ => none
  fromSlot
    | .modulus => some .src
    | .acc => some .dst
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def foldLink : Link Round.Port Port where
  toSlot
    | .src => some .src
    | .acc => some .acc
    | .modulus => some .modulus
    | .fail => some .fail
    | .factor => some .factor
    | _ => none
  fromSlot
    | .src => some .src
    | .acc => some .acc
    | .modulus => some .modulus
    | .fail => some .fail
    | .factor => some .factor
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def source (r : RationalKey → ZMod N) (w d : ℕ) (xs : List Entry) : L := input w (rows (extra r) d xs)
def ready (N : ℕ) (x : L) := setup x [] (num N.size N) [] []

def sort := groupLink.subcall Group.program
def init := initLink.call Pick.InitOne.rule .start .done Pick.InitOne.stopped
def controller (P : Block Signed.Port) := (sort.seq init).seq (foldLink.subcall (Round.loop P))

def cost (w d n u l : ℕ) := Group.price w d (n+1) l+1+(2*n+2)+1+Round.price w d n u l

variable {P : Block Signed.Port} {u : ℕ}
theorem sort_exec (r : RationalKey → ZMod N) (h : Fit w d xs) :
    sort.Exec (ready N (source r w d xs)) (ready N (Round.stream r w d (grouped xs)))
      (Group.price w d (N.size+1) xs.length) :=
  groupLink.subrun (Group.exec _ (extra_length r) h) (by intro i;cases i;rfl)
    (by intro i;cases i;rfl) (by intro i h;cases i <;> first | rfl | cases h)

theorem init_exec (big : 1<N) (s : L) :
    init.Exec (ready N s) (setup s (num N.size (1:ZMod N).val) (num N.size N) [] []) (2*N.size+2) := by
  have pos : 0<N.size := by
    have h := Nat.lt_size_self N
    by_contra! e
    rw [show N.size=0 by omega,pow_zero] at h
    omega
  rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt big]
  exact initLink.invoke Pick.InitOne.stopped (Pick.InitOne.run N N.size pos)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i h;cases i <;> first | rfl | cases h)

theorem fold_exec (big : 1<N) [NeZero N] (inv : Signed.Inverts P N u)
    (r : RationalKey → ZMod N) (h : Fit w d xs) (z : ZMod N) :
    (foldLink.subcall (Round.loop P)).Exec
      (setup (Round.stream r w d xs) (num N.size z.val) (num N.size N) [] [])
      (result (LiteralPublicRationalEval.fold r xs z))
      (Round.price w d N.size u xs.length) := by
  apply foldLink.subrun (Round.exec r z big inv h)
  · intro i;cases i <;> rfl
  · intro i;cases LiteralPublicRationalEval.fold r xs z <;> cases i <;> rfl
  · intro i h;cases i <;> cases h

theorem controller_exec (big : 1<N) (inv : Signed.Inverts P N u)
    (A : ℕ) (r : RationalKey → ZMod N) (h : Fit w d xs) :
    (controller P).Exec (ready N (source r w d xs)) (result (rationalRun A r xs).1)
      (cost w d N.size u xs.length) := by
  let _ : NeZero N := ⟨by omega⟩
  rw [rational_value A (by omega)]
  have g := fold_exec big inv r h.sorted.combined 1
  have all := ((sort_exec r h).seq (init_exec big _)).seq g
  have le := BitPublicRationalReserve.combine_length (LiteralPublicRational.sorted xs)
  rw [(LiteralPublicRational.sorted_perm _).length_eq] at le
  refine all.mono ?_
  unfold cost Round.price
  gcongr

end BitTape.Rational
#print axioms BitTape.Rational.controller_exec
