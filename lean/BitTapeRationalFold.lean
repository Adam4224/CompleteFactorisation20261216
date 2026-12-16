module

public import BitTapeRationalVisit

@[expose] public section

/-! At most one suffix is erased. The charge per record includes the
cells it would cost to erase that record, so the total remains linear
in the stream length, also on failure and proper-factor exits. -/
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

namespace Round
open MainInternalChildLoop (Outcome)
open LiteralPublicRationalEval (power)
open LiteralPublicFieldRoot (unitGuard)

def stream (r : RationalKey → ZMod N) (w d : ℕ) (xs : List Entry) :=
  output w (rows (extra r) d xs)
def loop (P : Block Signed.Port) := (program P).loop .src
def chunk (w d n u : ℕ) := Read.price w d n+1+visitPrice n d u+2+Group.size w d (n+1)
def price (w d n u l : ℕ) := l*chunk w d n u+1

variable {P : Block Signed.Port} {u : ℕ} {out : Outcome N (ZMod N)}
  (r : RationalKey → ZMod N) (z : ZMod N)

theorem stream_cons : stream r w d (a::xs) = row w (word (extra r) d a)++stream r w d xs := by
  simp only [stream,rows,List.map_cons,output_eq,List.flatMap_cons]

theorem nonempty (s : L) :
    frame (row w (word (extra r) d a)++s) z .src ≠ [] := by
  rw [row_form,header,List.cons_append]
  exact List.cons_ne_nil _ _

theorem next {y : ZMod N} (fit : a.2.natAbs<2^d)
    (h : (visit P).Exec (raw (stream r w d xs) z (r a.1) d a)
      (frame (stream r w d xs) y) (visitPrice N.size d u))
    (g : (loop P).Exec (frame (stream r w d xs) y) (result out) (price w d N.size u xs.length)) :
    (loop P).Exec (frame (stream r w d (a::xs)) z) (result out) (price w d N.size u (a::xs).length) := by
  rw [stream_cons]
  refine (((read_exec r z fit w _).seq h).iter (nonempty r z _) g).mono ?_
  rw [price,price,List.length_cons,Nat.succ_mul]
  unfold chunk;omega

theorem halt (fit : a.2.natAbs<2^d)
    (h : (visit P).Exec (raw (stream r w d xs) z (r a.1) d a)
      (result out) (visitPrice N.size d u+(stream r w d xs).length)) :
    (loop P).Exec (frame (stream r w d (a::xs)) z) (result out) (price w d N.size u (a::xs).length) := by
  rw [stream_cons]
  have nil : result out .src = [] := by cases out <;> rfl
  refine (((read_exec r z fit w _).seq h).iter (nonempty r z _) (Block.exit _ nil)).mono ?_
  have cells : (stream r w d xs).length=xs.length*Group.size w d (N.size+1) := by
    simpa only [stream,output,Nat.zero_add] using Group.cells _ (extra_length r) w 0 d xs
  have le : (stream r w d xs).length ≤ xs.length*chunk w d N.size u := by
    rw [cells]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  rw [price,List.length_cons,Nat.succ_mul]
  unfold chunk at *;omega

theorem nonunit [NeZero N] (big : 1<N) (P : Block Signed.Port) (u : ℕ)
    (evenZ : a.2%2=0) (nz : a.2 ≠ 0) (bad : (r a.1).val.gcd N ≠ 1) (fit : a.2.natAbs<2^d)
    (rest : Unit → Outcome N (ZMod N)) :
    (loop P).Exec (frame (stream r w d (a::xs)) z) (result (unitGuard (r a.1) rest))
      (price w d N.size u (a::xs).length) := by
  apply halt r z fit
  have h := nonunit_exec (stream r w d xs) z (r a.1) P d u big evenZ nz bad
  simp only [unitGuard,ite_eq_right bad]
  by_cases eq : (r a.1).val=0
  · simp only [eq,Nat.gcd_zero_left,lt_self_iff_false,false_and,and_false,dite_false]
    simpa only [result,eq,Classify.divisor,true_or,ite_true,Classify.failure,decide_true] using h
  · have pos := Nat.gcd_pos_of_pos_right (r a.1).val (by omega : 0<N)
    have hd : 1<(r a.1).val.gcd N ∧ (r a.1).val.gcd N<N ∧ (r a.1).val.gcd N∣N :=
      ⟨by omega,(Nat.gcd_le_left _ (Nat.pos_of_ne_zero eq)).trans_lt (ZMod.val_lt _),Nat.gcd_dvd_right _ _⟩
    rw [dite_eq_left hd]
    simpa only [result,eq,bad,Classify.divisor,or_false,ite_false,Classify.failure,decide_false,
      Bool.false_eq_true] using h

theorem exec [NeZero N] (big : 1<N) (inv : Signed.Inverts P N u) (fit : Fit w d xs) :
    (loop P).Exec (frame (stream r w d xs) z) (result (LiteralPublicRationalEval.fold r xs z))
      (price w d N.size u xs.length) := by
  induction xs generalizing z with
  | nil =>
    rw [price,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact Block.exit (program P) (m:=frame [] z) (i:=.src) rfl
  | cons a xs ih =>
    have q := fit.head.2.2
    rw [LiteralPublicRationalEval.fold]
    by_cases evenZ : a.2%2=0
    · rw [ite_eq_left evenZ]
      by_cases nz : a.2=0
      · rw [ite_eq_left nz]
        exact next r z q (zero_exec _ _ _ P d u nz) (ih z fit.tail)
      · rw [ite_eq_right nz]
        by_cases unit : (r a.1).val.gcd N=1
        · simp only [unitGuard,unit,ite_true]
          exact next r z q (unit_exec _ _ _ inv big evenZ nz unit fit.head.2.1 q) (ih _ fit.tail)
        · exact nonunit r z big P u evenZ nz unit q _
    · rw [ite_eq_right evenZ]
      exact halt r z q (odd_exec _ _ _ P d u evenZ)

end Round
end BitTape.Rational
#print axioms BitTape.Rational.Round.exec
