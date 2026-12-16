module

public import BitTapeRationalRun
public import BitTapePickPayload

@[expose] public section

/-! Iterate over a list framed by true cons tags and a false nil tag.
The head controller consumes exactly one tag before each test. -/
namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}


namespace Each
variable {I : Type} [DecidableEq I]
abbrev Q (q : Type) := Option (Option q)
def start {q : Type} : Q q := none
def done {q : Type} : Q q := some none
def work {q : Type} (v : q) : Q q := some (some v)

def route (P : Block I) (v : P.PC) : Option (Q P.PC) :=
  if v=P.done then some start else none

def rule (P : Block I) (i : I) : Rule (I ⊕ P.Aux) Cell (Q P.PC)
  | none,h =>
    (if h (.inl i)=some (.bit true) then work P.start else done,
      fun | .inl j=>if j=i then .pop else .stay | .inr _=>.stay)
  | some none,_ => (done,fun _=>.stay)
  | some (some v),h => Validate.phase P.rule work (route P) v h

def block (P : Block I) (i : I) : Block I where
  Aux := P.Aux
  PC := Q P.PC
  rule := rule P i
  start := start
  done := done
  stopped _ := rfl

open Block (fill)
variable {x y z t : Store I Cell} {P : Block I} {i : I} {a b : ℕ}

theorem take (P : Block I) (i : I) (c : Bool)
    (src : x i = .bit c :: y i) (other : ∀ j,j≠i → x j=y j) :
    Runs (rule P i) start (fill P.Aux x) (if c then work P.start else done) (fill P.Aux y) 1 := by
  apply Runs.one
  · cases c <;> simp [rule,start,peek,fill,src]
  · rintro (j|j)
    · by_cases e : j=i
      · subst j; simp [start,rule,fill,Cmd.act,src]
      · simp [start,rule,fill,Cmd.act,e,other j e]
    · rfl

theorem stop (src : x i = .bit false :: y i) (other : ∀ j,j≠i → x j=y j) :
    (block P i).Exec x y 1 := take P i false src other

theorem next (src : x i = .bit true :: y i) (other : ∀ j,j≠i → x j=y j)
    (h : P.Exec y z a) (g : (block P i).Exec z t b) : (block P i).Exec x t (a+2+b) := by
  have atQ q v : rule P i (work q) v = Validate.phase P.rule work (route P) q v := rfl
  have stops q e : route P q = some e → Stopped P.rule q := by
    by_cases he : q=P.done
    · subst q; exact fun _=>P.stopped
    · simp [route,he]
  have go := take P i true src other
  have hq := Validate.lift_run atQ stops h
  have back := Validate.jump atQ (q:=P.done) (next:=start) (by simp [route]) (fill P.Aux z)
  exact (((go.trans hq).trans back).trans g).mono (by omega)
end Each

def stream {X : Type} (c : Code X) (x : X) := bits (c.put x)

theorem pair_eq {X Y : Type} (c : Code X) (d : Code Y) (x : X) (y : Y) :
    stream (together c d) (x,y) = stream c x ++ stream d y := by
  simp [stream,bits,together]

theorem cons_eq {X : Type} (c : Code X) (x : X) (xs : List X) :
    stream (many c) (x::xs) = .bit true::(stream c x ++ stream (many c) xs) := by
  simp [stream,bits,many,seq]

theorem nat_eq (j : ℕ) : stream nat j = bits (label (low j j.size)) := by
  have eq (l : List Bool) : seq item l = label l := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [seq,ih];rfl
  exact congrArg bits (eq _)

end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Each.next
