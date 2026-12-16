module

public import BitTapeRationalBuild

@[expose] public section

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


namespace Flip
def bank {X : Type} (a b : X) : Bool → X
  | false => a
  | true => b
def rule : Rule Bool Cell Bool
  | false,h =>
    match h false with
    | some c => (false,bank .pop (.push c))
    | none => (true,fun _=>.stay)
  | true,_ => (true,fun _=>.stay)

theorem stopped : Stopped rule true := fun _=>rfl
theorem run (x y : L) :
    Runs rule false (bank x y) true (bank [] (x.reverse++y)) (x.length+1) := by
  induction x generalizing y with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c x ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::y))).mono (by omega)
end Flip

namespace Engine
open MainInternalChildLoop (Outcome)
open Pick.Content (body)
open Pick (bodies)
open BitPublicBackendClock (rationalRun)

inductive Port where
  | bodies | width | modulus | sign | table | acc | fail | factor | src | dst
  deriving DecidableEq
instance : Fintype Port := ⟨{.bodies,.width,.modulus,.sign,.table,.acc,.fail,.factor,.src,.dst},
  by intro i;cases i <;> simp⟩

def bank (x w n a t z f g s d : L) : Store Port Cell
  | .bodies => x
  | .width => w
  | .modulus => n
  | .sign => a
  | .table => t
  | .acc => z
  | .fail => f
  | .factor => g
  | .src => s
  | .dst => d

def setup (F : Family N k) (B : ℕ) (x s d : L) :=
  bank x (zeros B) (num N.size N) (annotation F.keyResidue B .sign) (Slot.table F B) [] [] [] s d

def output (F : Family N k) (B : ℕ) (x : L) (v : Outcome N (ZMod N)) :=
  bank x (zeros B) (num N.size N) (annotation F.keyResidue B .sign) (Slot.table F B)
    (result v .acc) (result v .fail) (result v .factor) [] []

def buildLink : Link Build.Port Port where
  toSlot
    | .src => some .src
    | .dst => some .dst
    | .width => some .width
    | .modulus => some .modulus
    | .sign => some .sign
    | .table => some .table
    | _ => none
  fromSlot
    | .src => some .src
    | .dst => some .dst
    | .width => some .width
    | .modulus => some .modulus
    | .sign => some .sign
    | .table => some .table
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def ratLink : Link Rational.Port Port where
  toSlot
    | .src => some .src
    | .modulus => some .modulus
    | .acc => some .acc
    | .fail => some .fail
    | .factor => some .factor
  fromSlot
    | .src => some .src
    | .modulus => some .modulus
    | .acc => some .acc
    | .fail => some .fail
    | .factor => some .factor
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def flipLink : Link Bool Port where
  toSlot | false => some .dst | true => some .src
  fromSlot | .dst => some false | .src => some true | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def start : Block Port := Block.copy .bodies .src (by decide)
def build := buildLink.subcall Build.program
def flip := flipLink.call Flip.rule false true Flip.stopped
def runRat := ratLink.subcall Rational.program
def program := ((start.seq build).seq flip).seq runRat
def price (k B n len count l : ℕ) :=
  3*len+4+1+Build.price k B n count+1+(l*Group.size (B+B) (B+B) (n+1)+1)+1+
    Rational.fee (B+B) (B+B) n l

variable {raw : ℕ} (F : Family N k) (A : Archive raw k) (ids : List A.Row)

theorem push_length (B : ℕ) (xs : List Entry) :
    (push (tape F.keyResidue B xs) []).length=xs.length*Group.size (B+B) (B+B) (N.size+1) := by
  rw [push,List.append_nil,List.length_reverse,tape_eq]
  have h := Group.cells _ (extra_length F.keyResidue) 0 (B+B) (B+B) xs
  rw [Nat.add_zero] at h
  exact h

theorem exec (big : 1<N) (width : 0<B) (room : k<2^B)
    (fit : ∀ i∈ids,(body A i).length≤B)
    (ok : Fit (B+B) (B+B) (BitPublicBackendReserve.entries A ids)) (clock : ℕ) :
    let xs := BitPublicBackendReserve.entries A ids
    let x := bodies (body A) ids
    program.Exec (setup F B x [] []) (output F B x (rationalRun clock F.keyResidue xs).1)
      (price k B N.size x.length ids.length xs.length) := by
  intro xs x
  let t := push (tape F.keyResidue B xs) []
  let v := source F.keyResidue (B+B) (B+B) xs
  have c : start.Exec (setup F B x [] []) (setup F B x x []) (3*x.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have u : build.Exec (setup F B x x []) (setup F B x [] t) (Build.price k B N.size ids.length) :=
    buildLink.subrun (Build.exec F A (by omega) width room ids fit [])
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have back : flip.Exec (setup F B x [] t) (setup F B x v [])
      (xs.length*Group.size (B+B) (B+B) (N.size+1)+1) := by
    have h := Flip.run t []
    have e : t.reverse++[]=v := by simp [t,push,tape_eq,v]
    rw [e,show t.length=_ from push_length F B xs] at h
    exact flipLink.invoke Flip.stopped h
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have last : runRat.Exec (setup F B x v []) (output F B x (rationalRun clock F.keyResidue xs).1)
      (Rational.fee (B+B) (B+B) N.size xs.length) := by
    apply ratLink.subrun (Rational.exec big clock F.keyResidue ok)
    · intro i;cases i <;> rfl
    · change ∀ i, result (rationalRun clock F.keyResidue xs).1 i=_
      cases (rationalRun clock F.keyResidue xs).1 <;> intro i <;> cases i <;> rfl
    · intro i h;cases i <;> first | rfl | cases h
  exact ((c.seq u).seq back).seq last

end Engine
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Engine.exec
