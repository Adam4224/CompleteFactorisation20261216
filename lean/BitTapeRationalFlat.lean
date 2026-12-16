module

public import BitTapeRationalPrepareRate

@[expose] public section

/-! Rational side of the public reconstruction from the selected
record words, the proposal denominators, a zero-width template and
the modulus. The inputs survive for field-level processing. -/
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

namespace Flat
open BitYBackend (Call Rate)
open LateAuxiliarySchedule (base)
open MainInternalChildLoop (Outcome)
open Live (width words outcome Ready)
open Filter

inductive Port where
  | width | modulus | denoms | words | acc | fail | factor | temp | sign | table
  deriving DecidableEq
instance : Fintype Port := ⟨{.width,.modulus,.denoms,.words,.acc,.fail,.factor,.temp,.sign,.table},
  by intro i;cases i <;> simp⟩

def bank (F : Family N k) (B : ℕ) (x z f g r s t : L) : Store Port Cell
  | .width => zeros B
  | .modulus => num N.size N
  | .denoms => Prepare.source F
  | .words => x
  | .acc => z
  | .fail => f
  | .factor => g
  | .temp => r
  | .sign => s
  | .table => t

def initial (F : Family N k) (B : ℕ) (x : L) := bank F B x [] [] [] [] [] []
def middle (F : Family N k) (B : ℕ) (x z f g : L) :=
  bank F B x z f g [] (annotation F.keyResidue B .sign) (Slot.table F B)
def final (F : Family N k) (B : ℕ) (x : L) (v : Outcome N (ZMod N)) :=
  bank F B x (result v .acc) (result v .fail) (result v .factor) [] [] []

def setupLink : Link Prepare.Port Port where
  toSlot
    | .width => some .width
    | .modulus => some .modulus
    | .src => some .temp
    | .table => some .table
    | .sign => some .sign
    | _ => none
  fromSlot
    | .width => some .width
    | .modulus => some .modulus
    | .temp => some .src
    | .table => some .table
    | .sign => some .sign
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl
def mainLink : Link Engine.Port Port where
  toSlot
    | .bodies => some .words
    | .width => some .width
    | .modulus => some .modulus
    | .sign => some .sign
    | .table => some .table
    | .acc => some .acc
    | .fail => some .fail
    | .factor => some .factor
    | _ => none
  fromSlot
    | .words => some .bodies
    | .width => some .width
    | .modulus => some .modulus
    | .sign => some .sign
    | .table => some .table
    | .acc => some .acc
    | .fail => some .fail
    | .factor => some .factor
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def copy : Block Port := Block.copy .denoms .temp (by decide)
def prepare := copy.seq (setupLink.subcall Prepare.program)
def main := mainLink.subcall Engine.program
def cleanup : Block Port := (Block.clear .table).seq (Block.clear .sign)
def program := (prepare.seq main).seq cleanup

theorem cleanup_exec (F : Family N k) (B : ℕ) (x : L) (v : Outcome N (ZMod N)) :
    cleanup.Exec (middle F B x (result v .acc) (result v .fail) (result v .factor))
      (final F B x v) (Prepare.discard k B N.size) := by
  let z := result v .acc
  let f := result v .fail
  let g := result v .factor
  let s := annotation F.keyResidue B .sign
  let t := Slot.table F B
  have a : (Block.clear Port.table).Exec (middle F B x z f g) (bank F B x z f g [] s []) (t.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have b : (Block.clear Port.sign).Exec (bank F B x z f g [] s [])
      (final F B x v) (s.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have h := a.seq b
  rw [show t.length=_ from Slot.table_size F B,show s.length=_ from annotation_length _ _ _] at h
  exact h

noncomputable section
variable (x : Call k N)
def steps := Prepare.work N.size (width x) N.size + Live.price x+1+Prepare.discard N.size (width x) N.size

theorem prepare_exec (big : 1<N) (v : L) :
    prepare.Exec (initial x.F (width x) v) (middle x.F (width x) v [] [] [])
      (3*((N.size+1)*(2*width x+1))+4+1+Prepare.price N.size (width x) N.size) := by
  let q := Prepare.source x.F
  let m := bank x.F (width x) v [] [] [] q [] []
  have c : copy.Exec (initial x.F (width x) v) m (3*q.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have d : (setupLink.subcall Prepare.program).Exec m (middle x.F (width x) v [] [] [])
      (Prepare.price N.size (width x) N.size) :=
    setupLink.subrun (Prepare.for_call x big)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have l : q.length ≤ (N.size+1)*(2*width x+1) := Prepare.length x.F (Live.denominator_fit x)
  exact (c.seq d).mono (by omega)

theorem exec (big : 1<N) (good : Ready x) (ids : List x.archive.Row) (le : ids.length≤x.rows)
    (clock : ℕ) :
    let v := words x ids
    program.Exec (initial x.F (width x) v) (final x.F (width x) v (outcome x ids clock)) (steps x) := by
  intro v
  let y := outcome x ids clock
  have g : main.Exec (middle x.F (width x) v [] [] [])
      (middle x.F (width x) v (result y .acc) (result y .fail) (result y .factor)) (Live.price x) :=
    mainLink.subrun (Live.exec x ids big good le clock)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  exact ((prepare_exec x big v).seq g).seq (cleanup_exec x.F (width x) v y)

theorem rate (late : 15≤k) : Rate (base k) (fun N (x : Call k N)=>steps x) := by
  obtain ⟨p,q⟩ := Prepare.rates (Live.width_rate late)
  have h := Live.price_rate late
  exact (((p.widen h.sign).add h).add ((Rate.c 1).widen h.sign)).add (q.widen h.sign)

theorem physical (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ x : Call k N,∀ clock : ℕ,
    program.Paid (initial x.F (width x) (words x x.ids))
      (final x.F (width x) (words x x.ids) (outcome x x.ids clock)) (2*steps x) := by
  filter_upwards [Live.eventual late,eventually_gt_atTop 1] with N h big
  intro z clock
  exact (exec z big (h z) z.ids z.picked clock).paid

end
end Flat
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Flat.physical
#print axioms BitTape.Rational.Build.Flat.rate
