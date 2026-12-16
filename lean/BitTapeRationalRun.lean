module

public import BitTapeRationalController
public import BitTapeModSigned
public import BitYBackendRational

@[expose] public section

/-! Install the unit-inverse block. The fit and fee theorems
specialize to all reached calls, with arbitrary sparse answers. -/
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

open BitYBackend (Call Cost Rate)
open LateAuxiliarySchedule (base)
open BitPublicBackendClock (rationalRun keyWidths)
open BitPublicRationalReserve (exponentMass)
open Filter

def program := controller Mod.Signed.inverse
def fee (w d n l : ℕ) := cost w d n (Mod.Inv.price n) l

theorem exec (big : 1<N) (A : ℕ) (r : RationalKey → ZMod N) (h : Fit w d xs) :
    program.Exec (ready N (source r w d xs)) (result (rationalRun A r xs).1)
      (fee w d N.size xs.length) :=
  controller_exec big (Mod.Signed.inverts big) A r h

theorem paid (big : 1<N) (A : ℕ) (r : RationalKey → ZMod N) (h : Fit w d xs) :
    program.Paid (ready N (source r w d xs)) (result (rationalRun A r xs).1)
      (2*fee w d N.size xs.length) :=
  (exec big A r h).paid

theorem rate {X : ℕ→Type} {a : ℝ} {w d l : Cost X} (hw : Rate 0 w) (hd : Rate 0 d)
    (hl : Rate a l) : Rate a (fun N x=>fee (w N x) (d N x) N.size (l N x)) := by
  have c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have p := b.add (c 1)
  have inv : Rate 0 (fun N (_ : X N) => Mod.Inv.price N.size) := by
    refine ((c 512).left (p.pow 3)).mono (Eventually.of_forall ?_)
    intro N _
    have := Mod.Inv.price_le N.size
    omega
  have sz := (hw.add ((((c 2).left p).add (c 1)).add hd)).add (c 3)
  have one := (c 1).widen hl.sign
  have vol := hl.right sz
  have rad := ((c 10).left (hw.add (c 1))).left (vol.add one)
  have tally := (((c 6).left vol).add ((c 5).left hl)).add ((c 2).widen hl.sign)
  have sort := (rad.add one).add tally
  have sign := ((inv.add ((c 5).left b)).add (c 14)).add (((c 144).left (hd.add (c 1))).left (p.pow 2))
  have guard := ((((c 192).left (p.pow 3)).add ((c 8).left b))).add (c 13)
  have visit := ((((guard.add sign).add ((c 2).left b)).add hd).add (c 35))
  have read := (((hw.add ((c 2).left b)).add (c 5)).add (((c 2).left hd).add (c 2)))
  have chunk := ((((read.add (c 1)).add visit).add (c 2)).add sz)
  have init := (((c 2).left b).add (c 2)).widen hl.sign
  exact (((sort.add one).add init).add one).add ((hl.right chunk).add one)

noncomputable section
variable {k : ℕ}

theorem signs (x : Call k N) : ∀ a∈x.signed,Proper a := by
  intro e he
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp he
  exact entries _ _ e h

def budget (x : Call k N) :=
  fee (keyWidths x.signed) (exponentMass x.signed).size N.size x.signed.length

def archive (x : Call k N) :=
  source x.F.keyResidue (keyWidths x.signed) (exponentMass x.signed).size x.signed

theorem physical (big : 1<N) (A : ℕ) (x : Call k N) :
    program.Paid (ready N (archive x)) (result (rationalRun A x.F.keyResidue x.signed).1) (2*budget x) :=
  paid big A x.F.keyResidue (fit (signs x))

theorem movement (late : 15≤k) : Rate (base k) (fun N (x : Call k N)=>2*budget x) :=
  (Rate.c 2).left (rate (Call.key_rate late) (Call.exp_rate late) (Call.signed_rate late))

end
end BitTape.Rational
#print axioms BitTape.Rational.physical
#print axioms BitTape.Rational.movement
