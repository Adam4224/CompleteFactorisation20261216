module

public import BitTapeRationalArchive

@[expose] public section

/-! Per-row polynomial overhead and the combined movement bound for
the actual decoding, sorting, grouping, arithmetic and cleanup. -/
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

open BitYBackend (Cost Rate)
variable {X : ℕ→Type} {a : ℝ} {b l m r : Cost X}

theorem row_rate (h : Rate 0 b) : Rate 0 (fun N x=>rowPrice N.size (b N x) N.size) := by
  have c := Rate.c (X:=X)
  have n := Rate.bits (X:=X)
  have n2 := (c 2).left n
  have w2 := (c 2).left h
  have w3 := (c 3).left h
  have w4 := (c 4).left h
  have rect : Rate 0 (fun N x=>Rect.price (b N x) (b N x)) :=
    (((h.left (w2.add (c 3))).add w2).add w4).add (c 6)
  have rem := ((h.left (n2.add (c 4))).add n2).add (c 4)
  have prime := ((((rect.add rect).add rem).add ((c 14).left h)).add (c 23))
  have emit := (w4.add ((c 3).left n)).add (c 7)
  have factor := ((((c 6).left h).add (c 9)).add prime).add emit
  have annot := ((h.add h).add n2).add (c 5)
  have labels := (((c 2).left annot).add w2).add (c 4)
  have marks := (labels.add (c 1)).add labels
  have atom := ((w4.add (c 5)).add marks).add (h.left (factor.add (c 2)))
  have record := (w4.add (c 7)).add (h.left (atom.add (c 2)))
  have slot := (n.add (c 1)).left ((w3.add ((c 3).left annot)).add (c 5))
  exact ((((w3.add (c 3)).add slot).add (h.left (record.add (c 2)))).add annot).add (c 7)

namespace Engine

theorem rate (width : Rate 0 b) (volume : Rate a l) (count : Rate a m) (signed : Rate a r) :
    Rate a (fun N x=>price N.size (b N x) N.size (l N x) (m N x) (r N x)) := by
  have c := Rate.c (X:=X)
  have n := Rate.bits (X:=X)
  have one := (c 1).widen volume.sign
  have w := width.add width
  have build := (count.right ((row_rate width).add (c 2))).add one
  have sz := (w.add ((((c 2).left (n.add (c 1))).add (c 1)).add w)).add (c 3)
  have copy := (((c 3).left volume).add ((c 4).widen volume.sign)).add one
  exact ((((copy.add build).add one).add ((signed.right sz).add one)).add one).add
    (Rational.rate w w signed)

theorem mono {i j h p q u k B n : ℕ} (a : i≤p) (c : j≤q) (e : h≤u) :
    price k B n i j h ≤ price k B n p q u := by
  unfold price Build.price Rational.fee cost Group.price Round.price
  gcongr

end Engine
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Engine.rate
