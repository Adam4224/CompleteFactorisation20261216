module

public import BitYBackendRate

@[expose] public section

/-! Rectangular multiplication in the order. Multiplying a long
accumulator by a fresh factor uses one power of its width. -/
namespace BitYBackend
open Filter
open LiteralPublicOrder (Word)
open BitArchiveProductCost (mass)
open BitPublicOrderClock (multiplyTicks)
open BitPublicProductsPrice (productPrice productWidth atomPrice)
open BitPublicSeedPrice (shiftWidth)
open BitPublicRootPrice (derivativeWidth)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

abbrev Words (X : ℕ→Type) := ∀ N,X N→Word

structure Room {X : ℕ→Type} (A : Cost X) (low : Words X) : Prop where
  addr : Rate 0 A
  len : Rate 0 (fun N x=>(low N x).length)
  height : Rate 0 (fun N x=>(mass (low N x)).size)

namespace Rate
variable {X : ℕ→Type} {f : Cost X}

theorem one_left (hf : Rate 0 (fun N x=>(f N x).size)) : Rate 0 (fun N x=>(1+f N x).size) :=
  (((c 1).size.add hf).add (c 1)).mono (Eventually.of_forall fun _ _=>BitYSparse.add_size _ _)

theorem one_right (hf : Rate 0 (fun N x=>(f N x).size)) : Rate 0 (fun N x=>(f N x+1).size) :=
  ((hf.add (c 1).size).add (c 1)).mono (Eventually.of_forall fun _ _=>BitYSparse.add_size _ _)
end Rate

namespace Room
variable {X : ℕ→Type} {A : Cost X} {low : Words X}
  (r : Room A low) {a b : ℝ} {u w : Cost X}
include r

theorem shift : Rate 0 (fun N x=>shiftWidth (low N x)) :=
  (((Rate.c 2).left r.len).left r.height.one_left).add (Rate.c 1)

theorem derivative : Rate 0 (fun N x=>derivativeWidth (low N x)) :=
  ((Rate.c 2).left r.len.size).add r.height.one_right

theorem multiply (hu : Rate a u) (hw : Rate b w) :
    Rate (a+b) (fun N x=>let q:=low N x
      multiplyTicks (A N x) q.length (mass q).size (u N x) (w N x) (1+mass q).size) := by
  have c := Rate.c (X:=X)
  have h := r.addr.add (c 1)
  have ticks := (((c 96).left h).left (hu.add ((c 2).widen hu.sign))).mul
    (hw.add ((c 2).widen hw.sign))
  have padded := ((hu.widen (le_add_of_nonneg_right hw.sign)).add
    (hw.widen (le_add_of_nonneg_left hu.sign))).add
      ((((c 2).left r.len).left r.height.one_left).widen ticks.sign)
  have horner := ((((c 128).left h).left (r.len.add (c 2))).left (r.height.add (c 2))).left
    (padded.add ((c 2).widen ticks.sign))
  exact (((r.len.add (c 1)).pow 2).left ticks).add ((((c 2).left r.len).add (c 1)).left horner)

theorem square (hu : Rate a u) :
    Rate (2*a) (fun N x=>let q:=low N x
      multiplyTicks (A N x) q.length (mass q).size (u N x) (u N x) (1+mass q).size) :=
  (r.multiply hu hu).widen (two_mul _).symm.le

theorem width (hu : Rate a u) (hw : Rate 0 w) :
    Rate a (fun N x=>productWidth (low N x) (u N x) (w N x)) := by
  have c := Rate.c (X:=X)
  have d := (((c 3).left hw).add (c 1)).add (((c 2).left r.len).left r.height.one_left)
  exact (hu.right d).add ((c 1).widen hu.sign)

theorem product (hu : Rate a u) (hw : Rate 0 w) :
    Rate (2*a) (fun N x=>productPrice (A N x) (low N x) (u N x) (w N x)) := by
  have c := Rate.c (X:=X)
  have accum := r.width hu hw
  have fresh := ((c 3).left hw).add (c 2)
  have op := (r.multiply accum fresh).widen (add_zero _).le
  exact (hu.add ((c 1).widen hu.sign)).times (op.add ((r.addr.add (c 1)).widen hu.sign))

theorem atom (hw : Rate 0 w) : Rate 0 (fun N x=>atomPrice (A N x) (w N x)) := by
  have c := Rate.c (X:=X)
  have h := (c 16).left (r.addr.add (c 1))
  have v := hw.add (c 2)
  exact (((c 3).left ((h.left v).left (((c 2).left hw).add (c 3)))).add
    (h.left (v.pow 2))).add (h.left v)

theorem product_run (xs : ∀ N,X N→List Word)
    (count : Rate a (fun N x=>(xs N x).length)) (hw : Rate 0 w)
    (valid : ∀ᶠ N : ℕ in atTop,∀ x : X N,0<(low N x).length ∧
      ∀ y∈xs N x,BitPublicLiftPrice.WordBound (low N x).length (3*w N x+1) y) :
    Rate (2*a) (fun N x=>(BitPublicOrderClock.productRun (A N x) (low N x)
      (xs N x) (LiteralPublicOrder.initial (low N x).length 1)).2) := by
  refine (r.product count hw).mono ?_
  filter_upwards [valid] with N h
  exact fun x=>(BitPublicProductsPrice.rectangular _ _ (h x).1 _ _ (h x).2).2

end Room
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Room.product_run
