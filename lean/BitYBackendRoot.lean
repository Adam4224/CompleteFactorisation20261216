module

public import BitYBackendLift

@[expose] public section

/-! Full root search and evaluation prices on one field, including
all failed seed trials. -/
namespace BitYBackend.Room
open Filter
open BitArchiveProductCost (mass)
open BitPublicFieldReserve
open BitPublicFieldPrice (evaluationPrice derivativePrice)
open BitPublicModularClock (unitTicks)
open BitPublicLiftClock (recoverRun)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {X : ℕ→Type} {A : Cost X} {low : Words X}
  (r : Room A low) {a : ℝ} {u v d : Cost X}
include r

theorem bound_height (hu : Rate a u) : Rate a (fun N x=>heightLimit (low N x) (u N x)) := by
  have h := r.height.one_left
  have s := r.len.left (h.add h.one_left)
  exact (((r.len.size.widen hu.sign).add hu).add (s.widen hu.sign)).add ((Rate.c 6).widen hu.sign)

theorem bound_seed (hu : Rate a u) : Rate a (fun N x=>seedLimit (low N x) (u N x)) := by
  have two := Rate.c (X:=X) 2
  have t := ((two.left r.derivative).add (two.left r.shift)).widen hu.sign
  exact (two.widen hu.sign).max ((r.len.size.widen hu.sign).max (t.add hu))

theorem bound_lift (hu : Rate a u) : Rate a (fun N x=>liftLimit (low N x) (u N x)) := by
  have two := Rate.c (X:=X) 2
  exact (((r.len.size.widen hu.sign).add (two.left (r.bound_height hu))).add
    (two.widen hu.sign)).max (((two.left (r.bound_seed hu)).add (r.shift.widen hu.sign)).add
    (two.widen hu.sign))

theorem derivative_price : Rate 0 (fun N x=>derivativePrice (A N x) (low N x)) := by
  have c := Rate.c (X:=X)
  exact ((((c 32).left (r.addr.add (c 1))).left ((r.len.add (c 1)).pow 2)).left
    (r.height.add (c 1))).left (r.len.size.add (c 1))

theorem target (hu : Rate a u) :
    Rate a (fun N x=>targetCeiling (A N x) (low N x) (u N x)) := by
  have l := r.derivative
  have t := ((Rate.c 2).left l).add r.shift
  have p := (r.multiply (l.widen hu.sign) l).widen (add_zero _).le
  exact (p.add ((r.multiply t hu).widen (zero_add _).le)).add (r.derivative_price.widen hu.sign)

theorem root (hu : Rate a u) (search : Rate 0 (fun N x=>2^(low N x).length)) :
    Rate (2*a) (fun N x=>rootCeiling (A N x) (low N x) (u N x)) := by
  have c := Rate.c (X:=X)
  have h := r.addr.add (c 1)
  have d1 := r.len.add (c 1)
  have H := r.bound_height hu
  have S := r.seed (r.bound_seed hu) (r.bound_lift hu) H.size
  have P := ((c 32).left h).left (d1.pow 2)
  have scan := ((search.add (c 1)).pow 3).left (S.add (P.widen S.sign))
  have bound := (((c 128).left h).left (d1.pow 3)).left (H.add ((c 1).widen hu.sign)).square
  exact ((r.target hu).double.add scan).add bound

theorem recover_run (p : Words X) (hu : Rate a u)
    (search : Rate 0 (fun N x=>2^(low N x).length))
    (fit : ∀ᶠ N : ℕ in atTop,∀ x : X N,0<(low N x).length ∧ (p N x).length≤(low N x).length ∧
      (mass (p N x)).size≤u N x) :
    Rate (2*a) (fun N x=>(recoverRun (A N x) (low N x) (p N x)).2) := by
  refine (r.root hu search).mono ?_
  filter_upwards [fit] with N h
  exact fun x=>(BitPublicRootPrice.recover_bound _ _ _ (h x).1 (h x).2.1).trans
    (root_ceiling _ _ _ _ (h x).2.2)

theorem unit : Rate 0 (fun N x=>unitTicks (A N x) N) :=
  ((Rate.c 32).left (r.addr.add (Rate.c 1))).left ((Rate.bits.add (Rate.c 1)).pow 2)

theorem evaluate (hd : Rate 0 d) (hu : Rate a u) :
    Rate (2*a) (fun N x=>evaluationPrice (A N x) N (d N x) (u N x)) := by
  have c := Rate.c (X:=X)
  have h := r.addr.add (c 1)
  have w := (hu.add (Rate.bits.widen hu.sign)).add ((c 3).widen hu.sign)
  exact (h.widen hu.double.sign).add (hd.left ((((c 16).left h).left w.square).add
    (r.unit.widen hu.double.sign)))

theorem answer (hu : Rate a u) (hv : Rate a v) (search : Rate 0 (fun N x=>2^(low N x).length)) :
    Rate (2*a) (fun N x=>answerCeiling (A N x) N (low N x) (u N x) (v N x)) := by
  have c := Rate.c (X:=X)
  have h := r.addr.add (c 1)
  have sz := Rate.bits (X:=X)
  have two := (c 2).left sz
  have guard := (c 2).left ((two.add (c 5)).left r.unit)
  have inv := (c 2).left ((two.add (c 3)).left (((c 64).left h).left ((sz.add (c 1)).pow 4)))
  have p := (r.root hu search).add (r.evaluate r.len (branch_width (r.bound_lift hu)))
  have q := (p.add (inv.widen p.sign)).add (((c 2).left r.unit).widen p.sign)
  have s := (r.evaluate r.len (r.derivative.widen hu.sign)).add (r.evaluate r.len hv)
  have t := (s.add ((guard.widen p.sign).add q)).add (r.derivative_price.widen p.sign)
  have z := r.evaluate (r.len.add (c 1)) (r.height.one_right.widen hu.sign)
  exact ((z.add t).add (((r.len.add (c 1)).left h).widen p.sign)).add (r.unit.widen p.sign)

end BitYBackend.Room
set_option linter.hashCommand false in
#print axioms BitYBackend.Room.recover_run
set_option linter.hashCommand false in
#print axioms BitYBackend.Room.answer
