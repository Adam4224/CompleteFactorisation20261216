module

public import BitYBackendKeys
public import BitYBackendItinerary

@[expose] public section

/-! Key and exponent widths in the sorted rational stream and cost
of exact replay on the actual selected rows. -/
namespace BitYBackend
open Filter
open LateAuxiliarySchedule (base)
open LiteralPublicRational (Entry)
open BitPublicBackendClock (keyWidths)
open BitPublicRationalReserve (exponentMass ceiling)
open BitPublicModularClock (unitTicks)
open BitPublicRationalPrice (entryPrice)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

theorem mass_width (xs : List Entry) (w : ℕ) (h : ∀ z∈xs,z.2.natAbs.size≤w) :
    (exponentMass xs).size≤xs.length.size+(w+1) := by
  have mass : exponentMass xs≤xs.length*2^w :=
    BitFlagLists.sum_bound xs (f:=fun z=>z.2.natAbs) fun z hz=>(Nat.size_le.mp (h z hz)).le
  have up := (Nat.size_le_size mass).trans (BitYSparse.mul_size _ _)
  rwa [Nat.size_pow] at up

namespace Call
variable {k : ℕ} (late : 15≤k)
include late

theorem signed_rate : Rate (base k) (fun N (x : Call k N)=>x.signed.length) := by
  have w := Rate.small (X:=Call k) (rat_small k)
  refine ((ids_rate late).right (w.left (w.left (w.add (Rate.c 2))))).mono ?_
  filter_upwards [local_entries late] with N h
  intro x
  exact flat_bound _ _ _ fun i _=>(h x i).1

theorem signs : ∀ᶠ N : ℕ in atTop,∀ x : Call k N,
    keyWidths x.signed≤2*ratWidth k N ∧
    (exponentMass x.signed).size≤x.signed.length.size+(ratWidth k N+ratWidth k N+1) := by
  filter_upwards [local_entries late] with N h
  intro x
  have each (z : Entry) (hz : z∈x.signed) : (LiteralPublicRational.code z.1).size≤2*ratWidth k N ∧
      z.2.natAbs.size≤ratWidth k N+ratWidth k N := by
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp hz
    exact (h x i).2 z e
  exact ⟨key_limit _ _ (by unfold ratWidth; omega) (fun z hz=>(each z hz).1),
    mass_width _ _ (fun z hz=>(each z hz).2)⟩

theorem key_rate : Rate 0 (fun N (x : Call k N)=>keyWidths x.signed) :=
  ((Rate.c 2).left (Rate.small (rat_small k))).mono ((signs late).mono fun _ h x=>(h x).1)

theorem exp_rate : Rate 0 (fun N (x : Call k N)=>(exponentMass x.signed).size) := by
  have w := Rate.small (X:=Call k) (rat_small k)
  exact ((signed_rate late).size.add ((w.add w).add (Rate.c 1))).mono
    ((signs late).mono fun _ h x=>(h x).2)

omit late in
theorem unit : Rate 0 (fun N (_ : Call k N)=>unitTicks 0 N) := by
  have c := Rate.c (X:=Call k)
  exact ((c 32).left (c (0+1))).left ((Rate.bits.add (c 1)).pow 2)

theorem replay : Rate 0 (fun N (x : Call k N)=>entryPrice 0 N (exponentMass x.signed).size) := by
  have c := Rate.c (X:=Call k)
  have w := (exp_rate late).add (c 2)
  have b := Rate.bits (X:=Call k)
  have u := unit (k:=k)
  have t := (c 2).left b
  have guard := (t.add (c 5)).left u
  have inv := (t.add (c 3)).left (((c 64).left (c (0+1))).left ((b.add (c 1)).pow 4))
  have power := inv.add ((((c 3).left w).add (c 1)).left u)
  exact (((((c 32).left (c (0+1))).left (w.pow 2)).add guard).add power).add u

theorem rational : Rate (base k) (fun N (x : Call k N)=>ceiling 0 N x.signed) := by
  have c := Rate.c (X:=Call k)
  have len := signed_rate late
  have t := c (0+1)
  have tick := t.widen len.sign
  have K := key_rate late
  have w := exp_rate late
  have keys := ((c 64).left t).left ((((c 2).left K).add (c 1)).pow 2)
  have vals := ((c 16).left t).left (((c 2).left w).add (c 3))
  have merge := (t.add keys).add vals
  have bill := ((c 512).left t).left (len.add ((c 1).widen len.sign))
  have sort := (bill.right (len.size.add (c 1))).right ((K.add (c 1)).pow 2)
  exact ((tick.add (len.right (replay late))).add (tick.add (len.right merge))).add sort

theorem public_price : Rate (2*base k) (fun N (x : Call k N)=>
    BitPublicBackendReserve.publicBudget 0 x.archive x.F x.ids) := by
  have c := Rate.c (X:=Call k)
  have h := (c 64).left (c (0+1))
  have len := signed_rate late
  have one := (c 1).widen len.sign
  have ids := (ids_rate late).add one
  have visits := (rows_rate late).add one
  have lookup := (h.left ids).times visits
  have words := (h.left (len.add one)).right (((key_rate late).add (c 1)).pow 2)
  exact ((rational late).double.add (itinerary_rate late)).add (lookup.add words.double)

theorem public_run : Rate (2*base k) (fun N (x : Call k N)=>
    (BitPublicBackendClock.runRows 0 x.archive x.F x.ids).2) := by
  refine (public_price late).mono (Eventually.of_forall ?_)
  intro N x
  let _ := x.nz
  exact BitPublicBackendReserve.public_ceiling _ _ _ _

end Call
end BitYBackend
set_option linter.hashCommand false in
#print axioms BitYBackend.Call.public_run
