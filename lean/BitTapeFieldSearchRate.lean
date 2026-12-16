module

public import BitTapeFieldSearchPrepare
public import BitYSparseCoreRate

@[expose] public section

namespace BitTape.FieldSearch
open BitYBackend (Rate Cost)
open SparseSolverField (width)
open Filter
variable {X : ℕ → Type} {a : ℝ} {m : Cost X}

theorem counted_rate (h : Rate a m) :
    Rate (2*a) (fun N x => cost (width (m N x))) := by
  have hp : Rate (2*a) (fun N x=>2^width (m N x)) :=
    (((Rate.c 1).widen h.double.sign).add ((Rate.c 128).left h.square)).mono
      (Eventually.of_forall fun _ _=>BitYSparseSeed.candidates _)
  have w := BitYSparseCore.width_rate h
  have r : Rate 0 (fun N x=>room (width (m N x))) :=
    ((Rate.c 30).left (w.add (.c 2))).add ((w.add (.c 2)).pow (BitYSeed.exp step))
  have f := (r.add (.c 2)).pow (TreeIO.each code).choose
  have extra := ((Rate.c 5).left (w.add (.c 1))).add (.c 4)
  exact (((hp.right f).add ((Rate.c 1).widen hp.sign)).add ((Rate.c 1).widen hp.sign)).add
    (extra.widen hp.sign)

theorem unary_rate (h : Rate a m) : Rate a (fun N x => Compact.fee (m N x)) := by
  have one := (Rate.c (X:=X) 1).widen h.sign
  exact (((Rate.c 5).left (((h.size.widen h.sign).add h).add one)).add one).add
    ((h.size.add (.c 2)).widen h.sign)

theorem rate (h : Rate a m) : Rate (2*a) (fun N x => ticks (m N x)) := by
  have p : Rate 0 (fun N x=>price (m N x)) := by
    obtain ⟨e,u⟩ := price_small
    exact ((h.size.add (.c 2)).pow e).mono (Eventually.of_forall fun _ _=>u _)
  have w := BitYSparseCore.width_rate h
  have boot := ((((p.add (.c 1)).add (.c 1)).add (.c 1)).widen h.double.sign).add (counted_rate h)
  exact (boot.add ((Rate.c 1).widen h.double.sign)).add
    ((((unary_rate w).add (.c 1)).widen h.sign).add (unary_rate h)).double

end BitTape.FieldSearch
#print axioms BitTape.FieldSearch.rate
