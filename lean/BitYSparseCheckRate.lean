module

public import BitYSparseOperationRate
public import BitYSparseCheck

@[expose] public section

/-! The marked validation stage has one copy of the support exponent.
The per-element work has rate zero, including the zero tests and binary
projections, and no list of support entries is traversed twice per row. -/
namespace BitYSparseCode
open BitYBackend
open BitSparsePaidKrylov (dotBudget combineBudget step)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {X : ℕ→Type} {a b : ℝ} {m c w S L n B : Cost X}


theorem unpack_rate (hw : Rate 0 w) : Rate 0 (fun N x=>unpackCost (w N x)) := by
  let K := Rate.c (X:=X)
  have first := hw.right (((K 22).left hw.size).add (K 30))
  have next := hw.right (((K 15).left hw.size).add (K 40))
  exact (first.add next).add (K 32)

theorem zero_rate (hw : Rate 0 w) : Rate 0 (fun N x=>zeroCost (w N x)) := by
  let K := Rate.c (X:=X)
  have h := (K 8).left (hw.add (K 1))
  have t := tick_rate h
  have steps := (h.add (K 1)).right ((K 3).left t)
  exact ((unpack_rate hw).add steps).add ((K 4).left t)

theorem fin_rate (hm : Rate a m) : Rate a (fun N x=>finCost (m N x)) := by
  let K := Rate.c (X:=X)
  exact ((hm.right (K 2)).add (hm.right (((K 15).left hm.size).add (K 40)))).add
    ((K 23).widen hm.sign)

theorem all_rate (hn : Rate a n) (hb : Rate b B) (hw : Rate 0 w) :
    Rate a (fun N x=>allCost (n N x) (B N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have step := (hw.add ((K 2).left (tick_rate hb))).add (K 72)
  have count := hn.add ((K 1).widen hn.sign)
  exact ((fin_rate hn).add (count.right step)).add ((K 4).widen hn.sign)

theorem field_rate (hc : Rate a c) (hw : Rate 0 w) :
    Rate a (fun N x=>fieldCost (c N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have cost := (((K 22).left hc.size).add (zero_rate hw)).add (K 36)
  have bound := (hc.right (((K 8).left (hw.add (K 1))).add (K 3))).add ((K 1).widen hc.sign)
  exact (all_rate hc bound cost).add ((K 8).widen hc.sign)

theorem binary_test_rate (hc : Rate a c) :
    Rate a (fun N x=>binTestCost (c N x)) := by
  let K := Rate.c (X:=X)
  have cost := ((K 22).left hc.size).add (K 37)
  have bound := (hc.right (K (2+3))).add ((K 1).widen hc.sign)
  exact (all_rate hc bound cost).add ((K 6).widen hc.sign)

theorem binary_rate (hc : Rate a c) (hm : Rate a m) (hs : Rate a S) :
    Rate a (fun N x=>binaryCost (c N x) (m N x) (S N x)) := by
  let K := Rate.c (X:=X)
  have h := ((hs.right (K 6)).add hc).add ((K 4).left hc)
  have step := (((K 22).left hm.size).add (tick_rate h)).add (K 96)
  have first := (hs.add hc).right step
  have other := hc.right (((K 22).left hc.size).add (K 40))
  exact ((first.add other).add (tab_rate hc h)).add ((K 8).widen hm.sign)

theorem project_rate (hm : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x=>projectCost (m N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have step := (((K 22).left hm.size).add ((K 22).left hw.size)).add (K 64)
  have h := (hm.right (K 3)).add ((K 4).left hm)
  exact ((hm.right step).add (tab_rate hm h)).add ((K 7).widen hm.sign)

theorem keyed_rate (hm : Rate a m) :
    Rate a (fun N x=>keyedCost (m N x)) := by
  let K := Rate.c (X:=X)
  have first := hm.right (((K 22).left hm.size).add (K 33))
  have next := hm.right (((K 15).left hm.size).add (K 40))
  exact (first.add next).add ((K 32).widen hm.sign)

theorem find_rate (hw : Rate 0 w) : Rate 0 (fun N x=>findCost (w N x)) := by
  let K := Rate.c (X:=X)
  have h := (hw.right (K (3+3))).add (K 1)
  have step := (((K 22).left hw.size).add ((K 2).left (tick_rate h))).add (K 72)
  exact ((fin_rate hw).add ((hw.add (K 1)).right step)).add (K 3)

theorem seek_rate (hm : Rate a m) (hc : Rate a c) (hs : Rate a S) (hw : Rate 0 w)
    (hb : Rate b B) :
    Rate a (fun N x=>seekCost (m N x) (c N x) (S N x) (w N x) (B N x)) := by
  let K := Rate.c (X:=X)
  have digit := ((K 22).left hm.size).widen hm.sign
  have group := (project_rate hm hw).add (binary_rate hc hm hs)
  have rows := ((group.add (binary_test_rate hc)).add digit).add (keyed_rate hm)
  have finish := (rows.add (((K 6).left (tick_rate hb)).widen hm.sign)).add ((K 240).widen hm.sign)
  have init := (((find_rate hw).widen hm.sign).add digit).add finish
  exact (init.add (((K 2).left (tick_rate hb)).widen hm.sign)).add ((K 96).widen hm.sign)

theorem check_budget (hm : Rate a m) (hc : Rate a c) (hs : Rate a S) (hw : Rate 0 w) :
    Rate a (fun N x=>BitSparsePaidCheck.Budget (m N x) (c N x) (S N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have plus := hw.add (K 1)
  have step := (K 8).left plus
  have fee := step.add (K 3)
  have mat := ((hs.right fee).add (hc.right plus)).add ((K 4).left hc)
  have first := (mat.add ((hc.right fee).add ((K 1).widen hm.sign))).add (step.widen hm.sign)
  have second := first.add (((hw.right (K (3+3))).add (K 1)).widen hm.sign)
  have third := second.add ((hm.right (K 3)).add ((K 4).left hm))
  have fourth := third.add (((hs.right (K 6)).add hc).add ((K 4).left hc))
  have fifth := fourth.add ((hc.right (K (2+3))).add ((K 1).widen hm.sign))
  exact (fifth.add ((K 6).left hm)).add ((K 32).widen hm.sign)

theorem check_rate (hm : Rate a m) (hc : Rate a c) (hs : Rate a S) (hw : Rate 0 w) :
    Rate a (fun N x=>checkCost (m N x) (c N x) (S N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have h := check_budget hm hc hs hw
  have first := ((matrix_rate hc hm hw hs).add (field_rate hc hw)).add ((zero_rate hw).widen hm.sign)
  have next := (first.add (((K 22).left hm.size).widen hm.sign)).add (seek_rate hm hc hs hw h)
  exact (next.add (((K 3).left (tick_rate h)).widen hm.sign)).add ((K 212).widen hm.sign)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.check_rate
