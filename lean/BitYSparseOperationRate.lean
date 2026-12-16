module

public import BitYSparseKrylov
public import BitYBackendRate

@[expose] public section

/-! The counted programs meet the sparse asymptotic exponent. Matrix
dimensions and incidence counts cost one copy of the base exponent.
Counter bit lengths and the field arithmetic have rate zero. -/
namespace BitYSparseCode
open BitYBackend
open BitSparsePaidKrylov (dotBudget combineBudget step)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {X : ℕ→Type} {a b : ℝ} {m c w S L n B : Cost X}


theorem tick_rate (h : Rate b B) : Rate 0 (fun N x=>tick (B N x)) :=
  (Rate.c 256).left (h.size.add (Rate.c 1))

theorem tab_rate (hm : Rate a m) (h : Rate b B) :
    Rate a (fun N x=>tabCost (m N x) (B N x)) := by
  let K := Rate.c (X:=X)
  have first := hm.right (((K 15).left hm.size).add (K 40))
  have next := hm.right (((K 94).left h.size).add (K 320))
  have last := hm.right (((K 56).left hm.size).add (K 64))
  exact ((first.add next).add last).add ((K 80).widen hm.sign)

theorem pack_rate (hw : Rate 0 w) : Rate 0 (fun N x=>packCost (w N x)) := by
  let K := Rate.c (X:=X)
  have first := hw.right (((K 44).left hw.size).add (K 67))
  have next := hw.right (((K 71).left hw.size).add (K 104))
  exact (first.add next).add (K 50)

theorem scalar_rate (hw : Rate 0 w) : Rate 0 (fun N x=>50*(w N x+1)^2) :=
  (Rate.c 50).left ((hw.add (Rate.c 1)).pow 2)

theorem product_rate (hw : Rate 0 w) : Rate 0 (fun N x=>productCost (w N x)) := by
  let K := Rate.c (X:=X)
  have first := hw.right (((K 22).left hw.size).add (K 30))
  have next := hw.right (((K 15).left hw.size).add (K 40))
  have unpack := (first.add next).add (K 32)
  have h := scalar_rate hw
  have t := tick_rate h
  have reduce := (h.add (K 1)).right ((K 48).left t)
  have steps := (h.add (K 1)).right ((K 3).left t)
  have gather := ((hw.right (steps.add (K 24))).add (tab_rate hw h)).add (K 6)
  exact ((((K 2).left unpack).add reduce).add gather).add ((K 5).left t)

theorem matrix_rate (hm : Rate a m) (hn : Rate a n) (hw : Rate 0 w) (hs : Rate a S) :
    Rate a (fun N x=>matrixCost (m N x) (n N x) (w N x) (S N x)) := by
  let K := Rate.c (X:=X)
  have w' := hw.add (K 1)
  have h := ((hs.right (((K 8).left w').add (K 3))).add (hm.right w')).add ((K 4).left hm)
  have row := ((((pack_rate hw).add ((K 22).left hn.size)).add ((K 15).left hw.size))).add
    ((K 1024).left (h.size.add (K 1)))
  have idx := hm.right (((K 22).left hm.size).add (K 64))
  exact (((K 10).widen hm.sign).add (((hs.add hm).right row).add idx)).add (tab_rate hm h)

theorem diag_rate (hm : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x=>diagCost (m N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have h := (hm.right ((scalar_rate hw).add (K 2))).add ((K 4).left hm)
  have digit := ((((K 44).left hm.size).add (product_rate hw)).add (tick_rate h)).add (K 112)
  exact ((hm.right digit).add (tab_rate hm h)).add ((K 10).widen hm.sign)

theorem advance_budget (hm : Rate a m) (hc : Rate a c) (hw : Rate 0 w) (hs : Rate a S) :
    Rate a (fun N x=>advBound (m N x) (c N x) (w N x) (S N x)) := by
  let K := Rate.c (X:=X)
  have w' := hw.add (K 1)
  have h := (((w'.add (K 4)).add (scalar_rate hw)).add (K 2)).add (K 4)
  exact (hs.right (((K 8).left w').add (K 3))).add ((hm.add hc).right h)

theorem advance_rate (hm : Rate a m) (hc : Rate a c) (hw : Rate 0 w)
    (hs : Rate a S) (hl : Rate a L) :
    Rate a (fun N x=>advCost (m N x) (c N x) (w N x) (S N x) (L N x)) := by
  have p := (matrix_rate hc hm hw hl).add (diag_rate hc hw)
  have q := (p.add (matrix_rate hm hc hw hs)).add (diag_rate hm hw)
  have t := tick_rate (advance_budget hm hc hw (hs.add hl))
  exact (q.add (((Rate.c 3).left t).widen hm.sign)).add ((Rate.c 240).widen hm.sign)

theorem dot_budget (hm : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x=>dotBudget (m N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have w' := hw.add (K 1)
  have h := ((scalar_rate hw).add ((K 8).left w')).add (K 6)
  exact (hm.right h).add (w'.widen hm.sign)

theorem combine_budget (hm : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x=>combineBudget (m N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have h := (scalar_rate hw).add (((K 8).left (hw.add (K 1))).add (K 3))
  exact (hm.right h).add ((K 4).left hm)

theorem step_rate (hm : Rate a m) (hc : Rate a c) (hs : Rate a S) (hw : Rate 0 w) :
    Rate a (fun N x=>step (m N x) (c N x) (S N x) (w N x)) :=
  (((advance_budget hm hc hw hs).add (dot_budget hm hw)).add (combine_budget hm hw)).add
    ((Rate.c 8).widen hm.sign)

theorem dot_step (hm : Rate a m) (hw : Rate 0 w) (h : Rate b B) :
    Rate 0 (fun N x=>dotStep (m N x) (w N x) (B N x)) :=
  (((((Rate.c 44).left hm.size).add (product_rate hw)).add (pack_rate hw)).add
    ((Rate.c 7).left (tick_rate h))).add (Rate.c 180)

theorem dot_rate (hm : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x=>dotCost (m N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have fin := ((hm.right (K 2)).add (hm.right (((K 15).left hm.size).add (K 40)))).add
    ((K 23).widen hm.sign)
  have h := (hm.add ((K 1).widen hm.sign)).right (dot_step hm hw (dot_budget hm hw))
  exact (h.add fin).add ((K 6).widen hm.sign)

theorem combine_rate (hm : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x=>combineCost (m N x) (w N x)) := by
  have h := combine_budget hm hw
  exact ((hm.right (dot_step hm hw h)).add (tab_rate hm h)).add ((Rate.c 12).widen hm.sign)

theorem observation_rate (hm : Rate a m) (hc : Rate a c) (hw : Rate 0 w)
    (hs : Rate a S) (hl : Rate a L) (hn : Rate a n) :
    Rate (2*a) (fun N x=>observation (m N x) (c N x) (w N x) (S N x) (L N x) (n N x)) := by
  let K := Rate.c (X:=X)
  have one := (K 1).widen hn.sign
  have h := hn.double.add ((hn.times (step_rate hm hc (hs.add hl) hw)).add one.double)
  have u := (advance_rate hm hc hw hs hl).add (dot_rate hm hw)
  have v := (u.add (((K 4).left (tick_rate h)).widen hm.sign)).add ((K 136).widen hm.sign)
  exact ((hn.add one).times v).add ((K 200).widen hn.double.sign)

theorem playback_rate (hm : Rate a m) (hc : Rate a c) (hw : Rate 0 w)
    (hs : Rate a S) (hl : Rate a L) (hn : Rate a n) :
    Rate (2*a) (fun N x=>playback (m N x) (c N x) (w N x) (S N x) (L N x) (n N x)) := by
  let K := Rate.c (X:=X)
  have z := (hm.right (hw.add (K 1))).add ((K 4).left hm)
  have h := (hn.times (step_rate hm hc (hs.add hl) hw)).add z.double
  have u := (advance_rate hm hc hw hs hl).add (combine_rate hm hw)
  have v := (u.add (((K 3).left (tick_rate h)).widen hm.sign)).add ((K 144).widen hm.sign)
  have r := hm.right (((pack_rate hw).add (tick_rate h)).add (K 20))
  have q := (r.add (tab_rate hm h)).add ((K 16).widen hm.sign)
  exact ((hn.times v).add q.double).add ((K 200).widen hn.double.sign)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.playback_rate
