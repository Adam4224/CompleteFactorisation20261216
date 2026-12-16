module

public import BitYSparseCheckRate
public import BitYSparseTrial

@[expose] public section

/-! Rate of the actual charged trial, including full quotient and
normalization paths. All coefficients depend only on the field width
and the bit lengths of the counters. -/
namespace BitYSparseCode
open BitYBackend
open BitSparsePaidKrylov (dotBudget combineBudget step)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {X : ℕ→Type} {a b : ℝ} {m c w S L n B : Cost X}


theorem inverse_rate (hw : Rate 0 w) : Rate 0 (fun N x=>inverseCost (w N x)) := by
  let K := Rate.c (X:=X)
  have h := (K 92).left ((hw.add (K 1)).pow 3)
  have t := tick_rate h
  have steps := (h.add (K 1)).right ((K 3).left t)
  have reduce := (h.add (K 1)).right ((K 48).left t)
  have pow := ((K 2).left reduce).add ((K 4).left t)
  have inv := ((steps.add reduce).add ((hw.add (K 1)).right pow)).add ((K 4).left t)
  have gather := ((hw.right (steps.add (K 24))).add (tab_rate hw h)).add (K 6)
  exact (((unpack_rate hw).add inv).add gather).add ((K 5).left t)

theorem unit_rate (hw : Rate 0 w) (h : Rate b B) :
    Rate 0 (fun N x=>unitTime (w N x) (B N x)) := by
  have first := ((tick_rate h).add (pack_rate hw)).add (product_rate hw)
  exact (Rate.c 4096).left (((first.add (inverse_rate hw)).add (zero_rate hw)).add (Rate.c 1))

theorem poly_unit_rate (hw : Rate 0 w) :
    Rate 0 (fun N x=>BitSparsePaidPoly.unit (w N x)) :=
  (Rate.c 128).left ((hw.add (Rate.c 1)).pow 3)

theorem recovery_budget (hm : Rate a m) (hw : Rate 0 w) :
    Rate (2*a) (fun N x=>recoveryQuote (m N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have one := (K 1).widen hm.sign
  have first := ((K 8).left hm).add ((K 6).widen hm.sign)
  have count := (((K 2).left hm).add one).add one
  exact first.times ((K 100).left (count.right (poly_unit_rate hw)))

theorem recovery_rate (hm : Rate a m) (hw : Rate 0 w) :
    Rate (2*a) (fun N x=>recoveryCost (m N x) (w N x)) := by
  have quote := recovery_budget hm hw
  exact quote.right (unit_rate hw quote)

theorem trial_budget (hm : Rate a m) (hc : Rate a c) (hs : Rate a S) (hw : Rate 0 w) :
    Rate (2*a) (fun N x=>BitSparsePaidTrial.budget (m N x) (c N x) (S N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have st := step_rate hm hc hs hw
  have n := (K 2).left hm
  have obs := (n.times st).add ((K 1).widen hm.double.sign)
  have trim := ((K 2).left (n.add ((K 2).widen hm.sign))).right (poly_unit_rate hw)
  have replay := (n.add ((K 1).widen hm.sign)).times st
  have q := ((obs.add (recovery_budget hm hw)).add trim.double).add replay
  have start := (hm.right (hw.add (K 1))).add ((K 4).left hm)
  have t := (q.add start.double).add (check_budget hm hc hs hw).double
  exact t.add (((K 32).left (hw.add (K 1))).widen hm.double.sign)

theorem after_rate (hm : Rate a m) (hc : Rate a c) (hw : Rate 0 w) (hs : Rate a S)
    (hl : Rate a L) (h : Rate (2*a) B) :
    Rate (2*a) (fun N x=>afterCost (m N x) (c N x) (w N x) (S N x) (L N x) (B N x)) := by
  let K := Rate.c (X:=X)
  have sign := hm.double.sign
  have t := tick_rate h
  have trim := (h.add ((K 1).widen sign)).right (unit_rate hw h)
  have step := (advance_rate hm hc hw hs hl).add (combine_rate hm hw)
  have cost := (step.add (((K 3).left t).widen hm.sign)).add ((K 144).widen hm.sign)
  have base := hm.right (((pack_rate hw).add t).add (K 20))
  have init := (base.add (tab_rate hm h)).add ((K 16).widen hm.sign)
  have n := ((K 2).left hm).add ((K 1).widen hm.sign)
  have replay := (n.times cost).add init.double
  have main := (trim.add replay).add (check_rate hm hc hl hw).double
  have last := (main.add (((K 8).left t).widen sign)).add ((K 210).widen sign)
  have shape := (((K 2).left (pack_rate hw)).add ((K 2).left (zero_rate hw))).add (K 12)
  exact ((last.add (shape.widen sign)).add (((K 5).left t).widen sign)).add ((K 120).widen sign)

theorem trial_rate (hm : Rate a m) (hc : Rate a c) (hw : Rate 0 w)
    (hs : Rate a S) (hl : Rate a L) :
    Rate (2*a) (fun N x=>trialCost (m N x) (c N x) (w N x) (S N x) (L N x)) := by
  let K := Rate.c (X:=X)
  have n := (K 2).left hm
  have h := n.double.add (trial_budget hm hc (hs.add hl) hw)
  have t := tick_rate h
  have u := (advance_rate hm hc hw hs hl).add (dot_rate hm hw)
  have v := (u.add (((K 4).left t).widen hm.sign)).add ((K 136).widen hm.sign)
  have obs := (n.add ((K 1).widen hm.sign)).times v
  have r := (obs.add (recovery_rate hm hw)).add (after_rate hm hc hw hs hl h)
  exact (r.add (((K 2).left t).widen hm.double.sign)).add ((K 96).widen hm.double.sign)

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.trial_rate
