module

public import BitYSparseMountChart
public import BitYSparseCheckRate

@[expose] public section

/-! Two factors of the sparse exponent suffice for compressing and
transposing an arbitrary list of encoded rows, including duplicates. -/
namespace BitYSparseMount
open BitYBackend BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
variable {X : ℕ→Type} {a : ℝ} {m n S w : Cost X}

theorem orient_rate (hm : Rate a m) (hn : Rate a n) (hs : Rate a S) :
    Rate (2*a) (fun N x=>orientCost (m N x) (n N x) (S N x)) := by
  let K := Rate.c (X:=X)
  have s := hm.sign
  have t := hm.double.sign
  have inside := hs.right (((K 76).left hn.size).add (K 160))
  have cell := ((inside.add (hm.right (K 56))).add (fin_rate hm)).add ((K 36).widen s)
  have fw := hm.right (((K 56).left hm.size).add (K 64))
  have bw := hn.right (((K 71).left hn.size).add (K 104))
  have main := (fw.double.add (hn.times cell)).add bw.double
  exact (main.add (((K 80).left hs.size).widen t)).add ((K 160).widen t)

theorem chart_rate (hm : Rate a m) (hn : Rate a n) (hs : Rate a S) (hw : Rate 0 w) :
    Rate (2*a) (fun N x=>chartCost (m N x) (n N x) (S N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have s := hm.sign
  have t := hm.double.sign
  have sort := (hs.times ((hs.right (((K 76).left hw).add (K 140))).add ((K 32).widen s))).add
    ((K 6).widen t)
  have per := ((tick_rate hs).add ((K 76).left hw)).add (K 160)
  have grid := ((hs.times ((hs.right per).add ((K 32).widen s))).add (hm.right (K 40)).double).add
    ((K 6).widen t)
  have init := ((hs.right (K 22)).add (hm.right (K 24))).double.add sort
  have len := (K 2).left (hs.right ((tick_rate hs).add (K 15)))
  exact (((init.add len.double).add grid).add (orient_rate hm hn hs)).add ((K 152).widen t)

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.chart_rate
