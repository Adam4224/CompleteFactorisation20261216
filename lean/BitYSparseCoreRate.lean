module

public import BitYSparseTrialRate
public import BitYSparseCore
public import BitYSparseSeedRate

@[expose] public section

/-! Complete mounted core rate, including seed search and all buffer
loads. Only the cached total number of stored incidences is needed. -/
namespace BitYSparseCore
open BitYSparseCode BitYBackend BitSparsePaidMounted BitSparsePackedPacket
open SparseSolverField (width)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {X : ℕ→Type} {a : ℝ} {m c S n w : Cost X}

theorem width_rate (hm : Rate a m) : Rate 0 (fun N x=>width (m N x)) := by
  have h : Rate (2*a) (fun N x=>2^width (m N x)) :=
    (((Rate.c 1).widen hm.double.sign).add ((Rate.c 128).left hm.square)).mono
      (Eventually.of_forall fun _ _=>BitYSparseSeed.candidates _)
  exact h.size.mono (Eventually.of_forall fun _ _=>by rw [Nat.size_pow]; omega)

theorem load_budget (hn : Rate a n) (hw : Rate 0 w) :
    Rate a (fun N x=>loadCost (n N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have unit := (hw.right (K 12)).add ((K 4).left hw)
  have first := (hn.right unit).add ((K 4).left hn)
  exact first.add ((K 6).left (hn.add ((K 1).widen hn.sign)))

theorem load_rate (hn : Rate a n) (hw : Rate 0 w) :
    Rate a (fun N x=>loadTime (n N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have count := hn.add ((K 1).widen hn.sign)
  have h := ((K 100).left count).right (hw.add (K 1))
  have first := h.size.right (((K 64).left h.size).add (K 60))
  have counter := (first.add ((K 20).left (tick_rate h))).add (K 512)
  have build := hn.right (((K 56).left hn.size).add (K 64))
  exact (((count.right (K 16)).add build).add (counter.widen hn.sign)).add ((K 40).widen hn.sign)

theorem core_budget (hm : Rate a m) (hc : Rate a c) (hs : Rate a S) (hw : Rate 0 w) :
    Rate (2*a) (fun N x=>coreBudget (m N x) (c N x) (S N x) (w N x)) := by
  let K := Rate.c (X:=X)
  have sign := hm.double.sign
  have first := ((K 128).left hm.square).right ((K 640).left ((hw.add (K 1)).pow 4))
  have left := (K 3).left (load_budget hm hw)
  have v := (first.add left.double).add (load_budget hc hw).double
  exact (v.add (trial_budget hm hc hs hw)).add ((K 16).widen sign)

theorem rate (hm : Rate a m) (hc : Rate a c) (hs : Rate a S) :
    Rate (2*a) (fun N x=>coreCost (m N x) (c N x) (S N x)) := by
  let K := Rate.c (X:=X)
  have hw := width_rate hm
  have sign := hm.double.sign
  have h := tick_rate (core_budget hm hc hs hw)
  have loads := ((K 3).left (load_rate hm hw)).add (load_rate hc hw)
  have main := loads.double.add (trial_rate hm hc hw hs hs)
  have live := (main.add (((K 6).left h).widen sign)).add ((K 480).widen sign)
  have test := ((K 38).left hm.size).widen sign
  have find := test.add (BitYSparseSeed.rate hm)
  have width := ((hm.size.add (K 2)).pow (BitYSeed.exp BitYSparseSeed.widthFast)).widen sign
  exact (((find.add width).add live).add (h.widen sign)).add ((K 192).widen sign)

end BitYSparseCore
set_option linter.hashCommand false in
#print axioms BitYSparseCore.rate
