module

public import BitTapeTreeStep
public import BitYBackendRate

@[expose] public section

/-! Quantitative bound for a fresh tree evaluation, including both
serializations and garbage collection. The degree matters for probes. -/
noncomputable section
namespace BitTape.TreeIO
open BitXCode (T)
open BitYBackend (Rate Cost)
open Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def gas (p : T) (w : ℕ) :=
  (BitXCursor.Heap.mountOps (call p)).length+9*w+11*Nat.size 0+15+12+8+(93*w+6)

def cubic (p : T) (w : ℕ) :=
  let y := (BitYBatch.pack 0 0).size
  let n := gas p w
  3+1+(Pack.price 0 0+1+(Arena.segmentCost w y n+1+Extract.price (w+y+n) w 1 n))+
    1+(w+2)+1+(4*w+7)

theorem cubic_bound (p x y : T) (b : Bool) (n w : ℕ)
    (l : visits x y n≤w) : bill p x y b n≤cubic p w := by
  have i : width x≤w := by unfold visits at l; omega
  have j : width y≤w := by unfold visits at l; omega
  have g : BitZGate.fuel (call p) (token x) 0 (visits x y n) ≤ gas p w := by
    unfold BitZGate.fuel gas
    rw [size]
    omega
  have t : b.toNat.size≤1 := by cases b <;> decide
  unfold bill Pair.cost cubic
  dsimp only
  unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price
  rw [size,size]
  gcongr

theorem cubic_rate {X : ℕ → Type} {a : ℝ} {w : Cost X} (p : T) (h : Rate a w) :
    Rate (a+(a+a)) (fun N x => cubic p (w N x)) := by
  have ct (n : ℕ) := (Rate.c (X:=X) n).widen h.sign
  have cu (n : ℕ) := (Rate.c (X:=X) n).widen (show 0≤a+a from add_nonneg h.sign h.sign)
  have aa : a≤a+a := le_add_of_nonneg_right h.sign
  have ab : a+a≤a+(a+a) := le_add_of_nonneg_left h.sign
  have ac := aa.trans ab
  have cv (n : ℕ) := (ct n).widen ac
  have work : Rate a (fun N x => gas p (w N x)) :=
    ((((((ct _).add ((Rate.c 9).left h)).add (ct _)).add (ct _)).add (ct _)).add (ct _)).add
      (((Rate.c 93).left h).add (ct _))
  let y := (BitYBatch.pack 0 0).size
  have total := h.add (ct y)
  have seed := total.add (ct 1)
  have heap := (total.add work).add (ct 2)
  have price := (Rate.c 100).left (heap.mul heap)
  have beginFee := ((Rate.c 12).left (seed.mul seed)).widen ab
  have run := (beginFee.add (work.mul (price.add (cu 1)))).add (cv 5)
  have output := (((h.add (ct 1)).add (ct 1)).mul ((Rate.c 20).left price)).add (work.widen ac)
  simp only [← pow_two] at run output
  exact (((((cv (3+1)).add ((cv (Pack.price 0 0+1)).add ((run.add (cv 1)).add output))).add
    (cv 1)).add ((h.add (ct 2)).widen ac)).add (cv 1)).add
      ((((Rate.c 4).left h).add (ct 7)).widen ac)

end BitTape.TreeIO
#print axioms BitTape.TreeIO.cubic_bound
#print axioms BitTape.TreeIO.cubic_rate
