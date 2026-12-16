module

public import BitYScreenUpdate
public import BitYScreenPass
public import BitYScreenReady
public import BitYBackendRate

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open MainPrivateScreenReports (baseCutoff cutoff)
open BitYSeed (exp)
open BitYBackend (Rate Cost)
open FastEllipticMergedReport (residualDvd)

def updateFee (w : ℕ) :=
  (w+2)^exp cutoffFast+(5*w+4)*extractUnit w+28*w+200

theorem update_bound {s : State a} {r : Report N i s.remaining} (fit : a≤N) (h : Nice r) :
    updateBill s r ≤ updateFee N.size := by
  have l := (limits s).2.2.trans fit
  have hl := Nat.size_le_size l
  have m := (limits s).2.1.trans (Nat.size_le_size fit)
  have len := (extract_size (baseCutoff N i) r.base).1.trans hl
  have one := h.1 (y:=baseCutoff N i) hl
  have res := Nat.le_of_dvd s.remaining_pos (residualDvd (baseCutoff N i) r.base)
  have two := h.2.2.1 (y:=cutoff N i) ((Nat.size_le_size res).trans hl)
  have p := BitYPre.potential_size s.remaining
  have count : nodes r.base+nodes r.fast ≤ 5*N.size+4 := by have := h.2.1; have := h.2.2.2; omega
  have t := Nat.mul_le_mul_right (extractUnit N.size) count
  rw [Nat.add_mul] at t
  unfold updateBill updateFee
  omega

variable {X : ℕ → Type}

theorem extract_rate : Rate (X:=X) 0 (fun N _=>extractUnit N.size) := by
  have c := Rate.c (X:=X)
  have w := Rate.bits (X:=X)
  have m := fun {f : Cost X} (u : Rate 0 f) => u.left (((c 64).left u).add (c 60))
  have po := ((c 2).left (m (w.add (c 1)))).add (c 77)
  exact ((((w.left po).add (w.left ((m w).add (c 46)))).add (m w)).add ((c 82).left w)).add (c 220)

theorem update_rate : Rate (X:=X) 0 (fun N _=>updateFee N.size) := by
  have c := Rate.c (X:=X)
  have w := Rate.bits (X:=X)
  exact ((((w.add (c 2)).pow _).add ((((c 5).left w).add (c 4)).left extract_rate)).add
    ((c 28).left w)).add (c 200)

theorem test_rate : Rate (X:=X) 0 (fun N _=>testFee N.size) :=
  (((Rate.bits.add Rate.bits).add (Rate.c 2)).pow _).add (Rate.c 10)

theorem ready_rate : Rate (X:=X) 0 (fun N _=>readyFee N.size) := by
  have c := Rate.c (X:=X)
  have x := ((c 5).left (test_rate.add (c 14))).add (c 2)
  exact (Rate.bits.left (x.add (c 20))).add (c 250)

theorem pass_rate : Rate (X:=X) 0 (fun N _=>passFee N.size) := by
  have c := Rate.c (X:=X)
  have w := Rate.bits (X:=X)
  have step := (((w.left (((c 76).left w).add (c 150))).add test_rate).add ((c 15).left w)).add (c 200)
  exact ((((w.add (c 2)).pow _).add (w.left step)).add ((c 38).left w)).add (c 150)

end BitYScreen
#print axioms BitYScreen.update_bound
#print axioms BitYScreen.pass_rate
