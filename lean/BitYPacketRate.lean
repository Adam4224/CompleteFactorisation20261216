module

public import BitYPacketAdapter
public import BitYSparseOperationRate

@[expose] public section

/-! The complete reader and return path need at most the sparse
exponent, uniformly over successful and failed packets. -/
namespace BitYPacket
open Filter BitYBackend BitYSparseCode
open SparseSolverField (width)
open BitSparsePaidMounted (coreBudget)
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {X : ℕ → Type} {a b : ℝ} {m c s j w : Cost X}

theorem width_rate (hm : Rate a m) : Rate 0 (fun N x => width (m N x)) := by
  have h := ((Rate.c 64).left hm.square).size
  exact h.mono (Eventually.of_forall fun _ _ => Nat.clog_le_of_le_pow (Nat.lt_size_self _).le)

theorem price_rate (h : Rate a m) : Rate a (fun N x => BitYCoin.price (m N x)) :=
  (h.right (((Rate.c 15).left h.size).add (.c 50))).add ((Rate.c 11).widen h.sign)

theorem pack_price (h : Rate 0 w) : Rate 0 (fun N x => packPrice (w N x)) := by
  let K := Rate.c (X:=X)
  have u := h.right (((K 15).left h.size).add (K 40))
  exact (((K 3).add (h.right ((u.add (K 12)).add (K 12)))).add
    (h.right (((K 71).left h.size).add (K 104)))).add (K 37)

theorem total_rate (h : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x => total (w N x) (m N x) (m N x)) := by
  have per := (((price_rate hw).add (pack_price hw)).add ((Rate.c 2).left (tick_rate h))).add (.c 110)
  exact (h.right per).add ((Rate.c 15).widen h.sign)

theorem vec_rate (h : Rate a m) (hw : Rate 0 w) :
    Rate a (fun N x => vecFee (w N x) (m N x)) := by
  have t : Rate 0 (fun N x => sum (w N x)) :=
    (hw.left hw).mono (Eventually.of_forall fun _ _ => sum_le _)
  have u := t.add ((Rate.c 4).left hw)
  exact ((Rate.c 1).widen h.sign).add (h.right ((hw.add u).add (.c 6)))

theorem solve_rate {f : ℕ → ℕ → ℕ → ℕ} (hm : Rate a m) (hc : Rate a c) (hj : Rate a j)
    (budget : Rate b (fun N x => coreBudget (m N x) (c N x) (s N x) (width (m N x))))
    (actual : Rate (2*a) (fun N x => f (m N x) (c N x) (s N x))) :
    Rate (2*a) (fun N x => cost f (m N x) (c N x) (s N x) (j N x)) := by
  let K := Rate.c (X:=X)
  have hw := width_rate hm
  have l := hj.add ((((K 3).left hm).add hc).right hw)
  have ip := l.right ((tick_rate l).add (K 15))
  have pp := ((((price_rate hj).add ((K 30).left hj)).add ((K 3).left
    (total_rate hm hw))).add (total_rate hc hw)).add ((K 380).widen hm.sign)
  have row := vec_rate hm hw
  have col := vec_rate hc hw
  have t := hj.add ((K 1).widen hj.sign)
  have u : Rate (2*a+a) (fun N x => (j N x+1)^3) := by
    simp only [pow_succ,pow_zero,one_mul]
    exact t.square.mul t |>.mono (Eventually.of_forall fun _ _ => by simp [pow_two])
  have le : a ≤ 2*a+a := le_add_of_nonneg_left actual.sign
  have big := row.widen le
  have fee := (hj.widen le).add (big.add ((col.widen le).add (big.add (big.add ((K 8).left u)))))
  have debitR := (((l.add ((K 3).left l)).widen le).add fee).add ((K 8).widen u.sign)
  have packet := ((((rate hm hc hj).widen hm.sign).add (price_rate l)).add ip).add pp
  have main := packet.double.add actual
  have d := ((K 15).left debitR.size).widen actual.sign
  have y := ((K 64).left budget.size).widen actual.sign
  have z := ((K 15).left l.size).widen actual.sign
  exact (((main.add d).add y).add z).add ((K 550).widen actual.sign)

end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.solve_rate
