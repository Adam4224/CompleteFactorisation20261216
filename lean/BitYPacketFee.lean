module

public import BitYSparseInterface
public import BitYUniform
public import BitXCodeFinsetRange

@[expose] public section

/-! Reading a full vector inspects every coordinate. Its exact source
account is independent of the bits that were read. -/
namespace BitYPacket
open BitXCode BitYCost BitYFeasible BitYSeed
open BitSparsePackedInput (packed)
open BitSparseCoreMounted (coordinateRun coordinate_run)
set_option maxHeartbeats 2800000

def sum (w : ℕ) := ((List.range w).map (fun i => i+1)).sum
def packFee (w : ℕ) := sum w+4*w
def vecFee (w n : ℕ) := 1+n*(w+packFee w+6)
def packetFee (j m c w : ℕ) :=
  j+(vecFee w m+(vecFee w c+(vecFee w m+(vecFee w m+8*(j+1)^3))))

theorem pack_fee (w : ℕ) (a : KalaiExactCoin.Word w) : (packed w a).work = packFee w := by
  simp only [packed,BitSparsePaidFold.widen,BitSparsePaidFold.tab,
    BitSparseIndexed.get_tabulate,coordinate_run,packFee,sum,← finRange_values,List.map_map,
    Function.comp_def]

theorem sum_step (w : ℕ) : sum (w+1) = sum w + (w+1) := by
  simp [sum,List.range_succ]

theorem sum_le (w : ℕ) : sum w ≤ w*w := by
  induction w with
  | zero => exact le_rfl
  | succ w ih => rw [sum_step,Nat.succ_mul,Nat.mul_succ]; omega

variable {S : Type} {e : S → T} {w n j m c : S → ℕ}

theorem packNum (h : Bounded e w n) : Num e w (fun s => packFee (n s)) := by
  have t : Num e w (fun s => sum (n s)) := by
    refine Num.recursion (x:=fun _ => sum) h.num h.small (h.small.mul h.small).bits
      (fun _ _ l => Nat.size_le_size ((sum_le _).trans (Nat.mul_le_mul l l))) (.const 0) ?_
    intro _ i prev
    exact (prev.add (i.add (.const 1))).eq fun _ => (sum_step _).symm
  exact t.add ((Num.const 4).mul h.num)

theorem vecNum (h : Bounded e w n) (b : Num e w m) :
    Num e w (fun s => vecFee (n s) (m s)) :=
  (Num.const 1).add (b.mul ((h.num.add (packNum h)).add (.const 6)))

theorem packetNum (h : Bounded e w n) (a : Num e w j) (b : Num e w m) (d : Num e w c) :
    Num e w (fun s => packetFee (j s) (m s) (c s) (n s)) := by
  have q := vecNum h b
  have z := (Num.const 8).mul ((a.add (.const 1)).power 3)
  exact a.add (q.add ((vecNum h d).add (q.add (q.add z))))

end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.pack_fee
