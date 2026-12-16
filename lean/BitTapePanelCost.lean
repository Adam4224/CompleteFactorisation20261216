module

public import BitTapePanelSample

@[expose] public section

/-! Charge each admitted run to its reciprocal-probability weight. -/
noncomputable section
namespace BitTape.Panel
open BitZPrice (index)
open BitYCutoff (f)
open BitYFeasible (Small)
open BitYParameters (Query)
open BitZFair (readPrefix)
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

def count (N : ℕ) := 2^digits N
theorem count_le {N : ℕ} (pos : 0<N) : count N≤2*N.size := by
  have h : 0<N.size := Nat.lt_size.mpr (by rw [pow_zero]; omega)
  have e : 0<digits N := Nat.lt_size.mpr (by rw [pow_zero]; omega)
  have t := Nat.lt_size.mp (show digits N-1<N.size.size by unfold digits at *;omega)
  unfold count
  rw [←Nat.sub_add_cancel e,pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 t

def reserve (P : Engine) (N k : ℕ) :=
  Inspect.price N + leafPrice N + (2*digits N+3) + guessCost N.size + prepCost N k +
    (index k N).size + (f k N).size + N.size + 40 + P.scale N k

def gateBits (P : Engine) (N k : ℕ) (w : Stream) :=
  readPrefix (width P N k) (Fair.drop (digits N) w)
def extra (P : Engine) (N k : ℕ) (w : Stream) :=
  if Thin.wins (gateBits P N k w) then 2^width P N k else 0
def factor (P : Engine) (N : ℕ) (w : Stream) := 1+∑ k ∈ Finset.range (count N), extra P N k w

theorem price_le (P : Engine) (N : ℕ) (w : Stream) :
    price P N w ≤ reserve P N (indexOf N w)*factor P N w := by
  let k := indexOf N w
  have hv : extra P N k w ≤ ∑ j ∈ Finset.range (count N),extra P N j w :=
    Finset.single_le_sum (f:=fun j => extra P N j w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (index_lt N w))
  have h : price P N w ≤ reserve P N k + P.scale N k*extra P N k w := by
    simp only [price,play,add,chosen,guess,attempt,run,reserve]
    change _ ≤ _ + P.scale N (indexOf N w) * extra P N (indexOf N w) w
    unfold extra gateBits
    dsimp only [k] at *
    split_ifs <;> (try dsimp only) <;> omega
  apply h.trans
  rw [factor,mul_add,mul_one]
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (Nat.le_add_left _ _) hv

end BitTape.Panel
#print axioms BitTape.Panel.price_le
