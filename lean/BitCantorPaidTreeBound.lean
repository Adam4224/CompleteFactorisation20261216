module

public import BitCantorPaidTree

@[expose] public section

/-! The paid genus walk has a logarithmic node envelope even when it
cannot finish reading its tape or its eventual report is rejected. -/
namespace BitCantorPaidTreeBound

open SmallFactorDispatcher BitCantorPaidTree

set_option maxHeartbeats 2100000

def potential (a : ℕ) : ℕ := max 1 (2*Nat.log 2 a-1)

private theorem positive (a : ℕ) : 1 ≤ potential a := le_max_left _ _

private theorem potential_eq {a : ℕ} (large : 2≤a) : potential a = 2*Nat.log 2 a-1 := by
  have log : 1 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^1≤a from large)
  exact max_eq_right (by omega)

private theorem log_split {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    Nat.log 2 x+Nat.log 2 y ≤ Nat.log 2 (x*y) := by
  apply Nat.le_log_of_pow_le (by decide : 1<2)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 hx.ne') (Nat.pow_log_le_self 2 hy.ne')

private theorem split_room {a : ℕ} (d : SmallFactorBranch.Divisor a) :
    potential d.val+potential (a/d.val)+1 ≤ potential a := by
  obtain ⟨other,_,eq⟩ := divideFacts d
  have left : 2 ≤ d.val := d.property.1
  have big : 2 ≤ a := left.trans (Nat.le_of_lt d.property.2.1)
  have lg := log_split (show 0<d.val by omega) (show 0<a/d.val by omega)
  rw [eq] at lg
  rw [potential_eq left,potential_eq other,potential_eq big]
  have l : 1≤Nat.log 2 d.val := Nat.le_log_of_pow_le (by decide : 1<2) left
  have r : 1≤Nat.log 2 (a/d.val) := Nat.le_log_of_pow_le (by decide : 1<2) other
  omega

private theorem power_room {a : ℕ} (w : SmallFactorPreparation.Power a) :
    potential w.base+1 ≤ potential a := by
  have pos : 0<w.base := by have := w.base_ge; omega
  have large := w.base_ge.trans (Nat.le_of_lt w.base_lt)
  have log : Nat.log 2 w.base+1 ≤ Nat.log 2 a := by
    rw [← Nat.log_mul_base (by decide : 1<2) pos.ne']
    calc
      _ ≤ Nat.log 2 (w.base^w.exponent) := Nat.log_mono_right
        ((Nat.mul_le_mul_left w.base w.base_ge).trans
          (by simpa only [pow_two] using Nat.pow_le_pow_right pos w.exponent_ge))
      _ = _ := congrArg (Nat.log 2) w.eqn
  rw [potential_eq w.base_ge,potential_eq large]
  have l : 1≤Nat.log 2 w.base := Nat.le_log_of_pow_le (by decide : 1<2) w.base_ge
  omega

private theorem node_mono {a A : ℕ} (cap : a≤A) (y L : ℕ) :
    BitCantorPaidNode.allowance a y L ≤ BitCantorPaidNode.allowance A y L := by
  let z := GuardedCantorRecognition.cutoff y
  have size := Nat.size_le_size cap
  have b : a.size+z.size+4≤A.size+z.size+4 := Nat.add_le_add_right (Nat.add_le_add_right size _) _
  have extra : BitCantorBudgetedTrial.extra a z≤BitCantorBudgetedTrial.extra A z :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 12))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right b 1) 8))
  have price : BitCantorBudgetedTrial.price a z≤BitCantorBudgetedTrial.price A z := Nat.add_le_add_right extra 1
  have parse : BitCantorPaidNode.parsePrice a≤BitCantorPaidNode.parsePrice A :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) 4)
  have packet : BitCantorPaidNode.packetPrice a z≤BitCantorPaidNode.packetPrice A z :=
    Nat.add_le_add parse (Nat.mul_le_mul_left _ price)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ price) (Nat.mul_le_mul_left _ packet)

private theorem after_bound {a A : ℕ} (cap : a≤A) (base : ℕ) (kid : Kids)
    (law : ∀ b (pos : 0<b), b≤A → ∀ w, (kid b pos w).paid ≤ potential b*base)
    (o : Outcome a) (tape : List Bool) : (after kid o tape).paid ≤ (potential a-1)*base := by
  cases o with
  | one e => exact Nat.zero_le _
  | prime h => exact Nat.zero_le _
  | exhausted h => exact Nat.zero_le _
  | divide d =>
    have left := (Nat.le_of_lt d.property.2.1).trans cap
    have right := (Nat.le_of_lt (divideFacts d).2.1).trans cap
    have room := split_room d
    refine (consume_bound _ _ (potential d.val*base) (potential (a/d.val)*base) (law _ _ left _) ?_).trans ?_
    · intro v w
      rw [map_paid]
      exact law _ _ right _
    · rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right base (by omega)
  | compress p =>
    rw [after,map_paid]
    exact (law _ _ ((Nat.le_of_lt p.base_lt).trans cap) _).trans
      (Nat.mul_le_mul_right _ (by have := power_room p; omega))

def allowance (A y L a : ℕ) : ℕ := potential a*BitCantorPaidNode.allowance A y L

theorem walk_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a A : ℕ) (pos : 0<a)
    (cap : a≤A) (tape : List Bool) : (walk rh grh y L h a pos tape).paid ≤ allowance A y L a := by
  induction h generalizing a tape with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [walk]
    by_cases one : a=1
    · simp only [dif_pos one,ret,Nat.zero_le]
    · rw [dif_neg one]
      let base := BitCantorPaidNode.allowance A y L
      have each : (atNode rh grh a y L pos tape).paid ≤ base := (atNode_bound rh grh a y L pos tape).trans (node_mono cap y L)
      have kids : ∀ o w, (after (walk rh grh y L h) o w).paid ≤ (potential a-1)*base :=
        after_bound cap base _ ih
      refine (consume_bound _ _ _ _ each kids).trans_eq ?_
      calc
        base+(potential a-1)*base = 1*base+(potential a-1)*base := by rw [one_mul]
        _ = (1+(potential a-1))*base := (Nat.add_mul _ _ _).symm
        _ = allowance A y L a := by rw [Nat.add_comm 1,Nat.sub_add_cancel (positive a),allowance]

def guarded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a A : ℕ) (pos : 0<a)
    (budget : ℕ) (tape : List Bool) : Receipt (SmallPart.Tree a) :=
  if allowance A y L a ≤ budget then walk rh grh y L h a pos tape else ⟨0,none⟩

theorem guarded_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a A : ℕ)
    (pos : 0<a) (cap : a≤A) (budget : ℕ) (tape : List Bool) :
    (guarded rh grh y L h a A pos budget tape).paid ≤ budget := by
  unfold guarded
  split
  · rename_i enough
    exact (walk_bound rh grh y L h a A pos cap tape).trans enough
  · exact Nat.zero_le _

theorem guarded_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a A : ℕ)
    (pos : 0<a) (budget : ℕ) (tape : List Bool) (enough : allowance A y L a ≤ budget) :
    (guarded rh grh y L h a A pos budget tape).out = SmallFactorStreamedWalk.execute rh grh y L h a pos tape := by
  simp only [guarded,if_pos enough,walk_eq]

end BitCantorPaidTreeBound

set_option linter.hashCommand false in
#print axioms BitCantorPaidTreeBound.walk_bound
set_option linter.hashCommand false in
#print axioms BitCantorPaidTreeBound.guarded_eq
