module

public import BitPublicFieldPrice

@[expose] public section

/-! Astra 6.2. Charge each reached signed exponent and its gcd and
binary modular power. Widths are measured before branch evaluation. -/
namespace BitPublicRationalPrice

open LiteralPublicRational (Entry)
open FifthSignedSourceWord (RationalKey)
open MainInternalChildLoop (Outcome)
open BitPublicOrderClock (width)
open BitPublicModularClock
open BitPublicFieldPrice (inversePrice guardPrice guard_bound)

set_option maxHeartbeats 9500000
set_option maxRecDepth 24000

private theorem half_abs (x : ℤ) : (x/2).natAbs≤x.natAbs+1 := by
  have lo := neg_abs_le x
  have hi := le_abs_self x
  have near : |x/2|≤|x|+1 := abs_le.mpr ⟨by omega,by omega⟩
  have cast : ((x/2).natAbs:ℤ)≤((x.natAbs+1:ℕ):ℤ) := by
    simpa only [Int.natCast_natAbs,Nat.cast_add,Nat.cast_one] using near
  exact_mod_cast cast

theorem half_width (x : ℤ) : (x/2).natAbs.size≤x.natAbs.size+2 :=
  (Nat.size_le_size (half_abs x)).trans
    ((BitPublicLiftBounds.size_add x.natAbs 1).trans (by change max x.natAbs.size 1+1≤_; omega))

def powerPrice (A N w : ℕ) : ℕ := inversePrice A N+(3*w+1)*unitTicks A N

theorem power_bound {N : ℕ} (A : ℕ) (pos : 0<N) (r : ZMod N) (e : ℤ) (w : ℕ)
    (he : e.natAbs.size≤w) : (powerRun A r e).2≤powerPrice A N w := by
  cases e with
  | ofNat e =>
    have hn : e.size≤w := he
    have cost := (natPower_bound A r e).trans (Nat.mul_le_mul_right (unitTicks A N)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 1))
    exact cost.trans (Nat.le_add_left _ _)
  | negSucc e =>
    let inv := inverseRun A r
    have hn : (e+1).size≤w := he
    have cost := (natPower_bound A inv.1 (e+1)).trans (Nat.mul_le_mul_right (unitTicks A N)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 1))
    exact Nat.add_le_add (inverse_bound A pos r) cost

def entryPrice (A N w : ℕ) : ℕ :=
  32*(A+1)*(w+2)^2+guardPrice A N+powerPrice A N (w+2)+unitTicks A N

theorem fold_bound {N : ℕ} [NeZero N] (A : ℕ) (r : RationalKey→ZMod N)
    (entries : List Entry) (z : ZMod N) (w : ℕ)
    (room : ∀p∈entries,p.2.natAbs.size≤w) :
    (rationalFold A r entries z).2≤(A+1)+entries.length*entryPrice A N w := by
  have pos : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction entries generalizing z with
  | nil => simp only [rationalFold,List.length_nil,zero_mul,add_zero,le_refl]
  | cons pair rest ih =>
    let e := pair.2
    let G := 32*(A+1)*(w+2)^2
    let C := (A+1)+rest.length*entryPrice A N w
    have eFit : e.natAbs.size≤w := room pair (List.mem_cons_self)
    have tail (x : ZMod N) : (rationalFold A r rest x).2≤C :=
      ih x (fun p h=>room p (List.mem_cons_of_mem _ h))
    have guardPay : 32*(A+1)*(width e+1)^2≤G :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold width; omega) _)
    have cap : G+C≤(A+1)+(rest.length+1)*entryPrice A N w := by
      have base : G≤entryPrice A N w := by
        unfold entryPrice
        exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      rw [Nat.add_mul,one_mul]
      change G+((A+1)+rest.length*entryPrice A N w)≤(A+1)+(rest.length*entryPrice A N w+entryPrice A N w)
      omega
    by_cases even : pair.2%2=0
    · by_cases nonzero : pair.2=0
      · simp only [rationalFold,if_pos even,if_pos nonzero,List.length_cons]
        exact (Nat.add_le_add guardPay (tail z)).trans cap
      · let value := powerRun A (r pair.1) (e/2)
        have power := power_bound A pos (r pair.1) (e/2) (w+2)
          ((half_width e).trans (Nat.add_le_add_right eFit 2))
        let next : Unit→BitPublicOrderClock.Run (Outcome N (ZMod N)) := fun _=>
          let rem := rationalFold A r rest (z*value.1)
          (rem.1,value.2+rem.2+unitTicks A N)
        have reached : (next ()).2≤powerPrice A N (w+2)+C+unitTicks A N :=
          Nat.add_le_add_right (Nat.add_le_add power (tail _)) _
        have gate := guard_bound A (r pair.1) next _ reached
        simp only [rationalFold,if_pos even,if_neg nonzero,List.length_cons]
        change 32*(A+1)*(width e+1)^2+(guardRun A (r pair.1) next).2≤_
        refine (Nat.add_le_add guardPay gate).trans_eq ?_
        dsimp only [C,G,entryPrice]
        ring
    · simp only [rationalFold,if_neg even,List.length_cons,add_zero]
      exact guardPay.trans ((Nat.le_add_right _ _).trans cap)

end BitPublicRationalPrice

set_option linter.hashCommand false in
#print axioms BitPublicRationalPrice.fold_bound
