module

public import BitYReconstructTarget
public import BitYReconstructHeight
public import BitYReconstructProductDebit

@[expose] public section

/-! Binary arithmetic for the setup cost of square recovery. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)
open LiteralPublicSquare (bound)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def powNat (X Y : T) := T.app (.app powCode X) Y
def recoveryFactors (A D H : T) : List T := [natural 128,suc A,suc D,suc D,suc D,suc H,suc H]
def recoveryBudgetDebit (A D H : T) := productDebit (recoveryFactors A D H)

theorem heightFee_bounds (A : ℕ) (low p : Word) :
    let d := low.length
    let H := (bound low p+1).natAbs.size
    A+1≤heightFee A low p ∧ d+1≤heightFee A low p ∧ H+1≤heightFee A low p ∧
      128*(d+1)^3≤heightFee A low p := by
  let d := low.length+1
  let h := (bound low p+1).natAbs.size+1
  have dp : 0<d := by unfold d; omega
  have hp : 0<h := by unfold h; omega
  have sq : h≤h^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp
  have dc : d≤d^3 := by
    rw [show 3=1+2 by decide,pow_add,pow_one]
    exact Nat.le_mul_of_pos_right _ (pow_pos dp _)
  change A+1≤128*(A+1)*d^3*h^2 ∧ d≤128*(A+1)*d^3*h^2 ∧ h≤128*(A+1)*d^3*h^2 ∧
    128*d^3≤128*(A+1)*d^3*h^2
  have z := Nat.le_mul_of_pos_right (128*(A+1)*d^3) (pow_pos hp 2)
  have pos : 0<128*(A+1)*d^3 := Nat.mul_pos (by positivity) (pow_pos dp _)
  refine ⟨?_,dc.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans z),
    sq.trans (Nat.le_mul_of_pos_left _ pos),?_⟩
  · exact ((Nat.le_mul_of_pos_left (A+1) (by decide : 0<128)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos dp _))).trans z
  · exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 128 (show 0<A+1 by omega))).trans z

theorem power_two_visit (d : ℕ) : BitYArithmetic.powCost 2 d≤500*(d+1)^3 := by
  unfold BitYArithmetic.powCost BitYArithmetic.powStepCost
  rw [Nat.size_pow,max_eq_right (by omega)]
  have d' : d.size≤d := Nat.size_le.mpr Nat.lt_two_pow_self
  have h := Nat.mul_le_mul_right (2*((d+1)*(64*(d+1)+60))+77) d'
  nlinarith only [h,Nat.zero_le d,Nat.zero_le (d*d),Nat.zero_le (d*d*d)]

theorem recovery_debit_counted {M D H ρ : T} {A B i j k : ℕ} {low p : Word}
    (ma : Within M ρ (num A) i) (dd : Within D ρ (num low.length) j)
    (hh : Within H ρ (num (bound low p+1).natAbs.size) k) (fit : (heightFee A low p).size≤B) :
    Within (recoveryBudgetDebit M D H) ρ (num (heightFee A low p)) (i+3*j+2*k+feeBook B) := by
  let d := low.length
  let h := (bound low p+1).natAbs.size
  obtain ⟨a,e,f,_⟩ := heightFee_bounds A low p
  change d+1≤heightFee A low p at e
  change h+1≤heightFee A low p at f
  have cap {x : ℕ} (b : x≤heightFee A low p) : x.size≤B := (Nat.size_le_size b).trans fit
  have ra := suc_small ma (cap ((Nat.le_succ _).trans a))
  have rd := suc_small dd (cap ((Nat.le_succ _).trans e))
  have rh := suc_small hh (cap ((Nat.le_succ _).trans f))
  have factors := DebitFactors.cons (by decide : 0<128) (Within.literal (ρ:=ρ) (y:=num 128))
    (.cons (show 0<A+1 by omega) ra
     (.cons (show 0<d+1 by omega) rd
      (.cons (show 0<d+1 by omega) rd
       (.cons (show 0<d+1 by omega) rd
        (.cons (show 0<h+1 by omega) rh (.cons (show 0<h+1 by omega) rh .nil))))))
  have eq : (heightFee A low p)=128*((A+1)*((d+1)*((d+1)*((d+1)*((h+1)*((h+1)*1)))))) := by
    unfold heightFee d h
    ring
  have run := factors.run (eq ▸ fit)
  rw [←eq] at run
  refine run.mono ?_
  simp only [List.length_cons,List.length_nil,Nat.add_assoc]
  unfold debitFactorWork feeBook
  nlinarith

end BitYReconstruct
#print axioms BitYReconstruct.recovery_debit_counted
