module

public import BitPublicModularClock
public import BitSparsePaidFold
public import LiteralPublicFlags

@[expose] public section

/-! Astra 6.2. Cost the two modular operations in a public flag row:
the ideal slope at a reported prime and the quadratic character at a probe.
The two functions use the actual ordered Euclidean and binary-power clocks. -/
namespace BitFlagAtom
open BitSparsePaidFold BitPublicModularClock
set_option autoImplicit false
set_option maxHeartbeats 1300000

def wordBill (A w : ℕ) := 128*(A+1)*(2*w+3)^2
def inverseBill (A w : ℕ) := (2*w+3)*(64*(A+1)*(w+1)^4)
def powerBill (A w : ℕ) := (3*w+1)*(32*(A+1)*(w+1)^2)

def slope (A p u v : ℕ) (w : ℕ) (hp : p.size≤w) (hu : u.size≤w) (hv : v.size≤w) :
    Paid ((u:ZMod p)*(v:ZMod p)⁻¹) (inverseBill A w+wordBill A w) := by
  let actual := max p.size (max u.size v.size)
  have fits : actual≤w := max_le hp (max_le hu hv)
  have price : wordBill A actual≤wordBill A w := by unfold wordBill; gcongr
  cases p with
  | zero =>
    exact ⟨(u:ZMod 0)*(v:ZMod 0)⁻¹,wordBill A actual,rfl,price.trans (Nat.le_add_left _ _)⟩
  | succ p =>
    let r := inverseRun A (v:ZMod (p+1))
    refine ⟨(u:ZMod (p+1))*r.1,r.2+wordBill A actual,?_,?_⟩
    · rw [show r.1=(v:ZMod (p+1))⁻¹ from inverse_value A (Nat.succ_pos _) _]
    · apply Nat.add_le_add _ price
      apply (inverse_bound A (Nat.succ_pos p) (v:ZMod (p+1))).trans
      unfold inverseBill; gcongr

def probe (A p : ℕ) (z : ZMod p) (w : ℕ) (hp : p.size≤w) :
    Paid (LiteralPublicFlags.probeBit z) (powerBill A w+wordBill A w) := by
  have wp : wordBill A p.size≤wordBill A w := by unfold wordBill; gcongr
  by_cases small : p≤2
  · exact ⟨false,wordBill A p.size,by simp [LiteralPublicFlags.probeBit,small],wp.trans (Nat.le_add_left _ _)⟩
  · let r := natPowerRun A z (p/2)
    refine ⟨decide (r.1= -1),r.2+wordBill A p.size,?_,?_⟩
    · simp only [r,natPower_value,LiteralPublicFlags.probeBit,if_neg small,LiteralPublicFlags.binary_pow]
    · apply Nat.add_le_add _ wp
      apply (natPower_bound A z (p/2)).trans
      have h := (Nat.size_le_size (Nat.div_le_self p 2)).trans hp
      unfold unitTicks powerBill; gcongr

end BitFlagAtom
set_option linter.hashCommand false in
#print axioms BitFlagAtom.slope
set_option linter.hashCommand false in
#print axioms BitFlagAtom.probe
