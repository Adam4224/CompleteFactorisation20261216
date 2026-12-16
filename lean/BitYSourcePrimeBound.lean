module

public import BitYSourceSingle
public import BitYSourceStackBound

@[expose] public section

/-! Use the top source allowance with unit word price. Coefficient
lookups, report envelopes, and bookkeeping produce one outer multiplier
which is independent of the depth. -/
namespace BitYSource.Allowance
open BitXCode BitYCost
open BitYBackend (Rate Cost)
open BitPrivateRecursiveInput (Schedule)
open BitPrivateNumberSchedule (schedule frame level top)
open BitPrivateChildAllowance (maxFrames bound frameDebit localDebit)
open LateInternalChargedWork (poly)
open LateInternalOverhead (multiplier)
open BitYSource.Rank.Region (overhead scale innerCount outerCount)
open BitYSource.Climb (amount step move toll)
open BitYSource.Start (setup)
open Filter
open IntegerInputScales (H)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
noncomputable section

variable {N k h j M W D : ℕ}

open BitPrivateSinglePrimePrice (rates charge_within)
open BitPrivateFramePrice (StageRates)
open AuxiliaryExecutedCounters (Calls)
open BitPrivateTopInput (Params)
open MainRoutedSchedule (route)

def base (N M : ℕ) := Choose.cost N.size+135+setup N M
def factor (D N M W : ℕ) := base N M + scale D N M W false + unitPrice D N M W
def calls (t : Params) : Calls := ⟨t.raw,t.algebraic,t.candidates⟩
def fee (k N : ℕ) (i : Fin 5) :=
  (rates N 1 0 (bound k N 1 0) (top k N i)).total (calls (top k N i))

theorem cap_le {a x y u v b d : ℕ} (h : u≤y*b) :
    a+x*(1+d)+v*u ≤ (a+x+y)*(1+(d+(1+b)*v)) := by
  calc
    _ ≤ a+x*(1+d)+v*(y*b) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
    _ ≤ _ := by
      nlinarith [Nat.zero_le (a*d),Nat.zero_le (x*b*v),
        Nat.zero_le (a*b*v),Nat.zero_le (y*d),Nat.zero_le (x*v),Nat.zero_le (a*v),
        Nat.zero_le (y*v)]

theorem compare (k D N M W : ℕ) (i : Fin 5) :
    Start.price D N M W (top k N) (schedule k N) i ≤ factor D N M W * (1+fee k N i) := by
  have h := Nat.mul_le_mul_left (N.size+1) (stack_top k D N M W i)
  rw [Nat.mul_left_comm (N.size+1) (unitPrice D N M W)] at h
  let v := top k N i
  have r := cap_le (a:=base N M) (x:=scale D N M W false)
    (v:=v.candidates) (d:=v.raw*LateInternalGatePrices.genus v.rational+
      v.algebraic*reportScale true v.base v.target) h
  unfold Start.price Start.charge factor fee outerCount Rank.localCount
  simp only [calls,rates,StageRates.total,poly,pow_zero,mul_one,one_mul]
  rw [Nat.mul_comm (LateInternalGatePrices.genus _),Nat.mul_comm
    (LateInternalGatePrices.genus _ + LateInternalGatePrices.elliptic _)]
  simpa only [v,base,Nat.add_assoc,reportScale,ite_true] using r

def alpha : ℝ := 960/1000
def ceiling (N : ℕ) := ⌊Real.exp (alpha*H N)⌋₊
def primePrice (D N M W : ℕ) := factor D N M W * (1+ceiling N) + 1

theorem bound_prime {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ D M W (i : Fin 5),
      Start.price D N M W (top k N) (schedule k N) i+1 ≤ primePrice D N M W := by
  filter_upwards [eventually_gt_atTop (0:ℕ),BitPrivateChildAllowance.exponential late 1 0,
    LateMainSourceWork.charged late 1 0] with N pos sub c
  intro D M W i
  have le : fee k N i≤ceiling N := by
    unfold fee
    rw [BitPrivateNumberSchedule.top_eq pos]
    exact Nat.le_floor ((charge_within k N 1 0 _ i _ sub).trans (c i _ le_rfl le_rfl le_rfl))
  exact Nat.succ_le_succ ((compare k D N M W i).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left le 1)))

end
end BitYSource.Allowance
set_option linter.hashCommand false in
#print axioms BitYSource.Allowance.bound_prime
