module

public import FairStoppedSuffix
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Astra 6.2. Retry a bounded epoch on the very next unused bit.
The price and the outcome of a single epoch may be correlated. -/
namespace FairEpochRestarts
open FairStoppedSuffix Reader
variable {α : Type*}

abbrev Attempt (α : Type*) := Option α × ℕ

def repeatEpoch (epoch : Reader (Attempt α)) : ℕ→Reader (Attempt α)
  | 0 => .done (none,0)
  | r+1 => epoch.bind fun a=>
      match a.1 with
      | some _ => .done a
      | none => (repeatEpoch epoch r).bind fun b=>.done (b.1,a.2+b.2)

def missed (a : Attempt α) : ℝ := if a.1.isSome then 0 else 1
def cost (a : Attempt α) : ℝ := (a.2:ℝ)

noncomputable def charge : ℕ→ℝ→ℝ→ℝ
  | 0,_,_ => 0
  | r+1,q,c => c+q*charge r q c

theorem failed (epoch : Reader (Attempt α)) (n : ℕ) :
    (repeatEpoch epoch n).mean missed=(epoch.mean missed)^n := by
  induction n with
  | zero => simp [repeatEpoch,mean,missed]
  | succ n ih =>
    rw [repeatEpoch,mean_bind]
    have eq (a : Attempt α) :
        (match a.1 with
          | some _ => Reader.done a
          | none => (repeatEpoch epoch n).bind (fun b=>.done (b.1,a.2+b.2))).mean missed =
        missed a*(epoch.mean missed)^n := by
      cases h : a.1 with
      | some d => simp [mean,missed,h]
      | none =>
        simp only [mean_bind,mean]
        change (repeatEpoch epoch n).mean missed=missed a*_
        rw [ih]
        simp [missed,h]
    simp_rw [eq]
    rw [mean_mul,pow_succ']

theorem spent (epoch : Reader (Attempt α)) (n : ℕ) :
    (repeatEpoch epoch n).mean cost=charge n (epoch.mean missed) (epoch.mean cost) := by
  induction n with
  | zero => simp [repeatEpoch,mean,cost,charge]
  | succ n ih =>
    rw [repeatEpoch,mean_bind]
    let remaining := charge n (epoch.mean missed) (epoch.mean cost)
    have eq (a : Attempt α) :
        (match a.1 with
          | some _ => Reader.done a
          | none => (repeatEpoch epoch n).bind (fun b=>.done (b.1,a.2+b.2))).mean cost =
        cost a+missed a*remaining := by
      cases h : a.1 with
      | some d => simp [mean,cost,missed,h]
      | none =>
        simp only [mean_bind,mean,cost,Nat.cast_add]
        rw [mean_add,mean_const]
        change _ + (repeatEpoch epoch n).mean cost=_
        rw [ih]
        simp [missed,h,remaining]
    simp_rw [eq]
    rw [mean_add,mean_mul]
    rfl

theorem series (n : ℕ) (q c : ℝ) :
    charge n q c = ∑ i∈Finset.range n,q^i*c := by
  induction n with
  | zero => simp [charge]
  | succ n ih =>
    rw [charge,ih,Finset.sum_range_succ']
    simp only [pow_succ',mul_assoc,←Finset.mul_sum,pow_zero,one_mul]
    ring

theorem expected (epoch : Reader (Attempt α)) (nonnegative : 0≤epoch.mean missed)
    (succeeds : epoch.mean missed<1) :
    Filter.Tendsto (fun n=>(repeatEpoch epoch n).mean cost) Filter.atTop
      (nhds (epoch.mean cost / (1-epoch.mean missed))) := by
  have s := (hasSum_geometric_of_lt_one nonnegative succeeds).mul_right (epoch.mean cost)
  have lim := s.tendsto_sum_nat
  simpa only [spent,series,div_eq_inv_mul] using lim

end FairEpochRestarts
