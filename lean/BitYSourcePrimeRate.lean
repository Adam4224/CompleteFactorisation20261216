module

public import BitYSourcePrimeBound
public import BitYSourceGeometry
public import BitReachedDescentCharge

@[expose] public section

/-! The launch charge absorbs the entire execution allowance.
All entry widths are uniform over the family parameter. -/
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

variable {X : ℕ→Type} {m w : Cost X}
open BitYArithmetic (powStepCost)
open BitYSource.Climb (testMax)
open BitReachedDescentCharge (perLaunchBudget)

theorem ceiling_rate : Rate alpha (fun N (_:X N)=>ceiling N) := by
  refine ⟨by unfold alpha; norm_num,fun η pos=>?_⟩
  filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N h
  intro _
  exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pos.le) h))

theorem factor_rate (D : ℕ) (inM : Rate 0 m) (inW : Rate 0 w) :
    Rate 0 (fun N x=>factor D N (m N x) (w N x)) := by
  let c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have m₁ := inM.add (c 1)
  have p : Rate 0 (fun N x=>m N x*powStepCost (m N x+1)) :=
    inM.left (((c 2).left (m₁.left (((c 64).left m₁).add (c 60)))).add (c 77))
  have t : Rate 0 (fun N x=>testMax N (m N x)) :=
    (p.add ((c 38).left (((c 3).left b).add (c 1)))).add (c 56)
  have o : Rate 0 (fun N x=>overhead N (m N x)) :=
    ((((c 100).left inM).add ((c 100).left b)).add ((c 2).left p)).add (c 2000)
  have r : Rate 0 (fun N x=>overhead₀ N (m N x)) := by
    have toll₀ := ((c 2).left t).add (c 100)
    have move₀ := (((c 2).left t).add ((c 100).left b)).add (c 1000)
    exact ((((toll₀.add inM).add ((c 15).left b)).add (c 300)).add move₀).add o
  have s : Rate 0 (fun N x=>setup N (m N x)) :=
    (((((c 100).left b).add ((c 100).left inM)).add (c 1500)).add
      (BitYFlagGates.slope_rate (inM.add inM))).add o
  have room := (((c 15).left inM).add ((c 10).left b)).add (c 12)
  exact (((Choose.cost_rate.add (c 135)).add s).add (Rank.base_rate D false room inW)).add
    (r.add (Rank.base_rate D true room inW))

theorem prime_rate (D : ℕ) (inM : Rate 0 m) (inW : Rate 0 w) :
    Rate alpha (fun N x=>primePrice D N (m N x) (w N x)) := by
  have h := ceiling_rate (X:=X)
  have one := (Rate.c (X:=X) 1).widen h.sign
  exact ((factor_rate D inM inW).left (one.add h)).add one

def whole (D N M : ℕ) :=
  BitYSource.fee N (2^M) (2^M) (primePrice D N (Forms.room M) (short N)) (BitYSparse.mainWord N)

theorem whole_rate (D : ℕ) (inM : Rate 0 m) : Rate alpha (fun N x=>whole D N (m N x)) := by
  have bits : Rate 0 (fun N x=>(2^m N x:ℕ).size) := by
    simp only [Nat.size_pow]
    exact inM.add (Rate.c 1)
  exact fee_rate (u:=fun N x=>2^m N x) (v:=fun N x=>2^m N x) bits bits
    (prime_rate D (Forms.room_rate inM) short_rate) (.small BitYSparse.Small.main)

theorem launch_cap (D : ℕ) (inM : Rate 0 m) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, whole D N (m N x) ≤ perLaunchBudget N := by
  filter_upwards [(whole_rate D inM).bound (1/2000) (by norm_num)] with N paid
  intro x
  apply Nat.cast_le (α:=ℝ) |>.mp
  have h := paid x
  rw [show alpha+(1/2000:ℝ)=1921/2000 by unfold alpha; norm_num] at h
  exact h.trans (Nat.le_ceil _)

theorem fee_le {Q r : ℕ} (hq : Q.size≤M) (hr : r.size≤M) :
    BitYSource.fee N Q r (primePrice D N (Forms.room M) (short N)) (BitYSparse.mainWord N)
      ≤ whole D N M := by
  unfold whole BitYSource.fee checkFee
  rw [Nat.size_pow]
  gcongr <;> omega

end
end BitYSource.Allowance
set_option linter.hashCommand false in
#print axioms BitYSource.Allowance.launch_cap
