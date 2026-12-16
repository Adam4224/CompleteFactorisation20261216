module

public import LateInternalDepths

@[expose] public section

/-! Astra 6.2. Bit-length stopping bound for the actual high/low limiting main recurrence. -/
noncomputable section
namespace LateRecursiveTerminal
open Filter Real IntegerInputScales FifthWindowCase
open NativeLateMainSchedule LateInternalGeometry
open scoped Topology

theorem halve {k N : ℕ} (late : 15≤k) (time : 200≤timeBits N)
    (high : 100*timeBits N≤threshold N) (e : ℕ) :
    2*excess k N (nextBits k N e)≤excess k N e := by
  by_cases switch : threshold N<e
  · have step := highHalf late (by omega : 1≤timeBits N) (high.trans switch.le)
    have twice : 2*NativeLateMainSchedule.step k N e (61/50)≤e := by
      exact_mod_cast (show (2:ℝ)*(NativeLateMainSchedule.step k N e (61/50):ℝ)≤e by linarith only [step])
    simp only [nextBits,theta,if_pos (show ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from switch),excess]
    omega
  · have cut:=(lowContract (e:=e) late time).1
    have nonneg:=Nat.cast_nonneg (α:=ℝ) (excess k N e)
    simp only [nextBits,theta,if_neg (show ¬⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e from switch)]
    exact_mod_cast (show (2:ℝ)*(excess k N (step k N e (69/20)):ℝ)≤excess k N e by linarith only [cut,nonneg])

theorem terminal {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,
    (∀h,2^h*excess k N (levelBits k N h)≤excess k N (topBits N)) ∧
    ∀h,N.size.size≤h → levelBits k N h=NativeLateMainSchedule.baseBits k N := by
  filter_upwards [reserveReady late] with N ready
  have bound (h : ℕ) : 2^h*excess k N (levelBits k N h)≤excess k N (topBits N) := by
    induction h with
    | zero => simp [levelBits]
    | succ h ih =>
      rw [levelBits,pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (halve late ready.1 ready.2.1 (levelBits k N h))).trans ih
  refine ⟨bound,?_⟩
  intro h fuel
  have init : topBits N≤N.size := (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have small : excess k N (topBits N)<2^h :=
    (Nat.sub_le _ _).trans_lt ((init.trans_lt (Nat.lt_size_self _)).trans_le (Nat.pow_le_pow_right (by decide) fuel))
  have vanish : excess k N (levelBits k N h)=0 := by
    by_contra ne
    have nz:=Nat.mul_le_mul_left (2^h) (Nat.pos_of_ne_zero ne)
    have full:=bound h
    omega
  have bot : NativeLateMainSchedule.baseBits k N≤levelBits k N h := by
    cases h with
    | zero => exact ready.2.2.2.1.le.trans ready.2.2.2.2.1
    | succ _ => exact le_max_left _ _
  unfold excess at vanish
  omega

end LateRecursiveTerminal
set_option linter.hashCommand false in
#print axioms LateRecursiveTerminal.terminal
