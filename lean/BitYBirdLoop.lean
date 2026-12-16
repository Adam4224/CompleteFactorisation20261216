module

public import BitYBirdStep

@[expose] public section

/-! Bit widths of all materialized squares, and the full outer
recurrence. No callback from one square is stored in its successor. -/
namespace BitYBird
open BitXCode BitXHeap.Tree BitXDet BitYCost

variable {n W K : ℕ} {A : Square n} {f x : T}

def stage (A : Square n) (k : ℕ) := load (BitXDet.iterate A k)

@[simp] theorem stage_zero (A : Square n) : stage A 0 = A := by
  rw [stage,BitXDet.iterate,readback]

theorem stage_succ (A : Square n) (k : ℕ) :
    stage A (k+1) = BitYDet.step A (stage A k) := by
  rw [stage,BitXDet.iterate,readback,BitYDet.step_eq]
  rfl

def width (n W : ℕ) := W+1 + (n*(2+n+(W+1))+1)

theorem stage_width (h : Width A W) (k : ℕ) (hk : k ≤ n) :
    Width (stage A k) (width n W) := by
  let B : ℕ := 2^W
  have input (i j : Fin n) : |A i j| ≤ (B:ℤ) := by
    have le : (A i j).natAbs ≤ B := (Nat.size_le.mp (h i j)).le
    simpa using Int.ofNat_le.mpr le
  intro i j
  have growth := BitXDet.growth A B (by positivity) input k i j
  have cap : (stage A k i j).natAbs ≤ B*(2*n*B)^k := by
    rw [stage]
    apply Int.ofNat_le.mp
    simpa using growth
  have b : B.size = W+1 := Nat.size_pow
  have sz : (2*n*B).size ≤ 2+n+(W+1) := by
    have h1 := BitYArithmetic.size_mul 2 n
    have h2 := BitYArithmetic.size_mul (2*n) B
    have h3 : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [show Nat.size 2 = 2 by decide] at h1
    omega
  have prod := Nat.mul_le_mul hk sz
  have power := BitYArithmetic.size_pow (2*n*B) k
  exact (Nat.size_le_size cap).trans ((BitYArithmetic.size_mul _ _).trans (by unfold width; omega))

def makeStep : T :=
  .app (.lam stepCode) (.mk (.fst (index 1)) (.mk (.snd (index 1)) (.snd .arg)))

def loop : T :=
  let k := T.fst .arg
  let next := T.app (.lam saveBody) (.mk (.fst (index 1)) makeStep)
  .branch k (.snd .arg) (.app .self (.mk (.app predCode k) next))

def stagePrice (n W K : ℕ) :=
  tablePrice n (stepPrice n (width n W) K) + 15*n + 43

theorem loop_counted (h : Reader A f K) (wa : Width A W) (cap : T)
    (i k : ℕ) (lim : i+k ≤ n) (hx : Packed (stage A i) x) :
    ∃ y, Within loop (.pair (.pair (num k) x) (.pair loop (.pair (.pair (num n) f) cap))) y
      (k * stagePrice n W K + 7) ∧ Packed (stage A (i+k)) y := by
  induction k generalizing i x with
  | zero =>
    exact ⟨x,⟨_,by omega,.no (BitYArithmetic.zero (.fst (.fst .env))) (.snd (.fst .env))⟩,hx⟩
  | succ k ih =>
    let env := T.pair (.pair (num (k+1)) x) (.pair loop (.pair (.pair (num n) f) cap))
    let arg := T.pair (num n) (.pair f x)
    let callback := T.pair (.lam entryBody) (.pair arg (.pair stepCode env))
    have context := exact_cost (BitYTrie.frame_counted 1 (.pair (num n) f) (ρ := env) rfl)
    have old : Within (.snd .arg) env x 3 := Within.arg.right
    have step : Within makeStep env callback 18 :=
      .app .lam (context.left.mk (context.right.mk old)) .lam
    have input : Width A (width n W) := fun i j => (wa i j).trans (by unfold width; omega)
    have cb : Reader (BitYDet.step A (stage A i)) callback (stepPrice n (width n W) K) :=
      step_reader h hx input (stage_width wa i (by omega)) (.pair stepCode env)
    obtain ⟨u,eu,hu⟩ := save_counted cb (.pair saveBody env)
    rw [←stage_succ] at hu
    obtain ⟨y,ey,hy⟩ := ih (i+1) (by omega) hu
    rw [show i+1+k = i+(k+1) by omega] at hy
    have cnt : Counted (.fst .arg) env (num (k+1)) 3 := .fst (.fst .env)
    obtain ⟨d,hd,ed⟩ := BitYArithmetic.pred_counted cnt
    rw [Nat.add_sub_cancel] at ed
    have sz : (k+1).size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    rw [Nat.succ_mul]
    refine ⟨y,?_,hy⟩
    refine (Within.positive (exact_cost cnt) (Nat.succ_pos k) (Within.app .self
      ((exact_cost ed).mk (Within.app .lam (context.left.mk step) eu)) ey)).mono ?_
    unfold stagePrice
    omega

end BitYBird

set_option linter.hashCommand false in
#print axioms BitYBird.loop_counted
