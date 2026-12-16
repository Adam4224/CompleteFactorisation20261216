module

public import BitZComplete

@[expose] public section

/-! Integrate the actual physical observation over a fair comparison
word. Every extra length admits the same pathwise comparison. -/
noncomputable section
namespace BitZRecursive
open BitXHeap (Word)
open BitZFrame (nodeFee)
open RecursiveDovetailPrice (weight Answer time)
open FairStoppedSuffix
open FairStoppedSuffix.Reader (uniform uniform_const uniform_suffix)
set_option maxHeartbeats 2400000

variable {p : Program} {e : ℕ}

theorem depth_of_total {α : Type} (r : Reader α) (n : ℕ)
    (h : ∀ w : Word, w.length = n → ∃ x, r.read w = some x) : r.depth ≤ n := by
  induction r generalizing n with
  | done a => exact Nat.zero_le _
  | draw l r il ir =>
    cases n with
    | zero =>
      obtain ⟨x,hx⟩ := h [] rfl
      contradiction
    | succ n =>
      apply Nat.succ_le_succ
      exact max_le (il n (fun w hw => h (false::w) (by simp [hw])))
        (ir n (fun w hw => h (true::w) (by simp [hw])))

def recorded (p : Program) (N : ℕ) (w : Word) : ℝ :=
  match (reader p N.size N).read w with
  | none => 0
  | some (a,_) => time a

def average (p : Program) (N L : ℕ) :=
  uniform L (fun w => ((run p N w).charge : ℝ))

def expected (p : Program) (N : ℕ) := average p N (need N)

theorem lower (p : Program) (N L : ℕ) : 1 ≤ average p N L := by
  apply (uniform_const L 1).symm.le.trans
  exact FairCursorLaw.uniform_mono _ _ _ fun w _ => Nat.one_le_cast.mpr (positive_run p N w)

theorem reader_mean (h : Certified p e) {N L : ℕ} (large : 1 < N) (size : need N ≤ L) :
    uniform L (recorded p N) = (reader p N.size N).mean time := by
  have len : (reader p N.size N).depth ≤ L := by
    apply depth_of_total
    intro w hw
    obtain ⟨a,read,_⟩ := aligned h N.size w (fun _ => false) large le_rfl (size.trans_eq hw.symm)
    exact ⟨_,read⟩
  have obs := uniform_suffix (reader p N.size N) L 0 len (fun a _ => time a)
  simp only [Nat.add_zero,uniform_const] at obs
  refine Eq.trans ?_ obs
  apply congrArg (uniform L)
  funext w
  unfold recorded
  cases (reader p N.size N).read w with
  | none => rfl
  | some v => cases v; rfl

theorem upper (h : Certified p e) {N L : ℕ} (large : 1 < N) (size : need N ≤ L) :
    average p N L ≤ (reader p N.size N).mean time + (weight N * nodeFee p.gate e N.size : ℕ) := by
  let c := weight N * nodeFee p.gate e N.size
  have price (w : Word) (len : w.length = L) :
      ((run p N w).charge : ℝ) ≤ (c:ℝ) + (1:ℝ)*recorded p N w := by
    obtain ⟨a,read,_,le,_⟩ := aligned h N.size w (fun _ => false) large le_rfl (size.trans_eq len.symm)
    rw [recorded,read,one_mul,add_comm]
    change ((run p N w).charge : ℝ) ≤ (a.2:ℝ) + c
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr le
  apply (FairCursorLaw.uniform_mono L _ _ price).trans
  rw [BitEpochCostBudget.uniform_linear,reader_mean h large size,one_mul,add_comm]

end BitZRecursive

set_option linter.hashCommand false in
#print axioms BitZRecursive.upper
