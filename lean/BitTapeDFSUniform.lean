module

public import BitTapeDFS
public import BitZDenominator
public import LateInternalOverhead

@[expose] public section

/-! Uniformize eventual node bounds over every cofactor. The finite
initial segment requires no monotonicity of the splitter's running time. -/
noncomputable section
namespace BitTape.DFS
open MeasureTheory BitZFair Filter Real IntegerInputScales
open scoped ENNReal
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def Total (B : Node) := ∀ n,1<n → ∃ e : ℝ≥0∞,e≠∞ ∧ RunsNode B n e
def Growth (B : Node) (c : ℝ) := ∀ δ : ℝ,0<δ →
  ∀ᶠ n : ℕ in atTop,RunsNode B n (ENNReal.ofReal (exp ((c+δ)*H n)))

variable {B : Node} {N n : ℕ} {c : ℝ}

theorem RunsNode.mono {a b : ℝ≥0∞} (h : RunsNode B n a) (le : a≤b) : RunsNode B n b :=
  ⟨h.1,h.2.trans le⟩

theorem Total.envelope (all : Total B) (m : ℕ) :
    ∃ C : ℝ,0<C ∧ NodeBound B m (ENNReal.ofReal C) := by
  induction m with
  | zero => exact ⟨1,zero_lt_one,by intro n hn le;omega⟩
  | succ m ih =>
    obtain ⟨C,pos,h⟩ := ih
    by_cases big : 1 < m+1
    · obtain ⟨e,ne,b⟩ := all (m+1) big
      refine ⟨max C e.toReal,lt_of_lt_of_le pos (le_max_left _ _),?_⟩
      intro n large le
      rcases lt_or_eq_of_le le with lt|rfl
      · exact (h n large (by omega)).mono (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · apply b.mono
        exact (ENNReal.ofReal_toReal ne).symm.le.trans
          (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · exact ⟨C,pos,by intro n hn le;omega⟩

theorem H_mono :
    ∀ᶠ n : ℕ in atTop,∀ N≥n,H n≤H N := by
  obtain ⟨m,h⟩ := eventually_atTop.mp BitZDenominator.scale
  filter_upwards [eventually_ge_atTop m,geometry,eventually_gt_atTop (1:ℕ)] with n hn g big
  intro N le
  rw [h n hn,h N (hn.trans le)]
  have one : 1<(n:ℝ) := by exact_mod_cast big
  have lp := log_pos one
  have ln := log_le_log (zero_lt_one.trans one) (show (n:ℝ)≤N by exact_mod_cast le)
  have lln := log_le_log lp ln
  have llp : 0 ≤ log (log (n:ℝ)) := zero_le_one.trans g.2.1
  exact mul_le_mul (Real.rpow_le_rpow lp.le ln (by norm_num))
    (Real.rpow_le_rpow llp lln (by norm_num)) (by positivity)
    (Real.rpow_nonneg (lp.le.trans ln) _)

theorem uniform (all : Total B) (growth : Growth B c) (nn : 0≤c) {δ : ℝ} (pos : 0<δ) :
    ∀ᶠ N : ℕ in atTop,NodeBound B N (ENNReal.ofReal (exp ((c+δ)*H N))) := by
  obtain ⟨m,h⟩ := eventually_atTop.mp ((growth δ pos).and H_mono)
  obtain ⟨C,pC,small⟩ := all.envelope m
  filter_upwards [LateInternalOverhead.polynomial (c+δ) C (by linarith) pC 0] with N high
  rw [pow_zero,mul_one] at high
  intro n large le
  rcases le_total n m with lo|hi
  · exact (small n large lo).mono (ENNReal.ofReal_le_ofReal high)
  · exact (h n hi).1.mono (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((h n hi).2 N le) (by positivity))))

private theorem expected_one {I Q : Type} (M : Machine I Cell Q) (x : State I Cell Q)
    (ne : M.stop x.control=false) : 1 ≤ M.expected x := by
  calc
    1 = ∫⁻ _ : Stream,(1:ℝ≥0∞) ∂law := by simp
    _ ≤ M.expected x := by
      apply lintegral_mono
      intro w
      apply le_iSup_of_le 1
      change 1 ≤ (Watch.ticks M w x 1:ℝ≥0∞)
      have le : 1≤Watch.ticks M w x 1 := by
        by_contra! lt
        have z := Watch.ticks_early M w x lt
        rw [show Watch.ticks M w x 1=0 by omega] at z
        exact Bool.false_ne_true (ne.symm.trans z)
      exact_mod_cast le

theorem lower (B : Node) (N p : ℕ) :
    1 ≤ (controller B).expected (initial B N p) := by
  apply expected_one
  change decide ((program B).start=(program B).done)=false
  exact decide_eq_false (by nofun)

def mean (B : Node) (p N : ℕ) := ((controller B).expected (initial B N p)).toReal

theorem Total.complete (all : Total B) (large : 1<N) (p : ℕ) :
    law ((controller B).terminates (initial B N p))=1 ∧
    (controller B).expected (initial B N p) ≠ ∞ ∧
    1 ≤ mean B p N ∧
    (∀ᵐ w ∂law,∃ ps c k, Factors N ps ∧ (controller B).Halts w
        (initial B N p) (finalState B N ps c) k) ∧
    ∀ w y k, (controller B).Halts w (initial B N p) y k →
      ∃ ps c, Factors N ps ∧ y=finalState B N ps c := by
  obtain ⟨C,_,h⟩ := all.envelope N
  have finite : (controller B).expected (initial B N p) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (expected h large p)
    unfold limit bill
    finiteness
  have lo := ENNReal.toReal_mono finite (lower B N p)
  rw [ENNReal.toReal_one] at lo
  exact ⟨terminates h large p,finite,lo,success_ae h large p,fun _ _ _ halt => actual h large halt⟩

end BitTape.DFS
#print axioms BitTape.DFS.Total.complete
#print axioms BitTape.DFS.uniform
