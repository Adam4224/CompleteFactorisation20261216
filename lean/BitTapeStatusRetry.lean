module

public import BitTapeStatusTag

@[expose] public section

/-! A single binary-retry machine for each program, status port and
entry control. The trial deadline n counts only unwrapped transitions.
The binary clock contains n+1, including the final status read. -/
noncomputable section
namespace BitTape.Status
open MeasureTheory BitZFair
open scoped ENNReal
variable {I Q : Type}
abbrev Outer (I Q : Type) := BinaryWatch.Outer I (Q ⊕ Bool)
def initial (x : State I Cell Q) (n p : ℕ) :=
  (BinaryWatch.start (enterTag x) (n+1)).offset p

def output (y : State I Cell Q) (n b : ℕ) : Outer I Q :=
  (BinaryWatch.finish (⟨.inr true,y.tapes,y.cursor⟩ : Tagged I Q) (n+1)).offset b

def port (i : I) : BinaryWatch.Stack I := .inl (.inl i)
theorem output_tape (y : State I Cell Q) (n b : ℕ) (i : I) :
    (output y n b).tapes (port i) = y.tapes i := rfl
theorem output_cursor (y : State I Cell Q) (n b : ℕ) :
    (output y n b).cursor = b+y.cursor := rfl

variable (M : Machine I Cell Q) (i : I)
def machine (start : Q) := BinaryWatch.machine (tag M i) accept (some (.inl start))

variable (x : State I Cell Q) (n : ℕ)

theorem success :
    Retry.success (tag M i) accept (enterTag x) (n+1) = law.real (win M i x n) := by
  unfold Retry.success
  exact congrArg law.real (Set.ext fun w => win_iff M i x w n)

theorem measurable_win : MeasurableSet (win M i x n) := by
  have e := Retry.good_measurable (tag M i) accept (enterTag x) (n+1)
  have eq : {w | Retry.good (tag M i) accept (enterTag x) (n+1) w} = win M i x n :=
    Set.ext fun w => win_iff M i x w n
  rwa [←eq]

theorem ticks (w : Stream) :
    Watch.ticks (tag M i) w (enterTag x) (n+1) ≤ Watch.ticks M w x n+1 := by
  rcases Watch.ticks_exit M w x n with e|e
  · apply Watch.ticks_min
    rw [after,e,ite_eq_left rfl]
    rfl
  · rw [e]
    exact Watch.ticks_le _ _ _ _

theorem mean :
    ((tag M i).meanCap (enterTag x) (n+1)).toReal ≤ (M.meanCap x n).toReal+1 := by
  have h : (tag M i).meanCap (enterTag x) (n+1) ≤ M.meanCap x n+1 := by
    calc
      _ ≤ ∫⁻ w,M.truncated x n w+1 ∂law := by
        apply lintegral_mono
        intro w
        unfold Machine.truncated
        simpa only [Nat.cast_add,Nat.cast_one] using
          (Nat.cast_le (α:=ℝ≥0∞)).mpr (ticks M i x n w)
      _ = _ := by rw [lintegral_add_left (M.truncated_measurable x n),
                      lintegral_const,measure_univ,mul_one]; rfl
  have a := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨M.meanCap_ne_top x n,by simp⟩) h
  simpa only [ENNReal.toReal_add (M.meanCap_ne_top x n) (by simp : (1:ℝ≥0∞) ≠ ∞),
    ENNReal.toReal_one] using a

theorem actual (zero : x.cursor=0) (p : ℕ) (w : Stream) (u : ℕ)
    (hit : (machine M i x.control).stop
      ((machine M i x.control).after (initial x n p) u w).control=true) :
    ∃ b≥p, ∃ y, M.Halts (Fair.drop b w) x y n ∧ (y.tapes i).head=some (.bit true) ∧
      (machine M i x.control).after (initial x n p) u w = output y n b := by
  obtain ⟨b,bp,z,ret,a,eq⟩ :=
    BinaryRetry.actual (tag M i) accept (enterTag x) (n+1) zero p w u hit
  obtain ⟨y,r,h,e⟩ := untag M i x _ ret a
  refine ⟨b,bp,y,r,h,eq.trans ?_⟩
  rw [e,close,show flagged y i=true by simp [flagged,h]]
  rfl

variable (zero : x.cursor=0) {q : ℝ} (pos : 0<q) (ok : q≤law.real (win M i x n))
include zero pos ok

theorem summary (p : ℕ) :
    let R := machine M i x.control
    let init := initial x n p
    law (R.terminates init)=1 ∧ R.expected init ≠ ∞ ∧
      (R.expected init).toReal ≤ (26*(M.meanCap x n).toReal+8*(n+1).size+29)/q := by
  obtain ⟨a,b,c⟩ := BinaryRetry.summary (tag M i) accept (enterTag x) (n+1)
    zero pos (by rw [success];exact ok) p
  refine ⟨a,b,c.trans (div_le_div_of_nonneg_right ?_ pos.le)⟩
  linarith [mean M i x n]

theorem success_ae (p : ℕ) :
    ∀ᵐ w ∂law, ∃ b≥p, ∃ y, M.Halts (Fair.drop b w) x y n ∧
      (y.tapes i).head=some (.bit true) ∧
      ∃ d, (machine M i x.control).Halts w (initial x n p) (output y n b) d := by
  filter_upwards [BinaryRetry.success_ae (tag M i) accept (enterTag x) (n+1)
    zero pos (by rw [success];exact ok) p] with w hw
  obtain ⟨b,bp,z,ret,a,d,r⟩ := hw
  obtain ⟨y,hy,h,e⟩ := untag M i x _ ret a
  rw [e,close,show flagged y i=true by simp [flagged,h]] at r
  exact ⟨b,bp,y,hy,h,d,r⟩

theorem fresh (p : ℕ) {S : Set Stream} (hs : MeasurableSet S) :
    law ((machine M i x.control).returnsTail (initial x n p) (fun _ => Set.univ) S)=law S :=
  Machine.fair_suffix _ _ (summary M i x n zero pos ok p).1 hs

end BitTape.Status
#print axioms BitTape.Status.summary
#print axioms BitTape.Status.actual
#print axioms BitTape.Status.success_ae
