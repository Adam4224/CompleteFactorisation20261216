module

public import BitDemandSound

@[expose] public section

/-! Compare the compiled epoch with a padded reference score using
successful paths only. No comparison horizon or average time bound on
failed histories is required. -/
noncomputable section
namespace BitDemand
open FairStoppedSuffix.Reader
open BitEpochCostCutoff BitEpochCostExpansion BitEpochCostClock BitEpochCostBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {α : Type} (p : Plan α) (f : ℕ)

def Fits (w : List Bool) : Prop := ∃ v z c, Done p w v z c ∧ c ≤ f

def score (w : List Bool) : ℝ := if Fits p f w then 1 else 0

theorem exact_score (w : List Bool) :
    event (fun tape => (run step f f (fun _ => p) tape).result.isSome) w = score p f w := by
  have h : (run step f f (fun _ => p) w).result.isSome = true ↔ Fits p f w := by
    rw [Option.isSome_iff_exists]
    exact exists_congr (fun v => success_iff (fun _ => p) w f v)
  exact if_congr h rfl rfl

theorem padded (mount extra n : ℕ) :
    1-(chargedEpoch step f f mount extra (fun _ => p)).fail =
      uniform (n+f) (score p f) := by
  rw [(charge_law step f f mount extra f (fun _ => p) le_rfl).2]
  have sat := BitTimedAttempt.uniform_saturation step f f f n (fun _ => p) le_rfl
    (fun bill => if bill.result.isSome then (1:ℝ) else 0)
  unfold success
  rw [← funext (exact_score p f)]
  exact sat.symm

def loss (ref : List Bool → ℝ) (w : List Bool) : ℝ :=
  if Fits p f w then 0 else ref w

theorem transfer (mount extra n : ℕ) (ref : List Bool → ℝ)
    (bounded : ∀ w, w.length = n+f → ref w ≤ 1) :
    uniform (n+f) ref - uniform (n+f) (loss p f ref) ≤
      1-(chargedEpoch step f f mount extra (fun _ => p)).fail := by
  rw [padded,sub_le_iff_le_add,← uniform_add]
  apply FairCursorLaw.uniform_mono
  intro w len
  by_cases ok : Fits p f w
  · simpa only [score,loss,ite_eq_left ok,add_zero] using bounded w len
  · simp only [score,loss,ite_eq_right ok,zero_add,le_refl]

/-- A union bound for an exceptional set of winning paths. The other
paths can be paid for by the moment of the successful work alone. -/
theorem split_loss (n : ℕ) (ref bad price : List Bool → ℝ)
    (nonneg : ∀ w, w.length = n+f → 0 ≤ ref w ∧ 0 ≤ bad w ∧ 0 ≤ price w)
    (cover : ∀ w, w.length = n+f → 0 < ref w → ref w ≤ bad w ∨
      ∃ v z c, Done p w v z c ∧ ref w * (c:ℝ) ≤ price w) :
    uniform (n+f) (loss p f ref) ≤
      uniform (n+f) bad + uniform (n+f) price / ((f:ℝ)+1) := by
  have pos : (0:ℝ) < f+1 := by positivity
  have linear := uniform_linear (n+f) 0 (((f:ℝ)+1)⁻¹) price
  simp only [zero_add,← div_eq_inv_mul] at linear
  rw [← linear,← uniform_add]
  apply FairCursorLaw.uniform_mono
  intro w len
  obtain ⟨hr,hb,hp⟩ := nonneg w len
  have nn := div_nonneg hp pos.le
  unfold loss
  split
  · exact add_nonneg hb nn
  · next missed =>
    by_cases win : 0 < ref w
    · rcases cover w len win with small | ⟨v,z,c,path,h⟩
      · exact small.trans (le_add_of_nonneg_right nn)
      · have late : f+1 ≤ c := Nat.lt_of_not_ge (fun le => missed ⟨v,z,c,path,le⟩)
        have cost : (f:ℝ)+1 ≤ c := by exact_mod_cast late
        exact le_add_of_nonneg_of_le hb ((le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left cost hr).trans h))
    · exact (le_of_not_gt win).trans (add_nonneg hb nn)

end BitDemand
set_option linter.hashCommand false in
#print axioms BitDemand.transfer
set_option linter.hashCommand false in
#print axioms BitDemand.split_loss
