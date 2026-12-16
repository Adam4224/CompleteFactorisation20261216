module

public import EllipticSecondarySmall
public import EllipticSecondaryCentral

@[expose] public section

/-! Astra 6.2. Both printed elliptic triple-count estimates follow
from the two weighted class estimates, without a separate Hasse input. -/
noncomputable section
namespace EllipticWeightedTriples
open FastEllipticWeightedSource FastEllipticPublished GuardedEllipticProbability GuardedEllipticTrial
open scoped Classical
def constant (ct cs : ℝ) := min (ct/4) (min (cs/8) (((2+8/cs)^3)⁻¹))
theorem published {ct cs : ℝ} (tp : 0<ct) (sp : 0<cs) (source : WeightedClasses ct cs) :
    0<constant ct cs ∧ PublishedTriples (constant ct cs) := by
  have big : 0<2+8/cs := by positivity
  have left : constant ct cs≤ct/4:=min_le_left _ _
  have secondary : constant ct cs≤cs/8 := (min_le_right _ _).trans (min_le_left _ _)
  have small : constant ct cs≤((2+8/cs)^3)⁻¹:=(min_le_right _ _).trans (min_le_right _ _)
  have cp : 0<constant ct cs := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨cp,⟨fun p _ p3 S hs=>EllipticSecondaryCentral.target cp left source p p3 S hs,?_⟩⟩
  intro q inst q3 r pr
  by_cases room : 2+8/cs≤(q:ℝ)
  · exact (mul_le_mul_of_nonneg_right secondary (by positivity)).trans
      (EllipticSecondaryMass.large sp source q3 r pr room)
  have one : 1≤Nat.card {t : Draw (ZMod q) // SecondGood r t} := by
    by_cases eleven : 11≤q
    · exact EllipticSecondaryCentral.exists_triple tp source q eleven r pr
    have qr := inst.out
    have four : ¬Nat.Prime 4 := by decide
    have six : ¬Nat.Prime 6 := by decide
    have eight : ¬Nat.Prime 8 := by decide
    have nine : ¬Nat.Prime 9 := by decide
    have ten : ¬Nat.Prime 10 := by decide
    have q10 : q≤10 := by omega
    have choices : q=5 ∨ q=7 := by interval_cases q <;> simp_all
    rcases choices with rfl|rfl
    · exact EllipticSecondarySmall.five r pr
    · exact EllipticSecondarySmall.seven r pr
  calc constant ct cs*(q:ℝ)^3 ≤ ((2+8/cs)^3)⁻¹*((2+8/cs)^3) :=
         mul_le_mul small (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_not_ge room) 3)
           (by positivity) (by positivity)
       _ = (1:ℝ) := inv_mul_cancel₀ (pow_pos big 3).ne'
       _ ≤ _ := by exact_mod_cast one
end EllipticWeightedTriples
#print axioms EllipticWeightedTriples.published
