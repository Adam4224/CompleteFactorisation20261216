module

public import ProbeClassAllowance

@[expose] public section

/-! Astra 6.2. The recurrence used in the harmonic estimate counts a
superset of the bounded positive rational norm-factorization tuples. -/

noncomputable section
namespace ProbeDivisorTuples
open Finset ProbeClassAllowance
open scoped Classical BigOperators NumberField

def Tuples (d X : ℕ) := {a : Fin d → ℕ // (∀ i, 0 < a i) ∧ (∏ i, a i) ≤ X}

private def uncons {d X : ℕ} :
    Tuples (d+1) X ↪ Σ i : Fin X, Tuples d (X / (i.val+1)) where
  toFun a := by
    let as := fun j : Fin d => a.val j.succ
    have headPos := a.property.1 0
    have ha := a.property.2
    rw [Fin.prod_univ_succ] at ha
    have tailPos : 0 < ∏ j, as j := Nat.pos_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun j _ => (a.property.1 j.succ).ne'))
    have prodLe : a.val 0 ≤ a.val 0 * (∏ j, as j) := by
      conv_lhs => rw [← Nat.mul_one (a.val 0)]
      exact Nat.mul_le_mul_left _ tailPos
    have headLe : a.val 0 ≤ X := prodLe.trans ha
    let h : Fin X := ⟨a.val 0 - 1, by omega⟩
    have hv : h.val+1 = a.val 0 := by
      change a.val 0 - 1 + 1 = a.val 0
      omega
    refine ⟨h, ⟨as, fun j => a.property.1 j.succ, ?_⟩⟩
    rw [hv]
    apply (Nat.le_div_iff_mul_le headPos).mpr
    simpa only [as, Nat.mul_comm] using ha
  inj' a b h := by
    have hh := congrArg (fun s : Σ i : Fin X, Tuples d (X/(i.val+1)) => s.1.val) h
    have ht := congrArg (fun s : Σ i : Fin X, Tuples d (X/(i.val+1)) => s.2.val) h
    change a.val 0 - 1 = b.val 0 - 1 at hh
    change (fun j : Fin d => a.val j.succ) = (fun j : Fin d => b.val j.succ) at ht
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => congrFun ht j) i
    have hp := a.property.1 0
    have hq := b.property.1 0
    omega

theorem tuple_embedding (d X : ℕ) : Nonempty (Tuples d X ↪ Fin (tupleCount d X)) := by
  induction d generalizing X with
  | zero =>
    by_cases hX : X = 0
    · subst hX
      exact ⟨⟨fun i => False.elim (by have h := i.property.2; simp at h), by
        intro a b _
        exact False.elim (by have h := a.property.2; simp at h)⟩⟩
    · exact ⟨⟨fun _ => ⟨0, by simp [tupleCount, hX]⟩, fun a b _ =>
        Subtype.ext (funext fun i => i.elim0)⟩⟩
  | succ d ih =>
    let embed (i : Fin X) := (ih (X/(i.val+1))).some
    have card : Fintype.card (Σ i : Fin X, Fin (tupleCount d (X/(i.val+1)))) =
        tupleCount (d+1) X := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, tupleCount, Finset.sum_fin_eq_sum_range]
      exact sum_congr rfl (fun i hi => dif_pos (mem_range.mp hi))
    exact ⟨uncons.trans ((Function.Embedding.sigmaMap (Function.Embedding.refl _) embed).trans
      (Fintype.equivFinOfCardEq card).toEmbedding)⟩

theorem class_bound_of_norm_codes {K : Type*} [Field K] [NumberField K]
    {d X : ℕ} (code : ClassGroup (𝓞 K) ↪ Tuples d X) :
    NumberField.classNumber K ≤ tupleCount d X := by
  exact Fintype.card_le_of_embedding (code.trans (tuple_embedding d X).some) |>.trans_eq (Fintype.card_fin _)

end ProbeDivisorTuples

#print axioms ProbeDivisorTuples.tuple_embedding
#print axioms ProbeDivisorTuples.class_bound_of_norm_codes
