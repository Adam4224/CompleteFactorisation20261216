module

public import BitYReconstructSequence

@[expose] public section

/-! Accounting for strict arithmetic blocks. The operation receipts
keep the individual debits factored until the blocks are joined. -/
namespace BitYReconstruct
open BitXCode BitYCost

variable {p finish ρ σ x y : T} {ps : List T} {i W fee extra : ℕ}

inductive MeteredBinds (W : ℕ) : List T → T → T → T → ℕ → ℕ → Prop where
  | nil {finish ρ : T} : MeteredBinds W [] finish ρ ρ 0 0
  | cons {p finish ρ σ x : T} {ps : List T} {debit i rest j : ℕ}
      (value : Within p ρ x (W*debit+i))
      (later : MeteredBinds W ps finish (push x (sequence ps finish) ρ) σ rest j) :
      MeteredBinds W (p::ps) finish ρ σ (debit+rest) (i+j+2)

theorem MeteredBinds.run (h : MeteredBinds W ps finish ρ σ fee extra)
    (out : Within finish σ y i) : Within (sequence ps finish) ρ y (W*fee+extra+i) := by
  induction h with
  | nil =>
    simpa only [sequence,Nat.mul_zero,Nat.zero_add] using out
  | @cons p finish ρ σ x ps debit j rest k value later ih =>
    have e := Within.app Within.lam value (ih out)
    exact e.mono (by rw [Nat.mul_add]; omega)

theorem metered_mono {p ρ x : T} {F price old overhead rest : ℕ}
    (h : Within p ρ x (old*price+overhead)) (smaller : old≤F) (space : overhead≤rest) :
    Within p ρ x (F*price+rest) :=
  h.mono (Nat.add_le_add (Nat.mul_le_mul_right _ smaller) space)

end BitYReconstruct
