module

public import BitYPreScale

@[expose] public section

/-! The dimensions of the genus-two Sylvester matrices are fixed.
Their entries and determinant are evaluated using bounded binary residues. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible
open BitCantorDenseCoefficients (Dense coeff)
open scoped BigOperators

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem determinant_fast (ctx : Modulus e w n) (d : ℕ)
    (m : ∀ s, Matrix (Fin d) (Fin d) (ZMod (n s)))
    (entries : ∀ i j, Coeff e w n (fun s => m s i j)) :
    Coeff e w n (fun s => BitCantorDenseSetup.determinant d (m s)) := by
  induction d with
  | zero => exact Coeff.one ctx
  | succ d ih =>
    let term := fun (j : Fin (d+1)) s =>
      (-1 : ZMod (n s))^j.val * m s 0 j *
        BitCantorDenseSetup.determinant d ((m s).submatrix Fin.succ j.succAbove)
    have negOne := Coeff.neg ctx (Coeff.one ctx)
    have each (j) : Coeff e w n (term j) :=
      Coeff.mul ctx (Coeff.mul ctx (Coeff.pow ctx negOne j.val) (entries 0 j))
        (ih (fun s => (m s).submatrix Fin.succ j.succAbove) (fun i k => entries i.succ (j.succAbove k)))
    refine ⟨(Coeff.sum ctx term each).fast.output_eq (fun s => congrArg (residue (n s)) ?_)⟩
    unfold BitCantorDenseSetup.determinant
    exact List.sum_ofFn.symm

theorem derivative_coeff_fast (ctx : Modulus e w n) {p : ∀ s, Dense (ZMod (n s))}
    (v : Vector e w n p) (i : ℕ) :
    Coeff e w n (fun s => coeff (BitCantorDenseSetup.derivative (p s)) i) := by
  have c := Coeff.mul ctx (Coeff.ofNat ctx (Num.const (i+1))) (v.coeff_at ctx (i+1))
  refine ⟨c.fast.output_eq (fun s => congrArg (residue (n s)) ?_)⟩
  rw [← BitCantorDenseCoefficients.coeff_eq (BitCantorDenseSetup.derivative (p s)) i,
    BitCantorDenseSetup.derivative_eq,Polynomial.coeff_derivative,
    BitCantorDenseCoefficients.coeff_eq] <;> simp only [Nat.cast_add,Nat.cast_one,mul_comm]

theorem resultant_fast (ctx : Modulus e w n) (d k : ℕ) {p q : ∀ s, Dense (ZMod (n s))}
    (cp : ∀ i : ℕ, Coeff e w n (fun s => coeff (p s) i))
    (cq : ∀ i : ℕ, Coeff e w n (fun s => coeff (q s) i)) :
    Coeff e w n (fun s => BitCantorDenseSetup.resultant d k (p s) (q s)) := by
  apply determinant_fast ctx (k+d) (fun s => BitCantorDenseSetup.sylvester d k (p s) (q s))
  intro i j
  induction j using Fin.addCases with
  | left c =>
    simp only [BitCantorDenseSetup.sylvester,Fin.addCases_left]
    by_cases h : c.val ≤ i.val
    · simpa only [ite_eq_left h] using cp (i.val-c.val)
    · simpa only [ite_eq_right h] using Coeff.zero ctx
  | right c =>
    simp only [BitCantorDenseSetup.sylvester,Fin.addCases_right]
    by_cases h : c.val ≤ i.val
    · simpa only [ite_eq_left h] using cq (i.val-c.val)
    · simpa only [ite_eq_right h] using Coeff.zero ctx

end BitYPre
