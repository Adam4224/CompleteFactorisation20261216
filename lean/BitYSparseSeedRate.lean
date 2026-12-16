module

public import BitYSparseSeed
public import BitYBackendRate

@[expose] public section

namespace BitYSparseSeed
open BitYBackend Filter SparseSolverField
variable {X : ℕ → Type} {a : ℝ} {m : Cost X}

theorem candidates (n : ℕ) : 2^width n ≤ 1+128*n^2 := by
  by_cases pos : 0 < n
  · have h := SparseBitCharges.candidate_slots n pos
    rw [SparseBitSeed.candidate_length] at h
    omega
  · have z : n = 0 := by omega
    subst n
    simp [width]

theorem rate (h : Rate a m) : Rate (2*a) (fun N x => cost (m N x)) := by
  have sign := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.sign
  have count : Rate (2*a) (fun N x => 2^width (m N x)) :=
    (((Rate.c 1).widen sign).add ((Rate.c 128).left h.square)).mono
      (Eventually.of_forall fun _ _ => candidates _)
  have w : Rate 0 (fun N x => width (m N x)) :=
    count.size.mono (Eventually.of_forall fun _ _ => by rw [Nat.size_pow]; omega)
  have base := ((h.size.add (.c 2)).pow (BitYSeed.exp widthFast)).widen sign
  exact (base.add (count.right ((w.add (.c 2)).pow degree))).add ((Rate.c 2).widen sign)

end BitYSparseSeed
set_option linter.hashCommand false in
#print axioms BitYSparseSeed.rate
