module

public import BitTapeMergeCompare

@[expose] public section

/-! Fixed-length key encoding is faithful on its specified range. -/
namespace BitTape.Merge

theorem high_inj_aux {i j w : ℕ} (h : high i w=high j w) (q : i/2^w=j/2^w) : i=j := by
  induction w with
  | zero => simpa using q
  | succ w ih =>
    rw [high_succ,high_succ] at h
    obtain ⟨bit,tail⟩ := List.cons.inj h
    apply ih tail
    rw [quotient,quotient j,q,bit]

theorem high_inj {i j w : ℕ} (hi : i<2^w) (hj : j<2^w) (h : high i w=high j w) : i=j :=
  high_inj_aux h ((Nat.div_eq_of_lt hi).trans (Nat.div_eq_of_lt hj).symm)

theorem low_inj {i j w : ℕ} (hi : i<2^w) (hj : j<2^w) (h : low i w=low j w) : i=j :=
  high_inj hi hj (congrArg List.reverse h)

end BitTape.Merge
#print axioms BitTape.Merge.high_inj
