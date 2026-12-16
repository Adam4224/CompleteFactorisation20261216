module

public import BitTapeMergeWalk
public import BitTapeMergeWidth
public import BitTapeCompile

@[expose] public section

/-! A uniform six-tape merge. Both inputs survive unchanged, the
result is ready for destination radix sorting, and the fair cursor
is preserved. No precondition on the order of the streams is needed
for the execution theorem. -/
namespace BitTape.Merge
open SparseSequentialJoin (merge)
variable {w b : ℕ} {es : List (ℕ×ℕ)} {xs : List Row}

theorem run (edges : ∀ e∈es, e.1<2^w) (values : ∀ x∈xs, x.1<2^w ∧ x.2.length≤b) :
    Runs rule .start (setup (support w es) (output w xs) [])
      .done (setup (support w es) (output w xs)
        (input w (merge (es.length+xs.length) es xs)))
      ((es.length+xs.length+1)*(10*(w+b)+30)) := by
  have h := walk le_rfl edges values [] [] []
  exact h.mono (by
    rw [Nat.succ_mul (es.length+xs.length)]
    unfold perRound
    simp only [List.length_nil]
    omega)

theorem halts (edges : ∀ e∈es, e.1<2^w) (values : ∀ x∈xs, x.1<2^w ∧ x.2.length≤b)
    (p : ℕ) (r : Stream) :
    (compile rule .done).Halts r
      (enter .start (setup (support w es) (output w xs) []) p)
      (enter .done (setup (support w es) (output w xs)
        (input w (merge (es.length+xs.length) es xs))) p)
      (2*((es.length+xs.length+1)*(10*(w+b)+30))) :=
  (run edges values).halts stopped p r

end BitTape.Merge
#print axioms BitTape.Merge.run
#print axioms BitTape.Merge.halts
