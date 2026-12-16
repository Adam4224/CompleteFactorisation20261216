module

public import BitTapePassPorts
public import BitTapeMerge
public import BitTapeRadix
public import BitTapeReduceRun

@[expose] public section

/-! Join an ordered stream, append a prepared copy of the zero rows,
radix-sort the results, then reduce in reverse order. -/
namespace BitTape.Pass
open SparseSequentialJoin (merge)
variable {w k : ℕ}

def firstFee (e n a b w k : ℕ) := (e+n+1)*(10*(w+k)+30) + 1 + (2*a+3*b+4)
def lastFee (w r s n : ℕ) := (w*(3*r+3)+1) + 1 + (6*s+5*n+2)

theorem generate {es : List (ℕ×ℕ)} {xs : List Row} (seed : L)
    (edges : ∀ e∈es,e.1<2^w) (values : ∀ x∈xs,x.1<2^w ∧ x.2.length≤k) :
    let e := Merge.support w es
    let v := output w xs
    let temp := input w (merge (es.length+xs.length) es xs)
    Runs produce (.inl .start) (store e v seed []) (.inr .done)
      (store e v seed (temp ++ seed))
      (firstFee es.length xs.length temp.length seed.length w k) := by
  intro e v temp
  have a := (Merge.run edges values).wire joinPort (store e v seed [])
  have b := (Pad.runs temp seed).wire padPort (store e v seed [])
  simp only [join_store,e,v] at a
  simp only [pad_store,e,v] at b
  exact a.follow (joinPort.stopped Merge.stopped) b

theorem gather (e v z : L) (xs : List Row) (fit : Reduce.Fit w k (radix w xs)) :
    Runs collect (.inl .start) (store e v z (input w xs)) (.inr .done)
      (store e v z (output w (Reduce.squash (radix w xs))))
      (lastFee w (input w xs).length (output w (radix w xs)).length (radix w xs).length) := by
  have a := (StableRadix.runs_sharp w xs).wire sortPort (store e v z [])
  have b := (Reduce.run fit).wire sumPort (store e v z [])
  simp only [sort_store] at a
  simp only [sum_store] at b
  exact a.follow (sortPort.stopped StableRadix.stopped) b

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.Pass
#print axioms BitTape.Pass.generate
#print axioms BitTape.Pass.gather
#print axioms BitTape.Pass.finite
