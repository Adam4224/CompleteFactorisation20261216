module

public import BitTapeValidateCalls

@[expose] public section

/-! Physical validation on the original backward support, with the
binary product entered only after a successful field test and mark. -/
namespace BitTape.Validate
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseSequentialTrial (zeroField zeroBinary)
open BitSparseIndexed (keyed multiply)
open Pass (vector weight)

def price (e m c w k : ℕ) := fieldFee e m c w k+markFee m w k+binaryFee e m c w k+m*(w+4)+1

theorem price_le (e m c w k : ℕ) : price e m c w k ≤ 120*(e+m+c+1)*(w+k+3)^2 := by
  unfold price fieldFee markFee binaryFee ProjectTape.price Pass.price
  ring_nf
  omega

variable {m c k w : ℕ}

theorem runs (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code k))
    (hm : m ≤ 2^w) (hc : c ≤ 2^w) :
    let p := prepared w k bw i
    let answer := (BitSparseCost.check bw i z).1
    Runs rule start (setup p (vector w z)) done
      (store p (vector w z) (binary w answer) [] [.bit answer.isSome]) (price (weight bw) m c w k) := by
  dsimp only
  let p := prepared w k bw i
  let v := vector w z
  have field := field_call bw i z hm hc
  rw [check_reply]
  cases f : zeroField (keyed (multiply bw z).1) with
  | false =>
    simp only [f,Bool.false_eq_true,ite_false] at field ⊢
    have stop := reject p v []
    exact (field.trans stop).mono (by simp only [List.length_nil,Nat.zero_add]; unfold price; omega)
  | true =>
    simp only [f,ite_true] at field ⊢
    have marked := mark_call bw i z hm
    cases jn : mark (z.get i) with
    | none =>
      simp only [jn,Option.map_none,Option.isSome_none,Bool.false_eq_true,ite_false,MarkScan.tally] at marked
      rw [Option.bind_none]
      have stop := reject p v []
      exact ((field.trans marked).trans stop).mono (by
        simp only [List.length_nil,Nat.zero_add]; unfold price; omega)
    | some j =>
      have second := binary_call bw i z j hm hc
      simp only [jn,Option.map_some,Option.isSome_some,ite_true,MarkScan.tally,List.append_nil] at marked
      let x := project z j
      have xLength : (vector w (unary x)).length = m*(w+4) := by
        simp [vector,Sparse.output_length,x,Nat.add_assoc]
      cases b : zeroBinary (keyed (multiply bw x).1) with
      | false =>
        dsimp only at second
        change zeroBinary (keyed (multiply bw (project z j)).1) = false at b
        simp only [Option.bind_some,b,Bool.false_eq_true,ite_false] at second ⊢
        have stop := reject p v (vector w (unary x))
        rw [xLength] at stop
        exact (((field.trans marked).trans second).trans stop).mono (by unfold price; omega)
      | true =>
        dsimp only at second
        change zeroBinary (keyed (multiply bw (project z j)).1) = true at b
        simp only [Option.bind_some,b,ite_true] at second ⊢
        have stop := accept p v (vector w (unary x))
        have all := ((field.trans marked).trans second).trans stop
        rw [unary_output] at all
        exact all.mono (by unfold price; omega)

theorem halts (bw : Table c (List (Fin m))) (i : Fin m) (z : Table m (Code k))
    (hm : m ≤ 2^w) (hc : c ≤ 2^w) (cursor : ℕ) (stream : Stream) :
    let p := prepared w k bw i
    let answer := (BitSparseCost.check bw i z).1
    (compile rule done).Halts stream (enter start (setup p (vector w z)) cursor)
      (enter done (store p (vector w z) (binary w answer) [] [.bit answer.isSome]) cursor)
      (2*price (weight bw) m c w k) :=
  (runs bw i z hm hc).halts stopped cursor stream

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.Validate
#print axioms BitTape.Validate.halts
#print axioms BitTape.Validate.price_le
