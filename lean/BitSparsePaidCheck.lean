module

public import BitSparsePaidValidation

@[expose] public section

/-! Astra 6.2. Emit the dependency only after the marked coordinate test
and the final binary sparse multiplication on that coordinate. -/
namespace BitSparsePaidCheck
open BitSparsePaidFold
open BitSparseCorePrice (Packed Vector unpack decodeVector)
open BitSparseIndexed (tabulate keyed)
open SparseSupportTranspose (Table)
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Budget (m c S w : ℕ) :=
  (S*(8*(w+1)+3)+c*(w+1)+4*c)+(c*(8*(w+1)+3)+1)+8*(w+1)+
    (w*(3+3)+1)+(m*3+4*m)+(S*6+c+4*c)+(c*(2+3)+1)+6*m+32

def check {m c w : ℕ} (bw : Table c (List (Fin m))) (i : Fin m) (z : Vector m w) :
    Paid (BitSparseCorePrice.check bw i z).1
      (Budget m c (SparseSequentialProducts.edges bw.get).length w) := by
  let a := BitSparsePaidVector.matrix bw z
  let field := BitSparsePaidValidation.fieldZero a.value
  let mark := BitSparsePaidScan.zero (z.get i)
  have ha := a.fits
  have hf := field.fits
  have hm := mark.fits
  by_cases go : field.value && !mark.value
  · have test : SparseSequentialTrial.zeroField (keyed (decodeVector (BitSparseCorePrice.applyMatrix bw z).1)) &&
        !SparseRecoveryCodec.isZeroCode (unpack (z.get i)) := by
      simpa only [field.agrees,a.agrees,mark.agrees] using go
    let bit := BitSparsePaidValidation.find
      (fun j : Fin w=>charge (decide (unpack (z.get i) j=1)) 3) (List.finRange w)
    have hb := bit.fits
    simp only [List.length_finRange] at hb
    match hit : bit.value with
    | none =>
      refine ⟨none,a.work+field.work+mark.work+bit.work+8,?_,?_⟩
      · simp only [BitSparseCorePrice.check,if_pos test,←bit.agrees,hit]
      · dsimp only [Budget]; omega
    | some j =>
      let proj := tab (fun k : Fin m=>charge (unpack (z.get k) j) 3)
      let product := BitSparsePaidValidation.binMatrix bw proj.value
      let zero := BitSparsePaidValidation.binZero product.value
      let out := if proj.value.get i=1 ∧ zero.value=true then some (keyed proj.value) else none
      refine ⟨out,a.work+field.work+mark.work+bit.work+proj.work+product.work+zero.work+6*m+16,?_,?_⟩
      · simp only [out,BitSparseCorePrice.check,if_pos test,←bit.agrees,hit,
          zero.agrees,product.agrees,proj.agrees]
      · have hp := proj.fits
        simp at hp
        have hm' := product.fits
        have hz := zero.fits
        dsimp only [Budget]; omega
  · have test : ¬(SparseSequentialTrial.zeroField (keyed (decodeVector (BitSparseCorePrice.applyMatrix bw z).1)) &&
        !SparseRecoveryCodec.isZeroCode (unpack (z.get i)))=true := by
      simpa only [field.agrees,a.agrees,mark.agrees] using go
    refine ⟨none,a.work+field.work+mark.work+4,?_,?_⟩
    · simp only [BitSparseCorePrice.check,if_neg test]
    · dsimp only [Budget]; omega

end BitSparsePaidCheck
set_option linter.hashCommand false in
#print axioms BitSparsePaidCheck.check
