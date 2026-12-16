module

public import BitTapeModUpdate

@[expose] public section

/-! A multiplication operand may be any fitting word. In the extended
Euclidean round the quotient can equal the modulus. -/
namespace BitTape.Mod.Mul
open BitXHeap (encode value rem)
open BitTape.Pick.Scalar (num)

theorem exec_fitting {w N a b : ℕ} (pos : 0<N) (fit : N<2^w) (ha : a<2^w) (hb : b<2^w) :
    block.Exec (setup (num w a) (num w b) (num w N) [])
      (setup (num w a) (num w b) (num w N) (num w (a*b%N))) (price w w w) := by
  let d := encode w N
  let z := Rect.mulBits (encode w a) (encode w b)
  have value_d : value d = N := BitXHeap.value_encode fit
  have value_z : value z = a*b := by
    change value (Rect.mulBits (encode w a) (encode w b))=a*b
    rw [Rect.mulBits_value,BitXHeap.value_encode ha,BitXHeap.value_encode hb]
  have eq := BitXHeap.rem_eq d z (by rw [value_d]; exact pos)
  have shape : rem d z = encode w (a*b%N) := by
    have h := BitXHeap.encode_value (rem d z)
    rw [eq.1,eq.2,value_d,value_z,show d.length=w from BitXHeap.encode_length _ _] at h
    exact h.symm
  have h := exec (encode w a) (encode w b) d
  change block.Exec _ (setup _ _ _ (bits (rem d z))) _ at h
  rw [shape] at h
  have low_eq := BitTape.Mod.Update.low_eq
  simpa only [num,low_eq,d,BitXHeap.encode_length] using h

end BitTape.Mod.Mul
