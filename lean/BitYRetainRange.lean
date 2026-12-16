module

public import BitYRetainRate
public import BitXCodeFinsetRange

@[expose] public section

/-! Uniformity under enlargement of the sampled endpoint and conversion
to the compiled class reader's natural-list representation. -/
noncomputable section
namespace BitYRetain
open BitXCode BitYCost BitYPre
open BitXCode (index)
open KalaiBinaryClassCursor (FactorList factored)
open KalaiFactoredBits (executeTape readIndex readIndex_lt retainTape readIndex_asCoin asCoin)
open BitYClassIndex (draw)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {M m lo b t a j k u i l : ℕ} {ρ x y z : T} {w : List Bool}


theorem nums_eq (ps : List ℕ) : BitYRetain.nums ps = BitXCode.nums ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [BitYRetain.nums,ih]; rfl

theorem price_mono (hm : m≤M) (b t : ℕ) : price m b t ≤ price M b t := by
  have r := mono hm b
  have n := Nat.size_le_size hm
  unfold price work unit
  gcongr

theorem max_rate {X : ℕ→Type} {A B D : BitYBackend.Cost X}
    (h : BitYBackend.Rate 0 A) (hb : BitYBackend.Rate 0 B) (ht : BitYBackend.Rate 0 D) :
    BitYBackend.Rate 0 (fun N x=>price (2^(A N x+1)) (B N x) (D N x)) := by
  apply rate (A:=fun N x=>2^(A N x+1)) _ hb ht
  simp only [Nat.size_pow]
  exact (h.add (.c 1)).add (.c 1)

end BitYRetain
#print axioms BitYRetain.max_rate
