module

public import BitTapeReplayRow
public import BitTapeReplayEnds
public import BitTapePassProduct

@[expose] public section

/-! Fused coordinate update on encoded field elements. No additional
copies of the coefficient block are created with increasing dimension. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024

open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code PolyTape)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitSparseIndexed (combine tabulate replay advance)
open Pass (vector weight)
open Sparse (encode)
variable {m n k w : ℕ}


noncomputable def mask (s : Seed k) (a : Code k) :=
  ScaleRun.masks (ScaleMath.masks (seedWord s) a)

noncomputable def coeffs (s : Seed k) (p : PolyTape k) :=
  (p.map (ScaleMath.masks (seedWord s))).flatMap ScaleRun.masks

theorem mask_length (s : Seed k) (a : Code k) :
    (mask s a).length=k*(k+1)+1 := by
  rw [mask,ScaleRun.length_masks _ (ScaleMath.masks_width _ _),ScaleMath.length_masks]

theorem coeffs_cons (s : Seed k) (a : Code k) (p : PolyTape k) :
    coeffs s (a::p)=mask s a ++ coeffs s p := rfl

def rows (w : ℕ) (is : List (Fin m)) (x : Table m (Code k)) :=
  output w (is.map (fun i=>(i.val,encode (x.get i))))

theorem rows_full (w : ℕ) (x : Table m (Code k)) :
    rows w (List.finRange m) x=vector w x := by
  rw [vector,Sparse.payloads,BitSparseIndexed.keyed,SparseSequentialProducts.coordinates,
    List.map_map]
  rfl

theorem rows_cons (w : ℕ) (i : Fin m) (is : List (Fin m)) (x : Table m (Code k)) :
    rows w (i::is) x=ready w (i.val,encode (x.get i)) ++ rows w is x := rfl

namespace Add

def perRow (w k : ℕ) := 3*w+k*(3*k+7)+12
def price (m w k : ℕ) := m*perRow w k+k*(k+1)+4

theorem update_value (s : Seed k) (a : Code k) (x z : Table m (Code k)) (i : Fin m) :
    updateBits (ScaleMath.masks (seedWord s) a) (encode (x.get i)) (encode (z.get i)) =
      encode ((combine (seedWord s) a x z).get i) := by
  rw [updateBits,ScaleMath.applyMasks_prod,combine,BitSparseIndexed.get_tabulate,Sparse.encode_add]

theorem coordinate (s : Seed k) (a : Code k) (w : ℕ) (x z : Table m (Code k))
    (i : Fin m) (is : List (Fin m)) (r b o : L) :
    Runs rule .start (bank (rows w (i::is) x) (rows w (i::is) z) (mask s a++r) b [] o)
      .start (bank (rows w is x) (rows w is z) (mask s a++r)
        ((ready w (i.val,encode (x.get i))).reverse++b) []
        ((ready w (i.val,encode ((combine (seedWord s) a x z).get i))).reverse++o))
      (w+k*(2*k+3)+(k*(k+1)+1)+k+5) := by
  have h := row_run (u:=encode (x.get i)) i.val w
    ((ScaleMath.length_masks (seedWord s) a).trans (Sparse.length_encode (z.get i)).symm)
    (fun t ht=>(ScaleMath.masks_width _ _ t ht).trans (Sparse.length_encode _).symm)
    (rows w is x) (rows w is z) r b o
  rw [update_value,ScaleMath.length_masks,Sparse.length_encode,
    ScaleRun.length_masks _ (ScaleMath.masks_width _ _),ScaleMath.length_masks] at h
  exact h

theorem walk (s : Seed k) (a : Code k) (w : ℕ) (x z : Table m (Code k))
    (is : List (Fin m)) (r b o : L) :
    Runs rule .start (bank (rows w is x) (rows w is z) (mask s a++r) b [] o)
      .done (setup (b.reverse++rows w is x) (o.reverse++rows w is (combine (seedWord s) a x z)) r)
      (b.length+o.length+price is.length w k) := by
  induction is generalizing b o with
  | nil =>
    have h := empty_run (ScaleMath.masks (seedWord s) a) r b o
    rw [ScaleRun.length_masks _ (ScaleMath.masks_width _ _),ScaleMath.length_masks] at h
    simp only [rows,List.map_nil,output,block,List.flatMap_nil,List.append_nil]
    exact h.mono (by simp only [price,List.length_nil,Nat.zero_mul]; omega)
  | cons i is ih =>
    have f := coordinate s a w x z i is r b o
    have g := ih ((ready w (i.val,encode (x.get i))).reverse++b)
      ((ready w (i.val,encode ((combine (seedWord s) a x z).get i))).reverse++o)
    simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at g
    have step := f.trans g
    rw [rows_cons,rows_cons] at step
    simp only [rows_cons]
    exact step.mono (by
      simp only [price,List.length_cons,List.length_append,List.length_reverse,ScaleRun.length_ready,
        Sparse.length_encode,Nat.succ_mul is.length]
      unfold perRow
      ring_nf
      omega)

theorem run (s : Seed k) (a : Code k) (w : ℕ) (x z : Table m (Code k)) (r : L) :
    Runs rule .start (setup (vector w x) (vector w z) (mask s a ++ r))
      .done (setup (vector w x) (vector w (combine (seedWord s) a x z)) r)
      (price m w k) := by
  have h := walk s a w x z (List.finRange m) r [] []
  simpa only [rows_full,List.length_finRange,List.length_nil,Nat.zero_add,List.reverse_nil,
    List.nil_append,setup] using h

end Add
end BitTape.Replay
#print axioms BitTape.Replay.Add.run
