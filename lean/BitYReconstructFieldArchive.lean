module

public import BitYReconstructArchivePaid

@[expose] public section

/-! The two archive terms of a reached field bill pay for the selected
identifiers, matching record spines, and an extra archive length pass. -/
namespace BitYReconstructArchive
open NativeMixedLedger (Archive FieldSlot)
set_option autoImplicit false

def fieldArchiveWork (k B : ℕ) := 3*(1000*(k.size+B+2))+50

theorem field_limits {raw k A t B : ℕ} {ar : Archive raw k} {ids : List ar.Row} {j : FieldSlot k}
    (h : 64*(A+1)*(ids.length+1)*(rows ar+1)+64*(A+1)*((ids.flatMap (ar.fieldRecord j)).length+1) ≤ t)
    (fit : t.size≤B) :
    ids.length≤t ∧ rows ar+1≤t ∧ (ids.flatMap (ar.fieldRecord j)).length≤t ∧
      fieldFee ar j ids + rowFee ar ≤ fieldArchiveWork k B * (t+1) := by
  let H := (ids.flatMap (ar.fieldRecord j)).length
  have x : (ids.length+1)*(rows ar+1) ≤ t := by
    have z := Nat.le_mul_of_pos_left ((ids.length+1)*(rows ar+1)) (by positivity : 0<64*(A+1))
    rw [←Nat.mul_assoc] at z
    exact z.trans ((Nat.le_add_right _ _).trans h)
  have y : H+1 ≤ t := (Nat.le_mul_of_pos_left (H+1) (by positivity : 0<64*(A+1))).trans
    ((Nat.le_add_left _ _).trans h)
  have i := (Nat.le_mul_of_pos_right (ids.length+1) (Nat.succ_pos (rows ar))).trans x
  have r := (Nat.le_mul_of_pos_left (rows ar+1) (Nat.succ_pos ids.length)).trans x
  refine ⟨(Nat.le_succ _).trans i,r,(Nat.le_succ _).trans y,?_⟩
  have w : (rows ar).size ≤ B := (Nat.size_le_size ((Nat.le_succ _).trans r)).trans fit
  have u : unitCost (width ar) ≤ 1000*(k.size+B+2) := by unfold unitCost width; omega
  have a := Nat.mul_le_mul u ((show (rows ar+1)*(ids.length+1) ≤ t by rw [Nat.mul_comm]; exact x).trans
    (by omega : t≤t+1))
  have b := Nat.mul_le_mul u (r.trans (by omega : t≤t+1))
  have c := Nat.mul_le_mul_left 50 (y.trans (by omega : t≤t+1))
  unfold fieldFee rowFee fieldArchiveWork
  rw [Nat.mul_assoc 2, Nat.mul_assoc (unitCost (width ar)),Nat.add_mul _ 50 (t+1),Nat.mul_assoc 3]
  unfold H at *
  omega

end BitYReconstructArchive
#print axioms BitYReconstructArchive.field_limits
