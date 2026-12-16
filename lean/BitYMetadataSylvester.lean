module

public import BitYMetadataSource

@[expose] public section

/-! Sylvester matrix entries use the natural position of each column
to select its source polynomial. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible BitIntegerProbeCursor

def entryFormula (n : ℕ) (F : FieldIncidences.Form (n+2)) (i j : ℕ) : ℤ :=
  let t := j-(n+1)
  if i=(n+1)+(n+1) then
    if j≤n then (if j=n then 1 else 0) else (if t=n+1 then ((n+2:ℕ):ℤ) else 0)
  else
    if j≤n then (if j ≤ i then coefficient F (i-j) else 0)
    else (if t ≤ i then coefficient F (i-t+1)*((i-t+1:ℕ):ℤ) else 0)

theorem entry_eq (n : ℕ) (F : FieldIncidences.Form (n+2)) (i j : NativeSylvester.Index n) :
    entryFormula n F i.val j.val = sylvester n F i j := by
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m:=n+1) (n:=n+2)).surjective j
  unfold entryFormula sylvester
  rw [Equiv.symm_apply_apply]
  cases k with
  | inl j =>
    have hj : j.val ≤ n := by omega
    simp only [finSumFinEquiv_apply_left,Fin.val_castAdd,hj,ite_true,Sum.elim_inl]
    rfl
  | inr j =>
    have hj : ¬ (n+1+j.val ≤ n) := by omega
    simp only [finSumFinEquiv_apply_right,Fin.val_natAdd,hj,ite_false,Sum.elim_inr,
      Nat.add_sub_cancel_left]

theorem sylvester_det : Signed input weight (fun s =>
    determinant ((s.n+1)+(s.n+2)) (sylvester s.n s.F)) := by
  let d := fun s : Source => (s.n+1)+(s.n+2)
  let r := fun u : Cells d => u.1
  have dim := (small_n.add (.const 1)).add (small_n.add (.const 2))
  have len := (arg_n.add (.const 1)).add (arg_n.add (.const 2))
  have b := cellBase input d weight
  have i := cellI input dim
  have j := cellJ input dim
  have n := arg_n.bind r b
  have n1 := n.add (.const 1)
  have t := j.sub n1
  have high := Signed.branch j n (Signed.ifeq j n (.const 1) (.const 0))
    (Signed.ifeq t n1 (BitYMetadata.cast (n.add (.const 2))) (.const 0))
  have diff := (i.sub t).add (.const 1)
  have rest := Signed.branch j n (Signed.branch j i (coeff r b (i.sub j)) (.const 0))
    (Signed.branch t i ((coeff r b diff).mul (BitYMetadata.cast diff)) (.const 0))
  have all := Signed.ifeq i (n1.add n1) high rest
  apply det len dim
  exact all.eq (fun u => entry_eq u.1.n u.1.F u.2.1 u.2.2)

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.sylvester_det
