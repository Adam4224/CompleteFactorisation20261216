module

public import BitYDigitCenter
public import BitYDigitResidual

@[expose] public section

/-! Binary implementation of every centered base coefficient.
The residual is the only state carried between degree positions. -/
namespace BitYDigit
open BitXCode BitYFeasible BitYMetadata
open BitOrderedBaseSeed (digits)
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
variable {S : Type} {e : S → T} {w q r d t i : S → ℕ} {z : S → ℤ}

theorem move_fast (Q : Num e w q) (R : Num e w r) (D : Num e w d)
    (degree : Small w d) (Z : Signed e w z) (Tn : Num e w t) (short : Small w t) :
    Signed e w (fun s => move (q s) (r s) (d s) (z s) (t s)) := by
  let f := fun s a => move (q s) (r s) (d s) (z s) a
  let y := fun s a => integer (f s a)
  have cap := Z.abs.add (Tn.mul (Q.mul ((R.add (.const 1)).pow D degree)))
  have le (s : S) (a : ℕ) (h : a ≤ t s) :
      (f s a).natAbs.size ≤ ((z s).natAbs + t s*(q s*(r s+1)^d s)).size :=
    Nat.size_le_size ((size_move _ _ _ _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _))
  refine ⟨cap.width.mono (fun _ => le _ _ le_rfl), Fast.iterate (x:=y) Tn short Z.fast ?_⟩
  let g := fun u : Index t => u.1
  let v := inputs e t y
  have prev : Signed v (w ∘ g) (fun u => f u.1 u.2.val) :=
    ⟨(cap.width.pull g).mono (fun u => le _ _ u.2.isLt.le),state _ _ _ _⟩
  have a := base e w t y
  have k := BitYFeasible.index e y short
  have j := (D.bind g a).sub k
  have width := (degree.pull g).mono (fun u => Nat.sub_le (d u.1) u.2.val)
  have n := Q.bind g a
  have m := R.bind g a
  have b := digit n m j width prev
  exact (divide (prev.sub (b.mul ((BitYMetadata.cast m).pow j width))) n).fast

theorem compute (Q : Num e w q) (R : Num e w r) (D : Num e w d)
    (degree : Small w d) (Z : Signed e w z) (I : Num e w i) :
    Signed e w (fun s => digits (q s) (r s) (d s) (z s) (i s)) := by
  have j : Num e w (fun s => stop (d s) (i s)) := I.branch D I (.const 0)
  have width : Small w (fun s => stop (d s) (i s)) :=
    degree.mono (by intro s; unfold stop; split <;> omega)
  have h := move_fast Q R D degree Z (D.sub j) (degree.mono fun _ => Nat.sub_le _ _)
  exact (Signed.branch j (.const 0) h (digit Q R j width h)).eq fun _ => (result _ _ _ _ _).symm

end BitYDigit
set_option linter.hashCommand false in
#print axioms BitYDigit.compute
