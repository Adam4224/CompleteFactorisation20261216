module

public import BitYMetadataSigned
public import BitYArithmeticInverse
public import BitOrderedBaseSeed

@[expose] public section

/-! Signed quotients, reductions and inverses in positive residue rings.
No coprimality assumption is needed for the inverse program. -/
namespace BitYDigit
open BitXCode BitYFeasible BitYCost BitYMetadata BitYArithmetic
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable {S : Type} {e : S → T} {w n r j a b : S → ℕ} {z : S → ℤ}
  {x : (s : S) → ZMod (n s + 1)}

theorem division_price (p : Small w a) (q : Small w b) :
    Small w (fun s => intDivCost (a s) (b s)) :=
  ((p.mul (((Small.const 159).mul q).add (.const 192))).add
    ((Small.const 136).mul (p.add q))).add (.const 186)

theorem divide (u : Signed e w z) (v : Num e w n) :
    Signed e w (fun s => z s / (n s : ℤ)) := by
  refine ⟨u.width.mono (fun _ => Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)),?_⟩
  obtain ⟨p,_,ph,ep⟩ := u.fast
  obtain ⟨q,_,qh,eq⟩ := (BitYMetadata.cast v).fast
  refine ⟨.app (.app intDivCode p) q,_,(ph.add qh).add (division_price u.width v.width),?_⟩
  intro s c
  obtain ⟨_,le,a⟩ := ep s c
  obtain ⟨_,lt,b⟩ := eq s c
  have h := intDiv_counted a b
  rw [Int.natAbs_natCast] at h
  exact Within.mono h (by omega)

theorem reduce (v : Num e w n) (u : Signed e w z) :
    Num e w (fun s => (z s : ZMod (n s+1)).val) := by
  have d := v.add (.const 1)
  refine ⟨d.width.mono (fun _ => Nat.size_le_size (ZMod.val_lt _).le),?_⟩
  obtain ⟨p,_,ph,ep⟩ := d.fast
  obtain ⟨q,_,qh,eq⟩ := u.fast
  refine ⟨zmodIntCastBody p q,_,((((Small.const 2).mul ph).add qh).add
    (division_price u.width d.width)).add (.const 4),?_⟩
  intro s c
  obtain ⟨_,le,a⟩ := ep s c
  obtain ⟨_,lt,b⟩ := eq s c
  exact Within.mono (zmodIntCast_counted a b) (by omega)

theorem invert (v : Num e w n) (u : Num e w (fun s => (x s).val)) :
    Num e w (fun s => ((x s)⁻¹).val) := by
  have d := v.add (.const 1)
  refine ⟨d.width.mono (fun _ => Nat.size_le_size (ZMod.val_lt _).le),?_⟩
  obtain ⟨p,_,ph,ep⟩ := d.fast
  obtain ⟨q,_,qh,eq⟩ := u.fast
  have limit := (Small.const 100000).mul ((d.width.add (.const 1)).pow 4)
  refine ⟨.app (.app zmodInvCode p) q,_,(ph.add qh).add limit,?_⟩
  intro s c
  obtain ⟨_,le,a⟩ := ep s c
  obtain ⟨_,lt,b⟩ := eq s c
  apply Within.mono (zmodInv_counted (a:=x s) a b)
  have h := invCost_bound (n s+1).size
  omega

theorem minimum (v : Num e w n) (u : Num e w (fun s => (x s).val)) :
    Signed e w (fun s => (x s).valMinAbs) := by
  have d := v.add (.const 1)
  have i := BitYMetadata.cast u
  exact Signed.branch u (d.div (.const 2)) i (i.sub (BitYMetadata.cast d))

end BitYDigit
set_option linter.hashCommand false in
#print axioms BitYDigit.invert
