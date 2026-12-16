module

public import BitYFlagSign

@[expose] public section

/-! Keep the exceptional label encodings for zero and one, even though
verified factor lists never need them. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
variable {S U α : Type} {e x y : S → T} {w n : S → ℕ}

open BitYPublic (RPair RAtom RWord RRecords)
open BitFlagScan (walk atom record pair hit length_le parts)

open BitYPre (Coeff Modulus)
open BitYMetadata (Signed)
open BitYSparseCode (xorCode xor_eval)

open Request (input width ordinal)

open LiteralPublicFlags (rowIdeal atomEntries idealEntries)
open RetainedColumnCodes (residue label)
open BitYProbeCount (chooseBit)

theorem slope_eq (a b p : ℕ) :
    RetainedColumnCodes.residue p ((a:ZMod p)*(b:ZMod p)⁻¹) =
      if p=0 then (if b=0 then 0 else 2*a)
      else if p=1 then 0 else
        ((a:ZMod (max 2 p))*(b:ZMod (max 2 p))⁻¹).val := by
  match p with
  | 0 =>
    change Encodable.encode ((a:ℤ)*Int.sign b)=_
    cases b with
    | zero => rw [Nat.cast_zero,Int.sign_zero,mul_zero]; rfl
    | succ b =>
      rw [Int.sign_eq_one_of_pos (by omega),mul_one]
      rfl
  | 1 =>
    change (ZMod.val (_:ZMod 1))=0
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ZMod.val_lt _))
  | p+2 =>
    simp only [RetainedColumnCodes.residue,Nat.succ_ne_zero, ↓reduceIte,
      show p+2≠1 by omega]
    exact congrArg (fun n : ℕ=>((a:ZMod n)*(b:ZMod n)⁻¹).val)
      (max_eq_right (show 2≤p+2 by omega)).symm

theorem slope {a b p : S→ℕ} (ha : Num e w a) (hb : Num e w b) (hp : Num e w p) :
    Num e w (fun s=>RetainedColumnCodes.residue (p s) ((a s:ZMod (p s))*(b s:ZMod (p s))⁻¹)) := by
  have ctx : Modulus e w (fun s=>max 2 (p s)) :=
    ⟨fun _=>by omega,((Num.const 2).branch hp hp (.const 2)).eq (fun _=>by split <;> omega)⟩
  exact (hp.onEqual (.const 0) (hb.onEqual (.const 0) (.const 0) ((Num.const 2).mul ha))
    (hp.onEqual (.const 1) (.const 0) (Coeff.val ctx
      (Coeff.mul ctx (Coeff.ofNat ctx ha) (Coeff.inv ctx (Coeff.ofNat ctx hb)))))).eq
    (fun _=>(slope_eq ..).symm)

def idealEntry (i : ℕ) (p : SelectedFieldColumns.Label×ZMod 2) :=
  entry (Nat.pair 0 (Nat.pair 1 (Nat.pair i (label p.1)))) p.2

def idealItem (i m : ℕ) (bad : ℤ) (a : Atom) (u : ℕ×ℕ) : List T :=
  if (u.1:ℤ)∣bad then [] else [idealEntry i
    (⟨u.1,(a.point.1:ZMod u.1)*(a.point.2:ZMod u.1)⁻¹⟩, (m:ZMod 2)*u.2)]

theorem ideal_eq (i m : ℕ) (bad : ℤ) (a : Atom) (fs : SmallPart.Factors) :
    (atomEntries bad a fs).map (fun u=>idealEntry i (u.1,(m:ZMod 2)*u.2)) =
    (fs.map (idealItem i m bad a)).flatten := by
  induction fs with
  | nil => rfl
  | cons v xs ih =>
    rcases v with ⟨p,e⟩
    rw [atomEntries,List.map_cons,List.flatten_cons,idealItem]
    by_cases h : (p:ℤ)∣bad <;> simp [h,ih]

theorem atIdeal : Block AtInput AtWidth (fun z=>
    (atomEntries (z.src.src.F.bad z.src.src.j) z.a z.a.algebraic).map
      (fun u=>idealEntry (slot z) (u.1,(exponent z:ZMod 2)*u.2))) := by
  simp only [ideal_eq]
  have h := algebraic (atoms records)
  have p := factors h
  have v := point (atoms records)
  refine Block.flat h.seq _ ?_
  have a := Link.number (xs:=fun z : AItem=>z.a.algebraic) (R:=RPair) v.1
  have key := pairing (.const 0) (pairing (.const 1)
    (pairing (Link.number atSlot) (pairing p.1 (slope a (Link.number v.2) p.1))))
  have val := Coeff.mul two (castBit (Link.number atExponent)) (castBit p.2)
  have bad := Link.signed (xs:=fun z : AItem=>z.a.algebraic) (R:=RPair)
    (Link.signed (Link.signed Request.bad))
  have test := (bad.abs.remainder p.1).eq_test (.const 0)
  constructor
  · exact (Small.const 1).mono (by intro s; simp only [idealItem]; split <;> simp)
  · refine (chooseBit test (.const .nil) ((item key val).pair (.const .nil))).output_eq ?_
    intro s
    simp only [idealItem,decide_eq_true_eq,←Nat.dvd_iff_mod_eq_zero,←Int.natAbs_dvd_natAbs,
      Int.natAbs_natCast]
    split <;> rfl

theorem ideal : Block input width (fun r=>
    (rowIdeal (r.F.bad r.j) r.rs).map (idealEntry (slotID r.j))) := by
  simp only [rowIdeal,idealEntries,List.map_flatten,List.map_map,Function.comp_def]
  exact Block.flat records.seq _ (Block.flat (atoms records).seq _ atIdeal)

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.ideal
