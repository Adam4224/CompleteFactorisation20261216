module

public import BitYDigitSigned

@[expose] public section

namespace BitYDigit
open BitXCode BitYFeasible BitYCost BitYMetadata
open BitOrderedBaseSeed (centered)
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
variable {S : Type} {e : S → T} {w n r j : S → ℕ} {z : S → ℤ}

theorem positive (d : Num e w n) (a : Num e w r) (b : Num e w j)
    (small : Small w j) (v : Signed e w z) :
    Signed e w (fun s => centered (n s+1) (r s) (j s) (z s)) := by
  let p := fun s => ((r s:ZMod (n s+1))^(j s))
  have power : Num e w (fun s => (p s).val) := by
    apply (reduce d (BitYMetadata.cast (a.pow b small))).eq
    intro s
    simp [p]
  have i := invert (x:=p) d power
  let t := fun s => (z s:ZMod (n s+1)) * (p s)⁻¹
  have u : Num e w (fun s => (t s).val) := by
    apply (reduce d (BitYMetadata.cast ((reduce d v).mul i))).eq
    intro s
    simp [t,ZMod.val_mul,ZMod.val_natCast]
  exact minimum (x:=t) d u

theorem zero (r j : ℕ) (z : ℤ) : centered 0 r j z = if r^j ≤ 0 then 0 else z := by
  change (z:ℤ) * (((r:ℤ)^j).sign) = _
  rw [← Nat.cast_pow]
  cases r^j with
  | zero => simp
  | succ a => rw [Int.sign_eq_one_of_pos (by positivity)]; simp

theorem digit (d : Num e w n) (a : Num e w r) (b : Num e w j)
    (small : Small w j) (v : Signed e w z) :
    Signed e w (fun s => centered (n s) (r s) (j s) (z s)) := by
  have zeroCase := Signed.branch (a.pow b small) (.const 0) (.const 0) v
  have posCase := positive (d.sub (.const 1)) a b small v
  apply (Signed.branch d (.const 0) zeroCase posCase).eq
  intro s
  cases n s with
  | zero => exact (zero _ _ _).symm
  | succ k => rw [ite_eq_right (by omega),Nat.succ_sub_one]

end BitYDigit
set_option linter.hashCommand false in
#print axioms BitYDigit.digit
