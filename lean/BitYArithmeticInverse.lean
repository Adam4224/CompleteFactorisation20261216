module

public import BitYArithmeticXgcd
public import BitXCodeZModOps

@[expose] public section

/-! The total inverse on residue rings. For positive modulus the
first signed Bézout coefficient is reduced with the signed remainder
code, also on nonunits. Modulus zero takes the integer sign branch. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

variable {x y ρ : T} {p q : ℕ}

theorem intSign_counted {a : ℤ} (hx : Counted x ρ (integer a) p) :
    Within (.app signCode x) ρ (integer a.sign) (p+11) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact ⟨_,by omega,.app .lam hx (.no (.fst (.fst .env))
        (.no (.snd (.fst .env)) .literal))⟩
    | succ n =>
      exact ⟨_,by omega,.app .lam hx (.no (.fst (.fst .env))
        (positive (.snd (.fst .env)) (Nat.succ_pos n) .literal))⟩
  | negSucc n => exact ⟨_,by omega,.app .lam hx (.yes (.fst (.fst .env)) .literal)⟩

theorem zmodIntCast_counted {n : ℕ} {a : ℤ} (hx : Counted x ρ (num n) p)
    (hy : Counted y ρ (integer a) q) :
    Within (zmodIntCastBody x y) ρ (residue n a)
      (2*p+q+intDivCost a.natAbs.size n.size+4) := by
  cases n with
  | zero => exact ⟨_,by omega,.no hx hy⟩
  | succ n =>
    obtain ⟨c,hc,ec⟩ := intMod_counted hy (wrapPos hx)
    change c ≤ q+(1+p+1)+intDivCost a.natAbs.size (n+1).size at hc
    rw [show Int.ofNat (n+1) = ((n+1 : ℕ) : ℤ) by rfl, ← ZMod.val_intCast] at ec
    change ∃ j ≤ 2*p+q+intDivCost a.natAbs.size (n+1).size+4, _
    exact ⟨_,by omega,positive hx (Nat.succ_pos n) (right ec)⟩

def invCost (w : ℕ) := xgcdCost w + intDivCost (coeffLimit w) w

theorem zmodInv_body {n : ℕ} {a : ZMod n} (hx : Counted x ρ (num n) p)
    (hy : Counted y ρ (residue n a) q) :
    Within (zmodInvBody x y) ρ (residue n (a⁻¹)) (4*p+q+invCost n.size+12) := by
  cases n with
  | zero =>
    obtain ⟨c,hc,ec⟩ := intSign_counted (a:=a) hy
    exact ⟨_,by omega,.no hx ec⟩
  | succ n =>
    have ha : a.val.size ≤ (n+1).size := Nat.size_le_size (ZMod.val_lt a).le
    have h := (xgcd_body .nil a.val (n+1) (n+1).size ha le_rfl).2.1
    obtain ⟨c,hc,ec⟩ := xgcd_counted (m:=a.val) (n:=n+1) hy hx ha le_rfl
    obtain ⟨d,hd,ed⟩ := zmodIntCast_counted hx (left ec)
    have bound : intDivCost (Nat.gcdA a.val (n+1)).natAbs.size (n+1).size ≤
        intDivCost (coeffLimit (n+1).size) (n+1).size := by
      unfold intDivCost
      gcongr
    change ∃ j ≤ 4*p+q+invCost (n+1).size+12, _
    unfold invCost
    exact ⟨_,by omega,positive hx (Nat.succ_pos n) ed⟩

theorem zmodInv_counted {n : ℕ} {a : ZMod n} (hx : Counted x ρ (num n) p)
    (hy : Counted y ρ (residue n a) q) :
    Within (.app (.app zmodInvCode x) y) ρ (residue n (a⁻¹))
      (p+q+invCost n.size+34) := by
  let f := zmodInvBody (.fst .outer) .arg
  let frame := T.pair (residue n a) (.pair f (.pair (num n) (.pair (.lam f) ρ)))
  have ex : Counted (.fst .outer) frame (num n) 4 := .fst (.snd (.snd .env))
  have ey : Counted .arg frame (residue n a) 2 := .fst .env
  obtain ⟨c,hc,ec⟩ := zmodInv_body (a:=a) ex ey
  exact ⟨_,by omega,.app (.app .lam hx .lam) hy ec⟩

theorem invCost_bound (w : ℕ) : invCost w + 34 ≤ 100000 * (w+1)^4 := by
  unfold invCost xgcdCost xgcdPrice rowPrice intMulCost intDivCost coeffLimit
  apply Int.ofNat_le.mp
  rw [←sub_nonneg]
  push_cast
  ring_nf
  positivity

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.zmodInv_counted
