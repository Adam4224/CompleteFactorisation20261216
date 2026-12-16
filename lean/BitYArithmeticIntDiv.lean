module

public import BitYArithmeticIntAdd

@[expose] public section

/-! Signed quotient and remainder, including the zero divisor. Each
constructor case has one call to the natural division loop at most. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

def intDivCost (a b : ℕ) := a*(159*b+192) + 136*(a+b)+186

theorem intMod_body (ρ : T) (m n : ℤ) :
    Within intModBody (SignedFrame intModBody ρ m n) (integer (m%n))
      (m.natAbs.size*(159*n.natAbs.size+192) + 136*(m.natAbs.size+n.natAbs.size)+173) := by
  have x := firstInt (body:=intModBody) (ρ:=ρ) (a:=m) (b:=n)
  obtain ⟨c,hc,d⟩ := abs_counted (secondInt (body:=intModBody) (ρ:=ρ) (a:=m) (b:=n))
  cases m with
  | ofNat a =>
    obtain ⟨i,hi,ei⟩ := mod_counted (right x) d
    have := divCost_le (le_refl a.size) (le_refl n.natAbs.size)
    change ∃ j ≤ a.size*(159*n.natAbs.size+192) + 136*(a.size+n.natAbs.size)+173, _
    exact ⟨_,by omega,.no (left x) (wrapPos ei)⟩
  | negSucc a =>
    obtain ⟨i,hi,ei⟩ := mod_counted (right x) d
    obtain ⟨j,hj,ej⟩ := succ_counted ei
    obtain ⟨k,hk,ek⟩ := subNatNat_counted d ej
    have := divCost_le (Nat.size_le_size (show a ≤ a+1 by omega)) (le_refl n.natAbs.size)
    have := Nat.size_le_size (Nat.mod_le a n.natAbs)
    have := Nat.size_le_size (Nat.add_le_add_right (Nat.mod_le a n.natAbs) 1)
    have := Nat.size_le_size (by omega : a ≤ a+1)
    change ∃ l ≤ (a+1).size*(159*n.natAbs.size+192) + 136*((a+1).size+n.natAbs.size)+173, _
    exact ⟨_,by omega,.yes (left x) ek⟩

theorem intDiv_body (ρ : T) (m n : ℤ) :
    Within intDivBody (SignedFrame intDivBody ρ m n) (integer (m/n))
      (m.natAbs.size*(159*n.natAbs.size+192) + 136*(m.natAbs.size+n.natAbs.size)+173) := by
  have x := firstInt (body:=intDivBody) (ρ:=ρ) (a:=m) (b:=n)
  have y := secondInt (body:=intDivBody) (ρ:=ρ) (a:=m) (b:=n)
  obtain ⟨c,hc,d⟩ := abs_counted y
  cases m with
  | ofNat a =>
    obtain ⟨i,hi,ei⟩ := div_counted (right x) d
    have := divCost_le (le_refl a.size) (le_refl n.natAbs.size)
    have := Nat.size_le_size (Nat.div_le_self a n.natAbs)
    obtain ⟨j,hj,ej⟩ := negOfNat_counted ei
    change ∃ k ≤ a.size*(159*n.natAbs.size+192) + 136*(a.size+n.natAbs.size)+173, _
    cases n with
    | ofNat b => exact ⟨_,by omega,.no (left x) (.no (left y) (wrapPos ei))⟩
    | negSucc b => exact ⟨_,by omega,.no (left x) (.yes (left y) ej)⟩
  | negSucc a =>
    obtain ⟨i,hi,ei⟩ := div_counted (right x) d
    obtain ⟨j,hj,ej⟩ := succ_counted ei
    have := divCost_le (Nat.size_le_size (show a ≤ a+1 by omega)) (le_refl n.natAbs.size)
    have := Nat.size_le_size ((Nat.div_le_self a n.natAbs).trans (show a ≤ a+1 by omega))
    change ∃ k ≤ (a+1).size*(159*n.natAbs.size+192) + 136*((a+1).size+n.natAbs.size)+173, _
    cases n with
    | ofNat b =>
      cases b with
      | zero => exact ⟨_,by omega,.yes (left x) (.no (left y) (.no (zero (right y)) .literal))⟩
      | succ b =>
        exact ⟨_,by omega,.yes (left x) (.no (left y) (positive (right y) (Nat.succ_pos b) (wrapNeg ei)))⟩
    | negSucc b => exact ⟨_,by omega,.yes (left x) (.yes (left y) (wrapPos ej))⟩

variable {x y ρ : T} {m n : ℤ} {p q : ℕ}

theorem intMod_counted (a : Counted x ρ (integer m) p) (b : Counted y ρ (integer n) q) :
    Within (.app (.app intModCode x) y) ρ (integer (m%n))
      (p+q+intDivCost m.natAbs.size n.natAbs.size) := by
  obtain ⟨c,hc,ec⟩ := two_counted (fun cap => intMod_body cap m n) a b
  unfold intDivCost
  exact ⟨c,by omega,ec⟩

theorem intDiv_counted (a : Counted x ρ (integer m) p) (b : Counted y ρ (integer n) q) :
    Within (.app (.app intDivCode x) y) ρ (integer (m/n))
      (p+q+intDivCost m.natAbs.size n.natAbs.size) := by
  obtain ⟨c,hc,ec⟩ := two_counted (fun cap => intDiv_body cap m n) a b
  unfold intDivCost
  exact ⟨c,by omega,ec⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.intDiv_counted
set_option linter.hashCommand false in
#print axioms BitYArithmetic.intMod_counted
