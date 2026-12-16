module

public import BitYArithmeticInt

@[expose] public section

/-! Mixed-sign addition first orders the magnitudes, then calls the
nonnegative-difference loop. The charge remains linear in their widths. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

theorem subNatNat_body (ρ : T) (m n : ℕ) :
    Within subNatNatBody (Frame subNatNatBody ρ m n) (integer (Int.subNatNat m n))
      (106*(m.size+n.size)+75) := by
  let frame := Frame subNatNatBody ρ m n
  obtain ⟨c,hc,lt⟩ := lt_counted (first (body:=subNatNatBody) (ρ:=ρ) (m:=m) (n:=n)) second
  by_cases h : m<n
  · rw [decide_eq_true h] at lt
    have eq : Int.subNatNat m n = Int.negOfNat (n-m) := by
      unfold Int.subNatNat
      cases e : n-m with
      | zero => omega
      | succ => rfl
    rw [eq]
    obtain ⟨i,hi,ei⟩ := sub_loop frame n m h.le
    obtain ⟨j,hj,ej⟩ := negOfNat_counted (Counted.app (ρ := frame) .lam (.mk second first) ei)
    have := weight_le (n-m)
    have := Nat.size_le_size (Nat.sub_le n m)
    exact ⟨_,by omega,.yes lt ej⟩
  · rw [decide_eq_false h] at lt
    have le : n≤m := by omega
    rw [Int.subNatNat,Nat.sub_eq_zero_of_le le]
    obtain ⟨i,hi,ei⟩ := sub_loop frame m n le
    have := (weight_le (m-n)).trans (Nat.size_le_size (Nat.sub_le _ _))
    exact ⟨_,by omega,.no lt (.mk .literal (.app .lam (.fst .env) ei))⟩

theorem subNatNat_counted {x y ρ : T} {m n p q : ℕ} (a : Counted x ρ (num m) p)
    (b : Counted y ρ (num n) q) :
    Within (.app (.app subNatNatCode x) y) ρ (integer (Int.subNatNat m n))
      (p+q+106*(m.size+n.size)+88) := by
  obtain ⟨c,hc,ec⟩ := binary_counted (fun cap => subNatNat_body cap m n) a b
  exact ⟨c,by omega,ec⟩

theorem intAdd_body (ρ : T) (m n : ℤ) :
    Within intAddBody (SignedFrame intAddBody ρ m n) (integer (m+n))
      (121*(m.natAbs.size+n.natAbs.size)+112) := by
  have x := firstInt (body:=intAddBody) (ρ:=ρ) (a:=m) (b:=n)
  have y := secondInt (body:=intAddBody) (ρ:=ρ) (a:=m) (b:=n)
  cases m <;> cases n
  · rename_i a b
    obtain ⟨c,hc,ec⟩ := add_counted (right x) (right y)
    change ∃ i ≤ 121*(a.size+b.size)+112, _
    exact ⟨_,by omega,.no (left x) (.no (left y) (wrapPos ec))⟩
  · rename_i a b
    obtain ⟨c,hc,ec⟩ := succ_counted (right y)
    obtain ⟨d,hd,ed⟩ := subNatNat_counted (right x) ec
    have := Nat.size_le_size (by omega : b ≤ b+1)
    change ∃ i ≤ 121*(a.size+(b+1).size)+112, _
    exact ⟨_,by omega,.no (left x) (.yes (left y) ed)⟩
  · rename_i a b
    obtain ⟨c,hc,ec⟩ := succ_counted (right x)
    obtain ⟨d,hd,ed⟩ := subNatNat_counted (right y) ec
    have := Nat.size_le_size (by omega : a ≤ a+1)
    change ∃ i ≤ 121*((a+1).size+b.size)+112, _
    exact ⟨_,by omega,.yes (left x) (.no (left y) ed)⟩
  · rename_i a b
    obtain ⟨c,hc,ec⟩ := add_counted (right x) (right y)
    obtain ⟨d,hd,ed⟩ := succ_counted ec
    have := Nat.size_le_size (by omega : a ≤ a+1)
    have := Nat.size_le_size (by omega : b ≤ b+1)
    have := size_add a b
    change ∃ i ≤ 121*((a+1).size+(b+1).size)+112, _
    exact ⟨_,by omega,.yes (left x) (.yes (left y) (wrapNeg ed))⟩

variable {x y ρ : T} {m n : ℤ} {p q : ℕ}

theorem intAdd_counted (a : Counted x ρ (integer m) p) (b : Counted y ρ (integer n) q) :
    Within (.app (.app intAddCode x) y) ρ (integer (m+n))
      (p+q+121*(m.natAbs.size+n.natAbs.size)+125) := by
  obtain ⟨c,hc,ec⟩ := two_counted (fun cap => intAdd_body cap m n) a b
  exact ⟨c,by omega,ec⟩

theorem intSub_counted (a : Counted x ρ (integer m) p) (b : Counted y ρ (integer n) q) :
    Within (.app (.app intSubCode x) y) ρ (integer (m-n))
      (p+q+136*(m.natAbs.size+n.natAbs.size)+168) := by
  rw [show p+q+136*(m.natAbs.size+n.natAbs.size)+168 =
    p+q+(136*(m.natAbs.size+n.natAbs.size)+155)+13 by omega]
  refine two_counted (fun cap => ?_) a b
  obtain ⟨i,hi,ei⟩ := intNeg_counted (secondInt (body := intSubBody) (ρ:=cap) (a:=m) (b:=n))
  obtain ⟨c,hc,ec⟩ := intAdd_counted firstInt ei
  rw [Int.natAbs_neg] at hc
  exact ⟨c,by omega,ec⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.intSub_counted
