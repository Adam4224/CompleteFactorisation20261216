module

public import BitYArithmeticXgcd
public import BitYCost

@[expose] public section

/-! Signed Bézout projections used by the two Hermite passes.
The active coefficient may come from either sign of the original pivot. -/
namespace BitYRetainGauss
open BitXCode BitYCost
open BitYArithmetic (coeffLimit xgcdCost firstInt secondInt abs_counted xgcd_counted
  intNeg_counted two_counted xgcd_body left right)
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {W i j : ℕ} {x y ρ : T} {a b : ℤ}

def bezCost (W : ℕ) := xgcdCost W+30*W+15*coeffLimit W+120

theorem bezA_size (ha : a.natAbs.size≤W) (hb : b.natAbs.size≤W) :
    (Int.gcdA a b).natAbs.size≤coeffLimit W := by
  have h := (xgcd_body .nil a.natAbs b.natAbs W ha hb).2.1
  cases a with
  | ofNat n => exact h
  | negSucc n =>
    change (-Nat.gcdA (n+1) b.natAbs).natAbs.size≤coeffLimit W
    rw [Int.natAbs_neg]
    exact h

theorem bezA_body (ha : a.natAbs.size≤W) (hb : b.natAbs.size≤W) (ρ : T) :
    Within intGcdABody (SignedFrame intGcdABody ρ a b) (integer (Int.gcdA a b))
      (xgcdCost W+30*W+15*coeffLimit W+100) := by
  have x := firstInt (body:=intGcdABody) (ρ:=ρ) (a:=a) (b:=b)
  have y := secondInt (body:=intGcdABody) (ρ:=ρ) (a:=a) (b:=b)
  obtain ⟨i,hi,s⟩ := abs_counted x
  obtain ⟨j,hj,t⟩ := abs_counted y
  obtain ⟨k,hk,z⟩ := xgcd_counted s t ha hb
  have p := left z
  have bound := (xgcd_body .nil a.natAbs b.natAbs W ha hb).2.1
  obtain ⟨l,hl,u⟩ := intNeg_counted p
  cases a with
  | ofNat n => exact ⟨_,by omega,.no (left x) p⟩
  | negSucc n => exact ⟨_,by omega,.yes (left x) u⟩

theorem bezA_counted (ha : a.natAbs.size≤W) (hb : b.natAbs.size≤W)
    (s : Within x ρ (integer a) i) (t : Within y ρ (integer b) j) :
    Within (.app (.app (binary intGcdABody) x) y) ρ (integer (Int.gcdA a b))
      (i+j+bezCost W) := by
  obtain ⟨_,p,r⟩ := s
  obtain ⟨_,q,u⟩ := t
  obtain ⟨_,h,v⟩ := two_counted (bezA_body ha hb) r u
  exact ⟨_,by unfold bezCost; omega,v⟩

theorem bezB_size (ha : a.natAbs.size≤W) (hb : b.natAbs.size≤W) :
    (Int.gcdB a b).natAbs.size≤coeffLimit W := by
  have h := (xgcd_body .nil a.natAbs b.natAbs W ha hb).2.2
  cases b with
  | ofNat n => exact h
  | negSucc n =>
    change (-Nat.gcdB a.natAbs (n+1)).natAbs.size≤coeffLimit W
    rw [Int.natAbs_neg]
    exact h

theorem bezB_body (ha : a.natAbs.size≤W) (hb : b.natAbs.size≤W) (ρ : T) :
    Within intGcdBBody (SignedFrame intGcdBBody ρ a b) (integer (Int.gcdB a b))
      (xgcdCost W+30*W+15*coeffLimit W+100) := by
  have x := firstInt (body:=intGcdBBody) (ρ:=ρ) (a:=a) (b:=b)
  have y := secondInt (body:=intGcdBBody) (ρ:=ρ) (a:=a) (b:=b)
  obtain ⟨i,hi,s⟩ := abs_counted x
  obtain ⟨j,hj,t⟩ := abs_counted y
  obtain ⟨k,hk,z⟩ := xgcd_counted s t ha hb
  have p := right z
  have bound := (xgcd_body .nil a.natAbs b.natAbs W ha hb).2.2
  obtain ⟨l,hl,u⟩ := intNeg_counted p
  cases b with
  | ofNat n => exact ⟨_,by omega,.no (left y) p⟩
  | negSucc n => exact ⟨_,by omega,.yes (left y) u⟩

theorem bezB_counted (ha : a.natAbs.size≤W) (hb : b.natAbs.size≤W)
    (s : Within x ρ (integer a) i) (t : Within y ρ (integer b) j) :
    Within (.app (.app (binary intGcdBBody) x) y) ρ (integer (Int.gcdB a b))
      (i+j+bezCost W) := by
  obtain ⟨_,p,r⟩ := s
  obtain ⟨_,q,u⟩ := t
  obtain ⟨_,h,v⟩ := two_counted (bezB_body ha hb) r u
  exact ⟨_,by unfold bezCost; omega,v⟩

end BitYRetainGauss
#print axioms BitYRetainGauss.bezA_counted
#print axioms BitYRetainGauss.bezB_counted
