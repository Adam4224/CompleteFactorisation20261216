module

public import BitYArithmeticPowMod
public import BitXCodeIntOps

@[expose] public section

/-! Signed binary payloads for integers. The negative constructor stores
the absolute value less one. Only that constructor needs an increment
on conversion to a magnitude. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

variable {x y z ρ body u v t : T} {m n p q r : ℕ} {a b : ℤ}

theorem two_counted
    (h : ∀ cap, Within body (PairFrame body cap u v) t r)
    (ha : Counted x ρ u p) (hb : Counted y ρ v q) :
    Within (.app (.app (binary body) x) y) ρ t (p+q+r+13) := by
  obtain ⟨c,hc,ec⟩ := h _
  refine ⟨_,?_,.app (.app .lam ha .lam) hb (.app .lam (.mk
    (.fst (.snd (.snd .env))) (.fst .env)) ec)⟩
  omega

theorem left (h : Counted x ρ (.pair u v) p) : Counted (.fst x) ρ u (p+1) := .fst h
theorem right (h : Counted x ρ (.pair u v) p) : Counted (.snd x) ρ v (p+1) := .snd h

theorem firstInt : Counted (.fst .arg) (SignedFrame body ρ a b) (integer a) 3 :=
  .fst (.fst .env)
theorem secondInt : Counted (.snd .arg) (SignedFrame body ρ a b) (integer b) 3 :=
  .snd (.fst .env)

theorem wrapPos (h : Counted x ρ (num n) p) :
    Counted (.mk (.literal (.bit false)) x) ρ (integer (.ofNat n)) (1+p+1) := .mk .literal h

theorem wrapNeg (h : Counted x ρ (num n) p) :
    Counted (.mk (.literal (.bit true)) x) ρ (integer (.negSucc n)) (1+p+1) := .mk .literal h

theorem negOfNat_counted (h : Counted x ρ (num n) p) :
    Within (.app negOfNatCode x) ρ (integer (Int.negOfNat n)) (p+15*n.size+15) := by
  cases n with
  | zero =>
    exact ⟨_,by omega,.app .lam h (.no (zero (.fst .env)) .literal)⟩
  | succ n =>
    let arg := T.pair (num (n+1)) (.pair
      (.branch .arg (.literal (integer 0)) (.mk (.literal (.bit true)) (.app predCode .arg))) ρ)
    have e : Counted .arg arg (num (n+1)) 2 := .fst .env
    obtain ⟨c,hc,ec⟩ := pred_counted e
    exact ⟨_,by omega,.app .lam h (positive e (Nat.succ_pos n) (.mk .literal ec))⟩

theorem intNeg_counted (h : Counted x ρ (integer a) p) :
    Within (.app intNegCode x) ρ (integer (-a)) (p+15*a.natAbs.size+24) := by
  have arg : Counted .arg (.pair (integer a) (.pair intNegBody ρ)) (integer a) 2 := .fst .env
  cases a with
  | ofNat n =>
    obtain ⟨c,hc,ec⟩ := negOfNat_counted (right arg)
    change ∃ i ≤ p+15*n.size+24, _
    exact ⟨_,by omega,.app .lam h (.no (left arg) ec)⟩
  | negSucc n =>
    obtain ⟨c,hc,ec⟩ := succ_counted (right arg)
    have := Nat.size_le_size (by omega : n ≤ n+1)
    change ∃ i ≤ p+15*(n+1).size+24, _
    exact ⟨_,by omega,.app .lam h (.yes (left arg) (wrapPos ec))⟩

theorem abs_counted (h : Counted x ρ (integer a) p) :
    Within (.app absCode x) ρ (num a.natAbs) (p+15*a.natAbs.size+15) := by
  have arg : Counted .arg (.pair (integer a) (.pair absBody ρ)) (integer a) 2 := .fst .env
  cases a with
  | ofNat n => exact ⟨_,by omega,.app .lam h (.no (left arg) (right arg))⟩
  | negSucc n =>
    obtain ⟨c,hc,ec⟩ := succ_counted (right arg)
    have := Nat.size_le_size (by omega : n ≤ n+1)
    change ∃ i ≤ p+15*(n+1).size+15, _
    exact ⟨_,by omega,.app .lam h (.yes (left arg) ec)⟩

def intMulCost (m n : ℕ) := m*(64*n+60)+30*(m+n)+96

theorem intMul_body (ρ : T) (a b : ℤ) :
    Within intMulBody (SignedFrame intMulBody ρ a b) (integer (a*b))
      (a.natAbs.size*(64*b.natAbs.size+60)+30*(a.natAbs.size+b.natAbs.size)+83) := by
  have x := firstInt (body:=intMulBody) (ρ:=ρ) (a:=a) (b:=b)
  have y := secondInt (body:=intMulBody) (ρ:=ρ) (a:=a) (b:=b)
  obtain ⟨i,hi,ei⟩ := abs_counted x
  obtain ⟨j,hj,ej⟩ := abs_counted y
  obtain ⟨k,hk,prod⟩ := mul_counted ei ej
  obtain ⟨l,hl,neg⟩ := negOfNat_counted prod
  have := size_mul a.natAbs b.natAbs
  cases a <;> cases b
  · exact ⟨_,by omega,.no (left x) (.no (left y) (wrapPos prod))⟩
  · exact ⟨_,by omega,.no (left x) (.yes (left y) neg)⟩
  · exact ⟨_,by omega,.yes (left x) (.no (left y) neg)⟩
  · exact ⟨_,by omega,.yes (left x) (.yes (left y) (wrapPos prod))⟩

theorem intMul_counted (ha : Counted x ρ (integer a) p) (hb : Counted y ρ (integer b) q) :
    Within (.app (.app intMulCode x) y) ρ (integer (a*b))
      (p+q+intMulCost a.natAbs.size b.natAbs.size) := by
  obtain ⟨c,hc,ec⟩ := two_counted (fun cap => intMul_body cap a b) ha hb
  unfold intMulCost
  exact ⟨c,by omega,ec⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.intMul_counted
