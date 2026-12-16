module

public import BitYArithmeticIntDiv
public import BitXCodeNatXgcd

@[expose] public section

/-!
Both Bézout rows are charged. Per Euclidean step each coefficient gains
at most the width of the quotient and one bit for subtraction. Reserving
this much for every remaining step bounds all intermediate coefficients.
-/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

def coeffLimit (w : ℕ) := 1+(w+w+1)*(w+1)
def rowPrice (w L : ℕ) := intMulCost w L + 136*(L+(w+L))
def xgcdPrice (w L : ℕ) := 3*(w*(159*w+192)) + 2*rowPrice w L + 500

theorem step_width {s v q : ℤ} {w D E L : ℕ}
    (hs : s.natAbs.size + D*(w+1) ≤ L) (hv : v.natAbs.size + D*(w+1) ≤ L)
    (hq : q.natAbs.size ≤ w) (de : E < D) :
    (v-q*s).natAbs.size + E*(w+1) ≤ L := by
  have cost := Nat.mul_le_mul_right (w+1) de
  rw [Nat.succ_mul] at cost
  have h := (Nat.size_le_size (Int.natAbs_sub_le v (q*s))).trans (size_add _ _)
  rw [Int.natAbs_mul] at h
  have := size_mul q.natAbs s.natAbs
  omega

theorem row_counted {ρ x y z : T} {q s v : ℤ} {w L i : ℕ}
    (eq : Counted x ρ (integer q) i) (es : Counted y ρ (integer s) 5)
    (ev : Counted z ρ (integer v) 5)
    (hq : q.natAbs.size ≤ w) (hs : s.natAbs.size ≤ L) (hv : v.natAbs.size ≤ L) :
    Within (xgcdStep x y z) ρ (integer (v-q*s)) (i+rowPrice w L+178) := by
  obtain ⟨j,hj,prod⟩ := intMul_counted eq es
  obtain ⟨k,hk,diff⟩ := intSub_counted ev prod
  have mc : intMulCost q.natAbs.size s.natAbs.size ≤ intMulCost w L := by
    unfold intMulCost
    gcongr
  rw [Int.natAbs_mul] at hk
  have := size_mul q.natAbs s.natAbs
  unfold rowPrice
  exact ⟨k,by omega,diff⟩

theorem xgcd_loop (ρ : T) (r : ℕ) (s t : ℤ) (u : ℕ) (v z : ℤ) (w L : ℕ)
    (hr : r.size ≤ w) (hu : u.size ≤ w)
    (hs : s.natAbs.size + depth r u*(w+1) ≤ L)
    (ht : t.natAbs.size + depth r u*(w+1) ≤ L)
    (hv : v.natAbs.size + depth r u*(w+1) ≤ L)
    (hz : z.natAbs.size + depth r u*(w+1) ≤ L) :
    Within xgcdLoop (XFrame ρ r s t u v z) (bezRow (Nat.xgcdAux r s t u v z))
      (depth r u*xgcdPrice w L+8) ∧
    (Nat.xgcdAux r s t u v z).2.1.natAbs.size ≤ L ∧
    (Nat.xgcdAux r s t u v z).2.2.natAbs.size ≤ L := by
  induction r using Nat.strong_induction_on generalizing s t u v z with
  | ind r ih =>
    have a : Counted (.fst .arg) (XFrame ρ r s t u v z) (bezRow (r,s,t)) 3 :=
      .fst (.fst .env)
    have b : Counted (.snd .arg) (XFrame ρ r s t u v z) (bezRow (u,v,z)) 3 :=
      .snd (.fst .env)
    by_cases h : r=0
    · subst r
      rw [Nat.xgcd_zero_left]
      exact ⟨⟨_,by omega,.no (zero (left a)) b⟩,Nat.le_of_add_right_le hv,Nat.le_of_add_right_le hz⟩
    have pos := Nat.pos_of_ne_zero h
    have drop := depth_drop u pos
    have rem := Nat.mod_lt u pos
    have hq : (Int.ofNat (u/r)).natAbs.size ≤ w :=
      (Nat.size_le_size (Nat.div_le_self _ _)).trans hu
    have dec := Nat.mul_le_mul_right (w+1) drop.le
    obtain ⟨⟨c,hc,ec⟩,h1,h2⟩ := ih (u%r) rem _ _ r s t
      ((Nat.size_le_size rem.le).trans hr) hr (step_width hs hv hq drop)
      (step_width ht hz hq drop) (by omega) (by omega)
    rw [Nat.xgcdAux_rec pos]
    refine ⟨?_,h1,h2⟩
    obtain ⟨i,hi,quo⟩ := div_counted (left b) (left a)
    obtain ⟨j,hj,mod⟩ := mod_counted (left b) (left a)
    obtain ⟨k,hk,sv⟩ := row_counted (wrapPos quo) (left (right a)) (left (right b)) hq
      (Nat.le_of_add_right_le hs) (Nat.le_of_add_right_le hv)
    obtain ⟨l,hl,tz⟩ := row_counted (wrapPos quo) (right (right a)) (right (right b)) hq
      (Nat.le_of_add_right_le ht) (Nat.le_of_add_right_le hz)
    refine ⟨_,?_,positive (left a) pos (.app (.snd .env) (.mk (.mk mod (.mk sv tz)) a) ec)⟩
    have total := Nat.mul_le_mul_right (xgcdPrice w L) drop
    rw [Nat.succ_mul] at total
    have := divCost_le hu hr
    dsimp only at hi hj
    unfold xgcdPrice at *
    omega

def xgcdCost (w : ℕ) := (w+w+1)*xgcdPrice w (coeffLimit w) + 35

theorem xgcd_body (ρ : T) (m n w : ℕ) (hm : m.size ≤ w) (hn : n.size ≤ w) :
    Within xgcdBody (Frame xgcdBody ρ m n)
      (.pair (integer (Nat.gcdA m n)) (integer (Nat.gcdB m n)))
      ((w+w+1)*xgcdPrice w (coeffLimit w) + 22) ∧
    (Nat.gcdA m n).natAbs.size ≤ coeffLimit w ∧
    (Nat.gcdB m n).natAbs.size ≤ coeffLimit w := by
  have hd : depth m n ≤ w+w+1 := (depth_bound m n).trans (by omega)
  have h1 : (1:ℤ).natAbs.size + depth m n*(w+1) ≤ coeffLimit w :=
    Nat.add_le_add_left (Nat.mul_le_mul_right (w+1) hd) 1
  have h0 : (0:ℤ).natAbs.size + depth m n*(w+1) ≤ coeffLimit w :=
    le_trans (Nat.add_le_add_right (by decide : (0:ℤ).natAbs.size ≤ (1:ℤ).natAbs.size) _) h1
  obtain ⟨⟨c,hc,ec⟩,ha,hb⟩ := xgcd_loop (Frame xgcdBody ρ m n) m 1 0 n 0 1
    w (coeffLimit w) hm hn h1 h0 h0 h1
  have := Nat.mul_le_mul_right (xgcdPrice w (coeffLimit w)) hd
  exact ⟨⟨_,by omega,right (.app (ρ:=Frame xgcdBody ρ m n) .lam
    (.mk (.mk first .literal) (.mk second .literal)) ec)⟩,ha,hb⟩

theorem xgcd_counted {x y ρ : T} {m n p q w : ℕ}
    (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q)
    (hm : m.size ≤ w) (hn : n.size ≤ w) :
    Within (.app (.app xgcdCode x) y) ρ
      (.pair (integer (Nat.gcdA m n)) (integer (Nat.gcdB m n))) (p+q+xgcdCost w) := by
  obtain ⟨c,hc,ec⟩ := binary_counted (fun cap => (xgcd_body cap m n w hm hn).1) a b
  unfold xgcdCost
  exact ⟨c,by omega,ec⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.xgcd_counted
