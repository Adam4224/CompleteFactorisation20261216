module

public import BitYArithmeticSub

@[expose] public section

/-!
Long division. A step compares the shifted remainder to the divisor.
The subtraction branch is reached only when the divisor fits in that
shifted remainder. In either branch the scan length can be bounded by
the shorter of the original inputs, with one extra digit for shifting.
-/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree

theorem withDigit_counted {x digit ρ : T} {m p q : ℕ} {b : Bool}
    (h : Counted x ρ (num m) p) (bit : Counted digit ρ (.bit b) q) :
    Within (withDigit x digit) ρ (num (2*m+b.toNat)) (p+q+10) := by
  cases b with
  | false =>
    obtain ⟨c,hc,ec⟩ := double_counted h
    exact ⟨_,by omega,.no bit ec⟩
  | true =>
    rw [Bool.toNat_true,num_odd]
    exact ⟨_,by omega,.yes bit (.mk .literal h)⟩

theorem withLow_counted {x y ρ : T} {m n p q : ℕ}
    (a : Counted x ρ (num m) p) (b : Counted y ρ (num n) q) :
    Within (withDigit x (.fst y)) ρ (num (2*m+n%2)) (p+(q+1)+10) := by
  have eq : (decide (n%2=1)).toNat=n%2 := by
    by_cases e : n%2=1
    · rw [e]; rfl
    · rw [show n%2=0 by omega]; rfl
  exact eq ▸ withDigit_counted a (low b)

private theorem qr {m d q r : ℕ} (split : m=r+d*q) (small : r<d) :
    m/d=q ∧ m%d=r := by
  rw [split,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.zero_add]
  exact ⟨rfl,rfl⟩

def divCost (m d : ℕ) : ℕ := m.size*(159*min m.size d.size+192)

theorem div_loop (ρ : T) (m d : ℕ) (pos : 0 < d) :
    Within divLoop (Frame divLoop ρ m d) (.pair (num (m/d)) (num (m%d))) (divCost m d+5) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hz : m = 0
    · subst m
      rw [Nat.zero_div,Nat.zero_mod,num_zero]
      exact ⟨_,by omega,.no (zero first) .literal⟩
    have mp := Nat.pos_of_ne_zero hz
    obtain ⟨c,hc,ec⟩ := ih (m/2) (by omega)
    have hcost : divCost (m/2) d + (159*min m.size d.size+192) ≤ divCost m d := by
      unfold divCost
      have h := Nat.size_le_size (Nat.div_le_self m 2)
      calc
        _ ≤ (m/2).size * (159*min m.size d.size+192) + (159*min m.size d.size+192) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
        _ = _ := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,←half_size mp]
    let q := m/2/d
    let r := m/2%d
    let s := 2*r+m%2
    let frame := T.pair (.pair (num q) (num r)) (.pair divStep (Frame divLoop ρ m d))
    have x : Counted (.fst (.fst .outer)) frame (num m) 5 :=
      .fst (.fst (.snd (.snd .env)))
    have denom : Counted (.snd (.fst .outer)) frame (num d) 5 :=
      .snd (.fst (.snd (.snd .env)))
    have quotient : Counted (.fst .arg) frame (num q) 3 := .fst (.fst .env)
    have rest : Counted (.snd .arg) frame (num r) 3 := .snd (.fst .env)
    obtain ⟨i,hi,next⟩ := withLow_counted rest x
    obtain ⟨j,hj,test⟩ := lt_counted next denom
    have split : m=s+d*(2*q) := by
      rw [Nat.mul_left_comm d 2 q]
      have parts : r+d*q=m/2 := Nat.mod_add_div _ _
      unfold s
      omega
    change j ≤ i+5+38*min s.size d.size+37 at hj
    have sm : s.size ≤ m.size := Nat.size_le_size (by omega)
    have call : Counted (.app .self (.mk (.snd (.fst .arg)) (.snd .arg)))
        (Frame divLoop ρ m d) (.pair (num q) (num r)) (2+(4+3+1)+c+1) :=
      .app (.snd .env) (.mk (half first) second) ec
    by_cases less : s<d
    · obtain ⟨eq,er⟩ := qr split less
      obtain ⟨l,hl,dbl⟩ := double_counted quotient
      rw [eq,er]
      rw [decide_eq_true less] at test
      refine ⟨_,?_,positive first mp (.app .lam call (.yes test (.mk dbl next)))⟩
      omega
    · have small : r<d := Nat.mod_lt _ pos
      have spec : m=(s-d)+d*(2*q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have sd : s.size ≤ d.size+1 := by
        apply Nat.size_le.mpr
        rw [pow_succ]
        have := Nat.lt_size_self d
        unfold s
        omega
      have ds : d.size ≤ s.size := Nat.size_le_size (by omega)
      obtain ⟨eq,er⟩ := qr spec (by unfold s; omega)
      obtain ⟨l,hl,diff⟩ := sub_counted next denom
      change l ≤ i+5+15*s.size+106*d.size+68 at hl
      rw [eq,er,num_odd]
      rw [decide_eq_false less] at test
      refine ⟨_,?_,positive first mp (.app .lam call
        (.no test (.mk (.mk .literal quotient) diff)))⟩
      omega

theorem divMod_body (ρ : T) (m d : ℕ) :
    Within divModBody (Frame divModBody ρ m d) (.pair (num (m/d)) (num (m%d)))
      (divCost m d+13) := by
  by_cases h : d = 0
  · subst d
    rw [Nat.div_zero,Nat.mod_zero,num_zero]
    exact ⟨_,by omega,.no (zero second) (.mk .literal first)⟩
  have pos := Nat.pos_of_ne_zero h
  obtain ⟨c,hc,ec⟩ := div_loop (Frame divModBody ρ m d) m d pos
  exact ⟨_,by omega,positive second pos (.app .lam (.fst .env) ec)⟩

variable {x y ρ : T} {m d p q : ℕ}

theorem divMod_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num d) q) :
    Within (.app (.app divModCode x) y) ρ (.pair (num (m/d)) (num (m%d)))
      (p+q+divCost m d+26) := by
  rw [show p+q+divCost m d+26 = p+q+(divCost m d+13)+13 by omega]
  exact binary_counted (fun cap => divMod_body cap m d) a b

theorem div_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num d) q) :
    Within (.app (.app divCode x) y) ρ (num (m/d)) (p+q+divCost m d+31) := by
  rw [show p+q+divCost m d+31 = p+q+(divCost m d+18)+13 by omega]
  refine binary_counted (fun cap => ?_) a b
  obtain ⟨c,hc,ec⟩ := divMod_body (Frame divBody cap m d) m d
  exact ⟨_,by omega,.fst (.app (ρ := Frame divBody cap m d) .lam (.fst .env) ec)⟩

theorem mod_counted (a : Counted x ρ (num m) p) (b : Counted y ρ (num d) q) :
    Within (.app (.app modCode x) y) ρ (num (m%d)) (p+q+divCost m d+31) := by
  rw [show p+q+divCost m d+31 = p+q+(divCost m d+18)+13 by omega]
  refine binary_counted (fun cap => ?_) a b
  obtain ⟨c,hc,ec⟩ := divMod_body (Frame modBody cap m d) m d
  exact ⟨_,by omega,.snd (.app (ρ := Frame modBody cap m d) .lam (.fst .env) ec)⟩

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.div_counted
set_option linter.hashCommand false in
#print axioms BitYArithmetic.mod_counted
