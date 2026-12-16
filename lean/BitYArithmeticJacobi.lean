module

public import BitYArithmeticInt

@[expose] public section

/-! The reduced Jacobi-symbol loop on an odd denominator. Sign changes
touch only symbols of absolute value at most one. -/
namespace BitYArithmetic
open BitXCode BitXHeap.Tree BitXCode.Jacobi

theorem residue_counted {x ρ : T} {n d a w : ℕ} (h : Counted x ρ (num n) 3)
    (hn : n.size ≤ w) (hd : d.size ≤ 4) (ha : a.size ≤ 4) :
    Within (residue x d a) ρ (.bit (decide (n%d=a))) (828*w+440) := by
  obtain ⟨i,hi,ei⟩ := mod_counted h (Counted.literal (v := num d))
  obtain ⟨j,hj,ej⟩ := eq_counted ei (Counted.literal (v := num a))
  have e := divCost_le hn hd
  rw [Nat.mul_comm w] at e
  exact ⟨j,by omega,ej⟩

theorem signTwo_counted {x ρ : T} {n w : ℕ} (h : Counted x ρ (num n) 3) (hn : n.size ≤ w) :
    Within (signTwo x) ρ (.bit (decide (n%8=3 ∨ n%8=5))) (1656*w+881) := by
  obtain ⟨i,hi,test⟩ := residue_counted (d:=8) (a:=3) h hn (by decide) (by decide)
  by_cases e : n%8=3
  · rw [decide_eq_true e] at test
    rw [decide_eq_true (Or.inl e : n%8=3 ∨ n%8=5)]
    exact ⟨_,by omega,.yes test .literal⟩
  · rw [decide_eq_false e] at test
    rw [show decide (n%8=3 ∨ n%8=5) = decide (n%8=5) by simp [e]]
    obtain ⟨j,hj,ej⟩ := residue_counted (d:=8) (a:=5) h hn (by decide) (by decide)
    exact ⟨_,by omega,.no test ej⟩

theorem signSwap_counted {x y ρ : T} {m n w : ℕ}
    (a : Counted x ρ (num m) 3) (b : Counted y ρ (num n) 3)
    (hm : m.size ≤ w) (hn : n.size ≤ w) :
    Within (signSwap x y) ρ (.bit (decide (m%4=3 ∧ n%4=3))) (1656*w+881) := by
  obtain ⟨i,hi,test⟩ := residue_counted (d:=4) (a:=3) a hm (by decide) (by decide)
  by_cases e : m%4=3
  · rw [decide_eq_true e] at test
    rw [show decide (m%4=3 ∧ n%4=3) = decide (n%4=3) by simp [e]]
    obtain ⟨j,hj,ej⟩ := residue_counted (d:=4) (a:=3) b hn (by decide) (by decide)
    exact ⟨_,by omega,.yes test ej⟩
  · rw [decide_eq_false e] at test
    rw [decide_eq_false (by simp [e] : ¬(m%4=3 ∧ n%4=3))]
    exact ⟨_,by omega,.no test .literal⟩

theorem signed_counted {P : Prop} [Decidable P] {t x ρ : T} {a : ℤ} {b p q : ℕ}
    (test : Counted t ρ (.bit (decide P)) p) (h : Counted x ρ (integer (jacobiSym a b)) q) :
    Within (signed t x) ρ (integer (if P then -jacobiSym a b else jacobiSym a b)) (p+q+40) := by
  by_cases e : P
  · rw [decide_eq_true e] at test
    rw [ite_eq_left e]
    obtain ⟨c,hc,ec⟩ := intNeg_counted h
    have : (jacobiSym a b).natAbs.size ≤ 1 := by
      rcases jacobiSym.trichotomy a b with z|z|z <;> rw [z] <;> decide
    exact ⟨_,by omega,.yes test ec⟩
  · rw [decide_eq_false e] at test
    rw [ite_eq_right e]
    exact ⟨_,by omega,.no test h⟩

def jacobiStep (w : ℕ) := w*(159*w+192) + 1656*w + 1200

theorem jacobi_loop (ρ : T) (m n w : ℕ) (lt : m < n) (hn : n%2=1) (big : 1 < n)
    (nw : n.size ≤ w) :
    Within loop (Frame loop ρ m n) (integer (jacobiSym (m : ℤ) n))
      ((m.size+n.size)*jacobiStep w+186) := by
  by_cases hz : m = 0
  · subst m
    rw [Nat.cast_zero,jacobiSym.zero_left big]
    exact ⟨_,by omega,.no (zero first) .literal⟩
  have pos := Nat.pos_of_ne_zero hz
  have x := first (body := loop) (ρ := ρ) (m := m) (n := n)
  have y := second (body := loop) (ρ := ρ) (m := m) (n := n)
  obtain ⟨i,hi,one⟩ := eq_counted x (Counted.literal (v := num 1))
  rw [Nat.size_one] at hi
  by_cases e : m = 1
  · rw [decide_eq_true e] at one
    rw [e,Nat.cast_one,jacobiSym.one_left]
    subst m
    exact ⟨_,by omega,positive x pos (.yes one .literal)⟩
  rw [decide_eq_false e] at one
  have mw := (Nat.size_le_size lt.le).trans nw
  by_cases ev : m%2=0
  · obtain ⟨j,hj,test⟩ := signTwo_counted y nw
    obtain ⟨c,hc,ec⟩ := jacobi_loop ρ (m/2) n w (by omega) hn big nw
    have t := signed_counted test (Counted.app (.snd .env) (.mk (half x) y) ec)
    rw [←jacobiSym.even_odd (a := (m : ℤ)) (by omega) hn]
    simp only [Int.natCast_ediv,Nat.cast_ofNat] at t
    obtain ⟨k,hk,step⟩ := t
    refine ⟨_,?_,positive x pos (.no one (.no (even x (by omega)) step))⟩
    have drop : (m/2).size+n.size < m.size+n.size := by rw [half_size pos]; omega
    have h := Nat.mul_le_mul_right (jacobiStep w) drop
    rw [Nat.succ_mul] at h
    unfold jacobiStep at *
    omega
  · have ho : m%2 = 1 := by omega
    obtain ⟨j,hj,test⟩ := signSwap_counted x y mw nw
    obtain ⟨c,hc,ec⟩ := jacobi_loop ρ (n%m) m w (Nat.mod_lt _ pos) ho (by omega) mw
    obtain ⟨d,hd,rem⟩ := mod_counted y x
    have t := signed_counted test (Counted.app (.snd .env) (.mk rem x) ec)
    rw [←jacobiSym.quadratic_reciprocity_if ho hn]
    simp only [Int.natCast_mod,← jacobiSym.mod_left] at t
    obtain ⟨k,hk,step⟩ := t
    refine ⟨_,?_,positive x pos (.no one (.yes (odd x ho) step))⟩
    have h := Nat.mul_le_mul_right (jacobiStep w) (swap_width pos lt)
    rw [Nat.succ_mul] at h
    have := divCost_le nw mw
    unfold jacobiStep at *
    omega
termination_by m.size + n.size
decreasing_by
  · have := half_width (k := m/2) pos (by omega)
    omega
  · exact swap_width pos lt

end BitYArithmetic

set_option linter.hashCommand false in
#print axioms BitYArithmetic.jacobi_loop
